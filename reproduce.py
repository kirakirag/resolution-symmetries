#!/usr/bin/env python3
"""Check the v1 sources, build from scratch, and replay the proof terms.

Run with Python 3.9+ and the pinned Linux Lean distribution on PATH.
All compilation and both exports take place in an empty temporary directory.
"""
# SPDX-License-Identifier: Apache-2.0

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

BASE = Path(__file__).resolve().parent
ROOT = "Publication"
ALLOWED = ["Classical.choice", "Quot.sound", "propext"]
CONTROL = "Hierarchies.logarithmic_support"
MANIFEST_HASH = "1d4f7d61722dcc72c0482efb5075a762d29d00146cef18f8f1f8a6e85d86cde0"
HIGHLIGHTS = [
    "Hierarchies.local_support",
    "Hierarchies.reversal_count",
    "Hierarchies.support_two",
    "Hierarchies.exact_local",
    "Hierarchies.cube_root_support",
    CONTROL,
    "Referee.restrict_move",
    "Referee.local_support",
    "Referee.reversal_count",
    "Referee.support_two",
    "Referee.cubic_family",
    "Histories.support",
    "Histories.paddedSupport",
    "Histories.signs",
    "Histories.swap",
    "Histories.supportCuts",
    "Histories.paddedCuts",
    "Histories.signCuts",
    "Histories.swapCuts",
    "Boundary.sourceBudget",
    "Boundary.oneBelow",
    "Boundary.cheaper",
]


def require(test, message):
    if not test:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def inventory(work, logs):
    for p in (BASE / "lean").iterdir():
        if p.suffix == ".lean" or p.name in {
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
        }:
            shutil.copyfile(p, work / p.name)
    files = sorted(work.glob("*.lean"))
    manifest = "".join(f"{sha(p.read_bytes())}  {p.name}\n" for p in files).encode()
    require(sha(manifest) == MANIFEST_HASH, "The Lean sources differ from the v1 paper.")
    require(
        manifest == (BASE / "reports" / "source-sha256.txt").read_bytes(),
        "The supplied source manifest differs from the computed one.",
    )
    (logs / "source-sha256.txt").write_bytes(manifest)

    # In these fixed files all explicit public theorem declarations start at
    # column zero inside named namespaces. This is not a general Lean parser.
    roots = []
    for p in files:
        ns = []
        for line in p.read_text(encoding="utf-8").splitlines():
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            elif line.startswith("end "):
                require(ns.pop() == line.split()[1], f"Unmatched namespace in {p}")
            elif line.startswith("theorem "):
                roots.append(".".join(ns + [line.split()[1]]))
        require(not ns, f"Unclosed namespace in {p}")
    unique = set(roots)
    require(
        len(roots) == len(unique) == 539 and unique.issuperset(HIGHLIGHTS),
        "The public theorem inventory changed.",
    )
    roots.sort()
    (logs / "public-theorems.txt").write_text("\n".join(roots) + "\n", encoding="utf-8")
    print(f"{len(files)} source files, {len(roots)} named public theorems", flush=True)
    return files, roots


def export_and_mutate(work, roots):
    # Keep the original export untouched. Change a single theorem body in a
    # second file to the expression Nat, retaining its original proposition.
    good, bad = work / "proofs.ndjson", work / "altered.ndjson"
    print("Exporting all public theorems and their dependencies", flush=True)
    with good.open("wb") as fd:
        subprocess.run(
            ["lake", "env", "leanexport", ROOT, "--", *roots], cwd=work, stdout=fd, check=True
        )
    names, proofs, axioms = {0: ""}, set(), set()
    marker, changes = None, 0
    with good.open("rb") as src, bad.open("wb") as dst:
        for line in src:
            r = json.loads(line)
            if "in" in r:
                rec = r.get("str", r.get("num"))
                pre = names[rec["pre"]]
                names[r["in"]] = (pre + "." if pre else "") + str(rec.get("str", rec.get("i")))
            if "const" in r and names[r["const"]["name"]] == "Nat" and marker is None:
                marker = r["ie"]
            if "axiom" in r:
                axioms.add(names[r["axiom"]["name"]])
            if "thm" in r:
                name = names[r["thm"]["name"]]
                proofs.add(name)
                if name == CONTROL:
                    require(marker is not None, "Could not locate the Nat expression.")
                    r["thm"]["value"] = marker
                    changes += 1
                    line = json.dumps(r, separators=(",", ":")).encode() + b"\n"
            dst.write(line)
    require(changes == 1, "The negative control was not created correctly.")
    missing = set(roots) - proofs
    require(not missing, f"Missing export roots: {missing}")
    require(sorted(axioms) == ALLOWED, f"Unexpected exported axioms: {axioms}")
    return good.name, bad.name, len(proofs)


def check(work, logs, fresh):
    def run(program, filename, reject=False):
        print(" ".join(program), flush=True)
        result = subprocess.run(
            program, cwd=work, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        )
        output = result.stdout.replace(str(work), ".")
        (logs / filename).write_text(output, encoding="utf-8")
        require((result.returncode != 0) == reject, f"Unexpected exit. See {logs / filename}")
        return output

    files, roots = inventory(work, logs)
    version = run(["lean", "--version"], "version.txt").strip()
    require("version 4.36.0," in version, "Use the pinned Lean release.")
    build = run(["lake", "build"], "build.txt")
    require("Build completed successfully" in build and "warning:" not in build, "Check build.txt")
    for p in files:
        require((work / ".lake/build/lib/lean" / (p.stem + ".olean")).is_file(), f"Not built: {p}")

    def probe(name, lines, log):
        (work / name).write_text(f"import {ROOT}\n" + "".join(lines), encoding="utf-8")
        return run(["lake", "env", "lean", "-DwarningAsError=true", name], log)

    probe("Statements.lean", (f"#check {t}\n" for t in HIGHLIGHTS), "statements.txt")
    ax = probe("Axioms.lean", (f"#print axioms {t}\n" for t in roots), "axioms.txt")
    # Parse the report once. Lean names can contain trailing primes.
    reports = {}
    for name, deps in re.findall(
        r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", ax
    ):
        reports.setdefault(name, deps)
    allowed = set(ALLOWED)
    for t in roots:
        require(t in reports, f"Missing axiom report for {t}")
        if reports[t]:
            require(set(re.split(r",\s*", reports[t])) <= allowed, f"Check the axioms of {t}")
    if fresh:
        run(["lake", "env", "leanchecker", "-v", "--fresh", ROOT], "fresh-kernel.txt")

    good, bad, count = export_and_mutate(work, roots)
    verdicts = {}
    for checker in ["leanchecker", "leanchecker-paranoid", "nanoda_bin"]:
        for malformed, filename in [(False, good), (True, bad)]:
            if checker == "nanoda_bin":
                config = {
                    "export_file_path": filename,
                    "permitted_axioms": ALLOWED,
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "print_success_message": True,
                    "pp_to_stdout": True,
                    "pp_declars": [CONTROL],
                }
                (work / "check.json").write_text(json.dumps(config), encoding="utf-8")
                args = [checker, "check.json"]
            else:
                args = [checker, "--from-export", filename]
            log = checker + ("-control.txt" if malformed else ".txt")
            msg = run(["lake", "env", *args], log, reject=malformed)
            if checker == "nanoda_bin":
                if malformed:
                    require("self.def_eq" in msg, "Unexpected Nanoda control failure.")
                else:
                    found = re.search(r"Checked (\d+) declarations with no errors", msg)
                    require(found and CONTROL in msg, "Missing Nanoda success verdict.")
                    declarations = int(found[1])
            elif malformed:
                require(
                    "declaration type mismatch" in msg and CONTROL in msg, "Unexpected rejection."
                )
            else:
                require("accepts the solution" in msg, f"Missing {checker} success verdict.")
        verdicts[checker] = {"original": "accepted", "altered": "rejected"}
    summary = {
        "lean_version": version,
        "source_manifest_sha256": MANIFEST_HASH,
        "modules": len(files),
        "build_warnings": 0,
        "public_theorem_roots": len(roots),
        "axioms": ALLOWED,
        "fresh_kernel": "passed" if fresh else "skipped",
        "exported_theorems_including_dependencies": count,
        "nanoda_declarations": declarations,
        "negative_control": f"Replace the proof of {CONTROL} with the type Nat.",
        "results": verdicts,
    }
    (logs / "results.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"All requested checks passed. Nanoda checked {declarations} declarations.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output",
        type=Path,
        default=Path("new-results"),
        help="New or empty directory for logs and results",
    )
    parser.add_argument("--skip-fresh", action="store_true", help="Omit the full kernel replay")
    args = parser.parse_args()
    logs = args.output.resolve()
    logs.mkdir(parents=True, exist_ok=True)
    require(not any(logs.iterdir()), f"Choose an empty output directory. {logs} contains files.")
    os.environ["LEAN_NUM_THREADS"] = "3"
    for key in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"]:
        os.environ.pop(key, None)
    try:
        import resource

        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        limit = 64 * 1024 * 1024
        if soft != resource.RLIM_INFINITY and soft < limit:
            resource.setrlimit(
                resource.RLIMIT_STACK, (limit if hard < 0 else min(limit, hard), hard)
            )
    except (ImportError, ValueError, OSError):
        pass
    with tempfile.TemporaryDirectory() as temp:
        check(Path(temp), logs, not args.skip_fresh)


if __name__ == "__main__":
    main()
