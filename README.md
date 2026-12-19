# Two hierarchies for resolution with symmetries

**kirakirag** · Preprint · 19 December 2026

[Read the paper](paper/two-hierarchies.pdf) · [LaTeX source](paper/main.tex) · [Lean 4 proofs](lean/Publication.lean) · [Version 1.0.1 downloads](https://github.com/kirakirag/resolution-symmetries/releases/tag/v1.0.1)

How much can moving one more variable shorten a resolution proof? For static local copies under full signed permutations, one more name can reduce an exponential number of ordinary resolution steps to a polynomial number of lines. A second family exhibits the same phenomenon when the budget counts sign reversals.

## The results

All three families are explicit unsatisfiable CNFs. The parameter $n$ is at least 3. Each row gives a polynomial upper bound for fixed budgets and a lower bound of at least $(4/3)^{\lfloor n/2\rfloor}$ ordinary resolution steps. Inputs, copies and weakening can be free in the lower bound.

| Family | Short proofs | Lower bound |
| --- | --- | --- |
| $A_{n,s}$, $s\ge 2$ | Positive local moves on at most $s$ names | Signed local moves on at most $s-1$ names |
| $H_{n,r}$, $r\ge 1$ | Global moves reversing at most $r$ signs on at most $r+2$ moved names | Local moves reversing at most $r-1$ signs, with unrestricted renaming |
| $S_n$ | Global signed transpositions on two names | Local moves reversing at most one sign, with unrestricted renaming |

**Exact variable counts.** For every sufficiently large $N$ and every $1\le k\le\lfloor\log_2N\rfloor$, the first construction gives exactly $N$ occurring names, a proof of at most $18N^2$ lines at budget $k+1$, and a lower bound of $2^{\Omega(\sqrt{N/(k+1)})}$ ordinary resolutions at budget $k$. The paper gives the finite bounds in Corollary 5 and Theorem 6.

**The support convention matters.** Every name changed by a permutation counts, even when absent from the source clause and its premises. Under a rule charging only the affected source names, $A_{n,s}$ already has a short proof at budget $s-1$ for every $s\ge 3$. Theorem 7 proves this distinction. The separation concerns static rules with full permutations. The paper explains its relation to [Gaevoy’s question in Section 6](https://doi.org/10.4230/LIPIcs.MFCS.2026.97).

## Check the proofs

The [pinned Lean 4.36.0 project](lean/lean-toolchain) uses only the standard library. With Lean and Lake available, run

```sh
cd lean
lake build
```

Start with [the statement guide](lean/README.md) or inspect the [Lean types](reports/statements.txt). The full check runs from the repository root in an empty temporary build directory.

```sh
python3 reproduce.py --output new-results
```

The [recorded run](reports/results.json) built 38 modules, exported all 539 explicitly named public theorems, and checked 4,988 declarations including dependencies with Nanoda. Both Lean checkers and Nanoda accepted the export. All three rejected the control in which one proof term was replaced with the type `Nat`. The [axiom reports](reports/axioms.txt) and [source manifest](reports/source-sha256.txt) are included.

## Paper and attribution

Compile [the single source file](paper/main.tex) with pdfLaTeX. The [paper directory](paper/) includes build instructions and license details. The paper is a preprint. The mechanical checks apply to the Lean statements and cannot establish historical priority or settle the interpretation of earlier rules.

The starting points were [Gaevoy’s paper](https://arxiv.org/abs/2606.25895) and the [guarded Tseitin construction](https://github.com/kolinhuang0427/open-math-results/blob/313fcff443d5470f67193aefae7e4f8baecf1ca0/targets/gaevoy-2606.25895-src2-1/PROOF.md). OpenAI Codex developed the mathematical arguments and generated the manuscript. Codex and Anthropic Claude Opus 5.5 produced the Lean formalization. AI tools assisted with literature searches and technical checks.

The manuscript and PDF are available under [CC BY 4.0](paper/LICENSE.md). The Lean code and reproduction script are available under [Apache 2.0](LICENSE). Please cite the [versioned preprint](CITATION.cff) when referring to these results.
