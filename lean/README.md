# Lean formalization

This directory contains the complete Lean 4.36.0 project for [Two hierarchies for resolution with symmetries](https://github.com/kirakirag/resolution-symmetries/releases/tag/v1.0.0) by **kirakirag**. The project imports only Lean’s standard library. Run `lake build` here, then import `Publication` to use the whole development.

## Where to start

The table maps the statements in the preprint to their declarations. [Plain-text types](../reports/statements.txt) are also available without a Lean installation.

| Paper | Source | Declarations |
| --- | --- | --- |
| Theorem 1 | [Hierarchies](Hierarchies.lean#L92) | `Hierarchies.local_support`, `reversal_count`, `support_two` |
| Corollary 5 | [ExactLocal](ExactLocal.lean#L14) | `Hierarchies.exact_local`, `cube_root_support`, `logarithmic_support` |
| Section 9 | [Bridge](Bridge.lean#L673) | `Referee.cubic_family` |
| Theorem 6 | [Histories](Histories.lean#L528) | `Histories.supportCuts`, `paddedCuts`, `signCuts`, `swapCuts` |
| Theorem 7 | [Boundary](Boundary.lean#L1090) | `Boundary.sourceBudget`, `oneBelow`, `cheaper` |

Here `n` is the ordering parameter and `N` counts names occurring in the formula. For a budget `k` evaluated at the actual value of `N`, [Review.scheduled](ExactSize.lean) assumes `1 ≤ k N` and `15 * (k N + 1) * n² ≤ N`. Corollary 5 takes the integer square root of `N / (15 * (k + 1))`. The logarithmic separation is uniform in `k`. Its polynomial comparison threshold may depend on the coefficient and degree.

## Definitions and proof structure

- [StaticProjection](StaticProjection.lean) defines the signed bijections, the premise sets, and a projection lemma for nested local copies. The proof systems are static.
- [Ancestry](Ancestry.lean) and [Explicit](Explicit.lean) add the requirements used in short proofs. `false` selects local copies, `true` global copies. All inputs are loaded before the first inference. The newest line comes first, so the final empty clause is at the head.
- [Relaxed](Relaxed.lean) allows weakening, tautologies and arbitrary pivot pairs for lower bounds. [Semantics](Semantics.lean) proves ordinary resolution soundness.
- The formulas are [OneMore.FA](Lift.lean), [SignHierarchy.input](SignFamily.lean) and [OneMore.FS](SwapFamily.lean). The global automorphisms are constructed in [SignMove](SignMove.lean) and [SwapUpper](SwapUpper.lean).
- [Bridge](Bridge.lean) restates the main results using chronological proofs, explicit forward images, and a separate sign bit. The translation uses the original separation theorems.
- [Histories](Histories.lean) gives a second lower-bound argument using the stability lemmas and the width game. In `Measured` proofs it charges only resolution inferences. For `Explain` trees with one clash per resolution and no clause weakening, it suffices to count distinct data projections of resolution conclusions, even across different explanations of the same clause.
- [Boundary](Boundary.lean) charges only names appearing in the copied line or its premises. These copies still extend to positive permutations. The resulting polynomial bounds concern a different cost convention.

## Reproduce the checks

From the parent directory of `lean/`, compare the manifest digest with the paper, then verify every source file.

```sh
sha256sum reports/source-sha256.txt
(cd lean && sha256sum -c ../reports/source-sha256.txt)
```

The manifest SHA-256 digest for v1.0.0 is

```text
1d4f7d61722dcc72c0482efb5075a762d29d00146cef18f8f1f8a6e85d86cde0
```

For the complete replay, run the following command from that same parent directory. Choose a new or empty results directory.

```sh
python3 reproduce.py --output new-results
```

The script uses Python 3.9+ with no third-party packages. The [recorded run](../reports/results.json) used x86-64 Linux, Lean 4.36.0, and the tools `leanchecker`, `leanchecker-paranoid`, `leanexport` and `nanoda_bin` available through `lake env`. The ordinary `lake build` requires no separate checker.

The script builds in an empty temporary directory and runs `leanchecker --fresh Publication`. It checks every name in the [theorem inventory](../reports/public-theorems.txt), collects [axiom reports](../reports/axioms.txt) and inspects the actual exported dependencies. The only exported axioms are `propext`, `Classical.choice` and `Quot.sound`. All three commands must accept the proof terms and reject a separate altered export. The optional `--skip-fresh` flag omits just the full fresh kernel replay.

OpenAI Codex and Anthropic Claude Opus 5.5 produced the Lean formalization. The Lean sources and reproduction script are distributed under [Apache 2.0](../LICENSE).
