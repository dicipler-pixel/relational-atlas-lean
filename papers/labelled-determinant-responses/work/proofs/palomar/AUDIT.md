# Local proof audit, 28 December 2026

The scope is K01, K02, K03 and the finite algebra behind K07. All claims here refer to the five theorem targets in this directory. The official registry and the owner's final release gate remain open.

## What is held fixed

The manuscript SHA-256 is `e78e20b9885ae0a5699bbd849d7dfff03df8f3ac7ac7c16d05190e0f75182306` at [the frozen paper](https://github.com/dicipler-pixel/relational-atlas-lean/blob/3b7a86cb4e9aa7d0308a61e66f67e57c1017f882/papers/labelled-determinant-responses/FINAL-PAPER.md). The earlier 199-module source archive SHA-256 is `e66df23c366ddd2ae750a2e829f055c841f358c7bc76d685ae1e35d93897c7a1`. The 22-module closure here suffices for the selected proof comparison.

The first independent statement freeze was `4431ea921d843648641ea737609f433c8641d4cb88b859cb7998b18bb72ca778`. Reconstruction failed exact type comparison because auto-implicit variables followed the other binders. The corrected statement adds exactly `variable {A : ι → ι → Bool} {x y : ι → Bool}` before the decidable-equality binder in `Knot.Bracket`. This preserves all mathematical hypotheses and conclusions. Deleting line 74 recovers the first freeze. The second freeze is `864f5fbdf8efd72125abee5b14518161ab32413b6bdefc5963e95da5dc70875f`. A second agent checked the quantifiers and scope against the paper. The new proofs were assembled after the first freeze. This history precludes claiming a one-pass blind test.

Five intentional statement holes occur in `Challenge.lean`. There are no definition holes. The solution, compiled separately, uses only `propext`, `Classical.choice` and `Quot.sound` for every target. [elaborated.txt](elaborated.txt) reports the exact `#check @...` and `#print axioms` results for the solution. Printing each type in a separate challenge session gave identical text. The kernel comparison additionally traverses the constants in each statement.

## Reuse and generality

[declarations.tsv](declarations.tsv) lists 50 statement definitions, structures, instances or abbreviations plus the five claims. All 50 are mirrored in the single permitted-import challenge because the verifier must check their meaning independently. The second implementation is in the native source, and there is no new solution wrapper for the three existing proofs.

| Added proof | Reuse decision | Scope check |
| --- | --- | --- |
| `Knot.Protocol.short_fibre` | `fits_eq` transports the short record to a full low fibre. `Universal.count` counts it, `Components.cost_eq` identifies the component quotient, and `Count.bound` uses symmetry and zero diagonal derived from the reference presentation. | The earlier `Knot.count_tables` counts a full low record. The target requires the short one. Completion applies to the reference alone. |
| `Knot.Protocol.exact_sharpness` | `Knot.sharp`, `Knot.family_presented`, `Family.hp`, `Sharp.rank_two`, `Sharp.block_one`, `Sharp.equality`, `Components.blocks_eq` and `Protocol.sharp_short` supply the conjunction. | The earlier `sharp_short` gives the cardinality. This target binds the same matrix, response, completion, component count and rank to all starts and roots. Taking the ordinary witness 0 is legal even at $m=0$, since the ordinary class is $\mathrm{Fin}(m+1)$. |

Searches for `short_fibre`, `exact_sharpness` and `interlacement` gave no direct hits in the pinned Mathlib tree or in GitHub's default-branch Mathlib code search. The joint knot and determinant search on the latter returned a bibliography file. This is a limited API search. It cannot establish priority.

The following standard results were checked at the [target Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and [current upstream revision](https://github.com/leanprover-community/mathlib4/tree/b7808c32e98265187e4a9da8ff7380cebbf94efc). Both have rank-nullity for a finite domain in `LinearAlgebra/FiniteDimensional/Lemmas.lean`, `Submodule.finrank_map_subtype_eq` in `LinearAlgebra/Dimension/Finrank.lean` and the surjection dimension inequality in `LinearAlgebra/Dimension/StrongRankCondition.lean`. The native proof uses these results directly. `Module.card_eq_pow_finrank` in `FieldTheory/Finiteness.lean` is an alternative with explicit finite types for field and space. The preserved native `Count.size` uses `Nat.card` with a finite module hypothesis and proves its specialization via `Module.finBasis`. No such helper was added. A full modern API audit of every historical declaration and every other paper lane remains open.

## Failure and recovery ledger

| Test | Local result | What it means |
| --- | --- | --- |
| First statement freeze, original solution | FAIL, Comparator exit 1 at `Knot.Bracket.reconstruct` | Implicit binder order differed. One explicit variable line fixed the order. |
| First diagnostic print | FAIL, unknown `pp.width` | Removed the unsupported display option. Both bare type audits reran successfully. |
| Second freeze, original solution | FAIL, Comparator exit 1 at `Knot.Response.low` | Printed types agreed, but generated constants differed. The diagnostics found 21 differing reducibility hints in the statement closure. |
| Import alignment | PASS, no hint differences among the 51 exported `Knot` definitions examined | Added `public import Mathlib.Algebra.Field.ZMod` at line 2 in both `Bracket` and `Cut`. This puts the same field instance in scope at elaboration. [sources.tsv](sources.tsv) records both versions. The statement remained frozen. |
| Rebuilt sources | PASS, all 22 modules, then `Solution.lean`, exit 0 | Direct Lean compilation used a fresh output directory with the pinned dependencies. Only `Challenge.lean` reported the five intentional holes. |
| Replace $n-3$ by $n-4$ | PASS as a rejection, Comparator exit 1, `Knot.Protocol.short_fibre` | The false statement is independently contradicted at $m=1$, where $n=4$ and $k=1$. A comparison mismatch tests statement sensitivity. |
| Protected host kernels | FAIL, exit 1 | The host denied bubblewrap's `NETLINK_ROUTE` socket. No sandbox option was weakened. The same stock verifier was run in an offline Linux guest. |
| Standalone con-ron | PASS, exit 0 | Both the pre-alignment and final solution exports were accepted with `--verified --jobs=2`, each containing 16,876 declarations. |
| Additional mutation of the short-record definition | OPEN | Interrupted before export under resource pressure. The real definition mismatch above remains an observed rejection. |
| Lake package check | PASS for `lake check-build` with local dependency paths | An initial default target list scoped the library too narrowly. The corrected `Knot.+` glob includes the full closure. |
| Fresh network-resolved Lake build | OPEN | The local offline dry run found stale dependency traces. Two isolated trials exposed a read-only trace and a missing module under the first target list. Rebuilding stale Mathlib dependencies in alternate scratch trees was stopped to conserve resources. Direct Lean replay used no stale project object files. |
| Protected comparison of pinned exports | PASS, exit 0 | The unmodified local Comparator checked all five targets in a networkless guest. The isolation probe and all three hash checks passed. Both NanoDa and the Lean kernel accepted. See [verification.json](verification.json) and [exports.sha256](exports.sha256). |

## A witness against the stronger bound

Set $n=4$, with two distinguished sites and two ordinary sites. Use the completed bipartite graph $K_{2,2}$, with diagonal $p=(1,1,0,0)$. Compare the all-positive start with the start that reverses just the two distinguished signs. At any common switch set the magnitudes are $|1-t|$ and $|1+t|$ where $t=(X+Y)(U+V)$ belongs to $\{-4,0,4\}$. The pair is either $(1,1)$ or a permutation of $(3,5)$. The latter values have four-valued codes 3 and 1 but both have low bit 1. Hence the low records match at every subset although the baselines are 3 and 5. The stronger claim would permit only $2^{4-4}=1$ table. An independent enumeration of all 16 starts and all four omitted sites in this fixed model returned exactly those two tables in the indicated fibre.

## Policy and deployment

The [Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/248e2df9927bb3af9d2c7f6fa92f31b62dbd559f/CONTRIBUTING.md) and [submission toolchains](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/toolchains.json) were checked separately. Lean 4.35.0 is above the minimum v4.35.0-rc2 and outside the exclusion v4.38.0-rc1. It is outside the guaranteed [Verso window](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/verso-toolchains.json). The independent challenge has 299 lines and imports Mathlib alone. No project source occurs in its import closure. The current Mathlib master targets Lean 4.38.0-rc2 and is recorded for API review only. This project has no Tau Ceti dependency or proposed contribution.

The metadata passed local validation against the upstream v0.4 [formalization schema](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/formalization.schema.json), SHA-256 `7fe9f0ef41b2e2cb9cad079a7e15e58a521fb948ea4e3860dd863e6732ad5c60`. Both arXiv and both MSC entries exist in the pinned submission taxonomies. The project uses the parent's MIT license. The project manifest carries the target Mathlib revision and its inherited package revisions. Full checkout scans, official tool and sandbox pins, rendering, registry verification and final human authorization have not been run here.
