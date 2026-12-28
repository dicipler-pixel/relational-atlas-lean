# Correction and counterexample review

**Scope.** This is a project-level review of 18 modules in the 28 December working paper. [Ledger](extension-review.tsv) records the 116 source declarations and the surrounding earlier work. [Types and axioms](modules.tsv) includes generated declarations. The independent Palomar project includes nine of these 18 modules. The two copies of each of those nine files match byte for byte. The original five protected statements retain their hypotheses.

## The characteristic-two distinction

For a Presented response let \(Q(x)=h_2(x)-h_2(0)\). Write \(R=\ker A\) for its **polar kernel**. Mathlib's quadratic radical requires both \(Q(v)=0\) and vanishing polarization against every argument. It therefore corresponds to the period space \(P\), which can be smaller than \(R\). In Mathlib v4.35.0 the membership lemma is `QuadraticMap.mem_radical_iff'`. The [current API](https://github.com/leanprover-community/mathlib4/blob/b7808c32e98265187e4a9da8ff7380cebbf94efc/Mathlib/LinearAlgebra/QuadraticForm/Radical.lean#L40-L58) uses `mem_radical_iff`. The equality theorem `radical_eq_ker_polarBilin` requires invertible 2, impossible here.

There is real prior overlap. Tau Ceti's [radical criterion](https://github.com/TauCetiProject/TauCeti/blob/aa5dd2c1ea44a2807f18a11e6cd3bf0d4290318c/TauCeti/LinearAlgebra/QuadraticForm/Radical.lean#L372-L383) characterizes equality by vanishing on the polar kernel. Its [product theorem](https://github.com/TauCetiProject/TauCeti/blob/aa5dd2c1ea44a2807f18a11e6cd3bf0d4290318c/TauCeti/LinearAlgebra/QuadraticForm/Radical.lean#L241-L256) already explains why two nonperiods can cancel. Its [binary Gauss-sum criterion](https://github.com/TauCetiProject/TauCeti/blob/aa5dd2c1ea44a2807f18a11e6cd3bf0d4290318c/TauCeti/LinearAlgebra/QuadraticForm/Arf/Basic.lean#L690-L700) gives a separate test. In terms of the actual response, \(\delta=1\) is equivalent to vanishing of the binary Gauss sum. The new Balance.delta_iff proves exactly this equivalence by translating the sum of signs of the observed bits. It does not assert a Lean identification with the external bundled API. That sum differs from the graph bracket over surviving diagonals.

The local work connects the actual mixed-difference readings, quaternary cut, compatible tables and selected edges. `Drift.slope` removes the completion requirement of `Readings.realize_slope` through `OffRoot.even`. A shared proof with an even-row hypothesis could serve both. `Corrected` already uses `quotKerEquivRange`, rank-nullity, `Select.choose` and the native off-root separation theorem.


## Review after swapping responsibilities

The count author checked the six-site proof against the ordered phase sum, including the discarded diagonals. The author of the single-copy representation challenged the dimension calculation on two components. The result is a second complete Lean example with a five-bit minimum and 32 tables. The independent challenge builder counted the successful edge choices separately. The integration pass checked each conclusion and its quantifiers against the proofs and repeated the numerical attacks. The exercise did not include independent human refereeing.

The sensitive steps in the new quotient proof are as follows.

1. The short record includes the baseline. On the fixed site set it extends to the whole binary record, and the compatible set can then be computed in the reference presentation. No completion assumption enters either conversion.
2. Translating by a fixed starting vector identifies the compatible tables with the image of the edge map on the exact period space. In the inverse direction any other start with that record differs by a period. The kernel of the restriction is the full-table kernel because equality of full tables implies equality after applying the code and binary reduction.
3. Rank-nullity for that restriction accounts for the component dimension. Rank-nullity for the scalar functional on the polar kernel accounts for the correction. The equality of dimensions precedes subtraction in natural numbers.
4. The selector proof separates the image by nonroot coordinates before any starting vector is introduced. The injection lower bound quantifies over all fixed-length binary encodings, not just subsets of edges. For the explicit failure two elements of the same fibre even have different values at the empty set. The positive test compares any two competitors through their common binary record.
5. The double example proves the presentation independently by restricting regular states on the two blocks, multiplying the phase norms and combining the mixed laws. A low period fixes the binary baseline. The starting magnitude can still change. Two shifts failing this condition on different blocks can therefore cancel. A separate enumeration compared entire magnitude rows.

## Reuse decisions

* The second review replaced three specialized finite-index constructions with Fin.forall_fin_add, Fin.sum_univ_add and Fin.appendEquiv. The product reordering uses Equiv.prodProdProdComm. The second calculation of the single-copy flag was removed in favour of Octahedron.delta_one. All 31 other paired theorem headers were retained.
* LinearMap.surjective_iff_ne_zero is available from an additional DivisionRing module. The pinned import closure used by the comparison has the simpler range_eq_top test. The existing argument supplies preimages for the two outputs directly, without adding any library lemma. The native Cut.baseline and Readings.realize_slope require completion. Their generalization here leaves the historical sources intact.
* The original Phase.sum_formula requires a separate parity premise. An integer two-coordinate calculation avoids it on the six-site graph. The product-code calculation tests only the four magnitude values realized by this example.
* The exact protected conjunction actual_fibre is narrower than four_tables. Both are specializations of the same proof. The full count, concrete two-edge examples, imbalance test and disjoint union are outside the protected targets.

The [upstream searches](correction-search.tsv) record 48 targeted queries and [these 29 PR titles](correction-PRs.tsv) were screened. Mathlib 44679 concerns dimension lemmas. Tau Ceti 73816 concerns quadric cone stabilizers and 73986 concerns Euler tours of the octahedron. These overlaps do not supply a proof of the determinant response statements. A complete semantic search of all alternate formulations and open pull requests across the historical project remains open. There is no priority or roadmap claim.

## Final source identity

The SHA-256 of the sorted lines of the 18 extension SHA-256 values, two spaces, basename and LF is `498fd906a60d195fde43a40fc6337d19c650534ef15f152fa5039543c514db5e`. The matching Challenge file has SHA-256 `c2c3f0e5924d38f7ab713c7087ab370d389d2ef7826057935225b46f2bab3dc8`. The proof dependency files included in both projects are Corrected, Drift, Octahedron, OctahedronBracket, OctahedronCode, OctahedronCount, OctahedronData, OctahedronDiag, OctahedronRank. The statement file is elaborated independently. Its 13 intended placeholders appear only on the challenge side. See the [Palomar audit](../palomar/AUDIT.md) for binder and elaboration changes.
