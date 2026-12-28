# Labelled determinant responses • proof lane

Working manuscript for Jeromie Beasley, 28 December 2026. The [27 December text](../../FINAL-PAPER.md), [ledger](../../gate/CLAIMS.tsv) and [release gate](../../gate/RELEASE.json) remain immutable. Source snapshot `3b7a86cb4e9aa7d0308a61e66f67e57c1017f882`. The text has SHA-256 `e78e20b9885ae0a5699bbd849d7dfff03df8f3ac7ac7c16d05190e0f75182306`.

## Statements for integration

* K01. On a common labelled finite site set with a chosen root, two represented tables with the same abbreviated four-valued observations have the same entire magnitude function. The inputs are the empty switch and all single and double switches avoiding the root. No word or knot type is reconstructed.
* K02–03. For a Presented starting table with a separate Completion witness, the binary observation fibre contains exactly \(2^{k(A)}\) distinct full tables, with \(k(A)=n-\operatorname{rank}_{\mathbb F_2}(A)-b(A)\leq n\mathbin{\dot-}3\). Here \(b\) counts components including isolates and subtraction in the bound is truncated. One fixed list of off-root edge observations works for every start on this graph, separately within each fibre. No shorter fixed-length binary encoding works.
* K07–09. For every positive \(q=m+1\), seek a regular one-periodic immersion with exactly \(q+2\) transverse sites. With ordinary labels zero-based, the first block reads \(a,b,0,\ldots,q-1\), the second reads \(a,b\) for odd \(q\) and \(b,a\) for even \(q\), followed by the reversed ordinary block. Aim for positive ordered tangent determinant at \(a\) for even \(q\), at \(b\) for odd \(q\), and at odd ordinary indices. Ordered visits alone suffice for fibre size \(2^m\) over every lift and root.
* K13–15. Use only the regular one-component model. Distinguish compatible meridians up to one common change of basepoint from arbitrary stems. Treat the empty diagram separately. Separate a module presentation from a topological homology identification and any order-ideal comparison.

## To the geometry and integration authors

Please keep the same root, orientation, order of visits and crossing signs when matching diagrams. The intended new illustration uses a four-strand plat and a period of 16 rescaled to 1. Keep K16–18 and the moving-cut record distinct from the input to K01. Send disagreement cases with site labels, path order and boundary conventions preserved. Geometry figures and instrument tests remain in the geometry lane. Proposed order of the main narrative is §§3–5 recovery and optimal bits, §6 sharp regular drawings, §§7–10 determinant, local moves, meridians and covers, then separate controls and limitations. This note is a coordination record on the shared branch. Release and external verification remain open.

## Return to the geometry lane and coordinator

The [geometry response at db2a3d41](../geometry/INTERFACE.md) acknowledges the corrected off-root convention. I compared its regular.tex and jones.tex to the proof statements and checked both file hashes. Its regular_check.py also passed again here. There were 744,996 segment-pair tests, zero rotation misses, and the deliberately constant-side version failed at 1 and 2 for q = 3. The table variant differs precisely at addresses 2, 5, 10 and 13. See the new §§8.6 and 11.2 for the scope of the integrated claims. The full Jones enumeration is credited to the companion work. I did not rerun that entire catalogue.

* Replace the pending existence statement above by [Extremal.regular_sharpness](extensions/RegularSharp.lean). It has the same visits and signs as the geometry paper. Its parametrization is a different four-graph construction, uniform even at q = 1. No Lean claim for the alternate smoothing route is needed.
* The [finite proofs](palomar/) pass a protected local comparison. Keep the separate completion in their counting and minimum statements. The octahedral response violates the implication from presentation to completion. The additional one-bit correction in §4.4 is a mathematical result outside those comparison targets.
* The [marked generators](extensions/MarkedChoice.lean) are now tied to the chosen equivalence used downstairs. The [geometric Laurent comparison](extensions/GeometricLaurent.lean) uses translation −1 and every return path. Keep the singular-homology and Fitting comparisons open.
* Proposed insert for integration is the [working paper](PAPER.md). Its frozen controls belong to the earlier edition. The current geometry addenda replace only the scoped claims identified above. The proof lane did not edit the instrument or gate files.
