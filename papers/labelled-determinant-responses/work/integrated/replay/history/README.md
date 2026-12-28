# Independent finite checks

Run these commands from this folder with ordinary Python 3.10 or newer. Keep assertions enabled. If the edition has been moved, use the absolute path to the adjacent geometry edition's braids.json.

    python3 -B controls.py > /tmp/knot-history-controls.json
    cmp /tmp/knot-history-controls.json expected.json
    python3 -B blocks.py ../../../geometry/braids.json
    python3 -B words.py ../../../geometry/braids.json > /tmp/knot-history-paths.json
    cmp /tmp/knot-history-paths.json paths.json

The controls test the signed update, the nonsymmetric counterexample, the 16 turn choices, both four-generator presentations, their 32 deleted minors, all 14,400 ordered permutation pairs and the free-word reductions. Take the minimum nonzero coefficient degree before normalizing the sign of a cofactor. The repaired example includes a monomial shift. The initial assumption that every shift was zero failed.

The block test uses the public square evaluator in ../squares.py. It computes both Tait partitions directly by joining fundamental cycles on cyclic gap regions. It covers the 249 input words, three local controls and 62,001 ordered splices. The polynomial root-bound and binary64 tests are arithmetic counterexamples. No realization by knots is claimed for those inputs.

The word search independently generates a certificate for each of 249 fixed-position optima. It does not consult paths.json until the external comparison. The JSON keys are the public word labels. Within each record, changes gives zero-based original positions. Start with those signs reversed, then rotate to the lexicographically least cyclic representative. A route entry gives a further zero-based left shift and an operation at the front. Always renormalize via least cyclic rotation after the operation. See the paper for the six braid signs, commuting rule, cancellation and removal of a single extreme letter with possible lane renumbering.

The smaller list records every strictly cheaper determinant-one survivor and its normalized Laurent coefficients as a map from powers to integers. Every other strictly cheaper switch choice failed the determinant test. The retries list preserves unsuccessful searches at the selected cost before a certificate was reached. Failed simplification is never used as an exclusion. The 249 paths have 2,651 explicit operations with rotations folded into the records. This count differs from the earlier 2,766-operation search because the paths and rotation accounting differ.

These are finite checks. They use integer or exact combinatorial arithmetic except for the deliberate test of floating-point rounding. They are independent of the Lean verification and the protected comparator. The historical theta, potential and larger adversarial experiments are described separately in the text.
