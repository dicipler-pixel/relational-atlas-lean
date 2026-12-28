# Labelled determinant responses

[32-page working manuscript](PAPER.pdf) · [Editable paper](PAPER.md) · [What has been proved](CLAIMS.tsv) · [Geometry cross-check](INTERFACE.md) · [Master-gate record](GATE.md)

Jeromie Beasley · 28 December 2026 · AI-assisted draft for review

Leave one crossing untouched. Record the normalized determinant initially and after single and double switches elsewhere. Four-valued readings recover the whole labelled magnitude table. Binary readings leave exactly

$$2^{n-\mathrm{rank}_{\mathbb F_2}(A)-b(A)-\delta(A)}$$

possibilities for every presented system. Here $b$ counts components including isolates. The correction $\delta$ is one precisely when a binary kernel vector cuts two edges modulo four. Diagonal completion forces zero correction. The sharp $n-3$ result holds for every $n\ge3$.

[RegularSharp.lean](extensions/RegularSharp.lean) constructs a regular projection for every size, matching the first and second visits and the signs of the ordered tangents. The theorem gives all overpass lifts. The accompanying [four-strand plot](regular-plat.png) shows the odd and even cases. The [earlier geometric work](../geometry/regular.tex) uses different curves.

**Two checks on the one-bit correction**

| Example | Uncorrected count | Correct count | Minimum extra bits |
|---|---:|---:|---:|
| [One octahedron](extensions/OctahedronBits.lean) | 8 | 4 | 2 |
| [Two disjoint octahedra](extensions/DoubleCount.lean) | 64 | 32 | 5 |

![The six cut edges and all 64 low readings before and after the shift on sites 0, 2 and 4](octahedral-cut.png)

The [period theorem](extensions/Drift.lean) and [quotient proof](extensions/Corrected.lean) explain both rows. With two copies the changes can cancel. Multiplying the separate counts gives 16 and misses half the possibilities. The [edge control](extensions/EdgeControl.lean) proves that even two genuine edges can fail in the first row and exhibits a successful replacement. The [audit](audit/correction-review.md) distinguishes this application from the general theory of quadratic forms in characteristic two.

**Where the proofs live**

* [Palomar candidate](palomar/) isolates thirteen finite statements and the real comparison configuration. The [local verification](palomar/verification.json) used the protected stock Comparator with NanoDa and Lean on the recorded exports. This directory alone is the candidate project. The surrounding research repository is outside the candidate.
* [Native sources](native/) contain the signed relations, generation and inverse map. [MarkedChoice](extensions/MarkedChoice.lean) identifies the particular marked equivalence used for the cover. [GeometricLaurent](extensions/GeometricLaurent.lean) presents the abelianization of the upstairs fundamental group with its deck action. The formal singular-homology and Fitting comparisons remain open.
* [Proof inventory](audit/modules.tsv) links each declaring module to the actual types and axiom reports. The two check-only modules are listed in the build receipt. [Tests](controls/README.md) retain all 25,110 discrepancies through eight sites, every exceptional orbit at nine sites, 11,194 failed edge choices and 764 invalid-action rows.

## Replay

Start in this directory. Keep the native and Palomar environments separate. The checked project uses Lean 4.35.0. A fresh checkout needs access to the pinned Mathlib dependency and cache.

```sh
sha256sum -c SHA256SUMS
cd native/lean
lake exe cache get
JOBS=2 lake env python3 ../../replay.py
```

For the manuscript, use Pandoc and Tectonic from the directory containing PAPER.md with the two ancestor directories and their frozen figures in place.

```sh
pandoc -f markdown+tex_math_dollars --pdf-engine=tectonic --toc --toc-depth=1 PAPER.md -o typeset.pdf
python3 controls/pdf_images.py typeset.pdf PAPER.pdf
```

The original [27 December manuscript](../../FINAL-PAPER.md), [claim list](../../gate/CLAIMS.tsv) and [release manifest](../../gate/RELEASE.json) are unchanged. Release is blocked. This is a working branch, with no registry submission, official acceptance or owner merge.
