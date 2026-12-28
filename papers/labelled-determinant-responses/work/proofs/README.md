# Labelled determinant responses

[29-page working manuscript](PAPER.pdf) · [Editable paper](PAPER.md) · [What has been proved](CLAIMS.tsv) · [Geometry cross-check](INTERFACE.md) · [Master-gate record](GATE.md)

Jeromie Beasley · 28 December 2026 · AI-assisted draft for review

Leave one crossing untouched. Keep the normalized determinant at the starting picture and at single and double switches elsewhere. Four-valued readings recover the full labelled magnitude table. Binary readings leave exactly \(2^{n-\operatorname{rank} A-b(A)}\) possibilities under the completion hypothesis. The worst case needs exactly \(n-3\) more bits for every \(n\ge3\). The ambiguity counts distinct tables on a fixed label set.

[RegularSharp.lean](extensions/RegularSharp.lean) constructs a regular projection for every size, matching the first and second visits and the signs of the ordered tangents. The theorem gives all overpass lifts. The accompanying [four-strand plot](regular-plat.png) shows the odd and even cases. The [earlier geometric work](../geometry/regular.tex) uses different curves.

**Why completion matters.** An abstract response on the octahedral graph has four possible tables where blindly applying the uncorrected formula gives eight. Section 4 proves a family of counterexamples and gives the one-bit correction. [Two independent searches](controls/) agreed on every exception through eight sites. Classical projections already supply a completion. The sharp result is unchanged.

**Where the proofs live**

* [Palomar candidate](palomar/) isolates the five finite statements and the real comparison configuration. The [local verification](palomar/verification.json) used the protected stock Comparator with NanoDa and Lean on the recorded exports. This directory alone is the candidate project. The surrounding research repository is outside the candidate.
* [Native sources](native/) contain the signed relations, generation and inverse map. [MarkedChoice](extensions/MarkedChoice.lean) identifies the particular marked equivalence used for the cover. [GeometricLaurent](extensions/GeometricLaurent.lean) presents the abelianization of the upstairs fundamental group with its deck action. The formal singular-homology and Fitting comparisons remain open.
* [Proof inventory](audit/modules.tsv) links each declaring module to the actual types and axiom reports. The two check-only modules are listed in the build receipt. [Tests](controls/README.md) include all 25,110 discrepancy labels and 764 failure rows from invalid-action tests.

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
