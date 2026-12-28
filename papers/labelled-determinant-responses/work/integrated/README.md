# What a crossing keeps

**Jeromie Beasley · 28 December 2026 · Integrated working edition**

[Read the paper](PAPER.pdf) · [Math source](PAPER.md) · [Figures](figures/) · [Claim register](CLAIMS.tsv) · [Failures](FAILURES.md) · [Source ledger](SOURCES.md) · [Verification scope](GATE.md)

Start at §1 with two switches on a three-row braid. The paper follows the same question from a labelled determinant table through the complement and the module of its cyclic cover to two marked observations of the same closure. The abstract count is $2^{n-\operatorname{rank}_2 A-b(A)-\delta(A)}$. A completion suffices for the correction to vanish. The geometric worst case remains $n-3$ additional bits for $n\ge3$. Section 3.2 proves the depth-one test. Section 12 distinguishes the two meanings of an unknown background.

This directory sits beside [proofs](../proofs/) and [geometry](../geometry/). Keep that layout. Human review and the [release gate](../../gate/RELEASE.json) are open.

## Reproduce

Use Python 3.12, the versions in [requirements.txt](requirements.txt), a C++17 compiler and bash. Run from this directory with assertions enabled. The full run uses the hash-checked KnotInfo release.

```sh
sha256sum -c SHA256SUMS
(cd ../proofs && sha256sum -c SHA256SUMS)
(cd ../geometry && sha256sum -c SHA256SUMS)
python3 -m pip install -r requirements.txt
bash replay/check.sh --full
bash replay/additional.sh
python3 ../../gate/check_gate.py --snapshot
```

Omit `--full` for the shorter run without the specialized roots, nine-site and geometry suites. The additional script checks 16,453 component measurement families, the second digit, Smith comparisons, quartic, labelled window and projector controls. See [root methods](replay/roots/README.md), [path and block methods](replay/history/README.md), [larger enumeration](../proofs/controls/), [formal replay](../proofs/GATE.md) and [comparison evidence](../proofs/palomar/verification.json).

For a reading copy after editing, install Pandoc and Tectonic with its TeX resources.

```sh
pandoc -f markdown+tex_math_dollars --pdf-engine=tectonic PAPER.md -o reading-copy.pdf
```

The Markdown includes mathematics, figure paths, heading styles and contents. The byte digest identifies the delivered PDF. TeX caches, font versions, PDF identifiers and timestamps can affect a rebuild.

## Regenerating the figures

The four December 27 figures are exact preserved assets. The octahedral and regular-curve plots are the two exact proof-edition assets. Four computed vector plates come from the geometry replay. Run these generators in a scratch copy to reproduce the other four.

```sh
python3 -B replay/plane_figure.py
python3 -B replay/face_cover.py
python3 -B replay/fourier_figure.py ../geometry replay/fourier_context.csv figures/fourier-context.pdf
python3 -B replay/roots/draw.py --output figures/silent-roots.png
```

The row-by-row adversarial record is [fourier_context.csv](replay/fourier_context.csv). The first row is bit zero. An empty mask field in a robust case means there is no counterexample.
