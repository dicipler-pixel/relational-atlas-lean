# Labelled determinant responses · Geometry and instruments

Jeromie Beasley · 28 December 2026 · AI-assisted working manuscript

[Read the 19-page paper](geometry.pdf) · [TeX](geometry.tex) · [Claim and proof handoff](INTERFACE.md) · [Checks and source versions](EVIDENCE.md) · [Checksums](SHA256SUMS)

**Which switch was made if the closed knots agree?** For these 249 braid presentations the determinant test leaves 1,384 pairs tied under every allowed follow-up. Explicit closed-braid motions explain all of them. A calibrated reader with a marked seam separates the two original histories even when the knots are isotopic. One must specify whether to preserve the seam and the apparatus during an equivalence.

The new detector reads a prescribed spatial realization of the actual catalogue. These files contain no experimental trajectories. The original trefoil scan, hidden-turn curves and gap-wall scan are three separate controls. No claim is made about a new knot invariant.

## Sections to integrate

| Source | Destination in the [frozen manuscript](../../FINAL-PAPER.md) | Result |
|---|---|---|
| [Reader](reader.tex) | 12.1–12.2 | Derive the 17 axes, distinguish face and vertex actions, locate an FFT blind interval. |
| [Windows](windows.tex) | 12, marked instrument supplement | Predict the next contact, recover a hidden turn, test ordered undo and continuous clearance. |
| [Braid motions and Jones](jones.tex) | 11.2 | Resolve the finite persistent set by two sufficient geometric conditions and check the converse on these words. |
| [Marked switches](marked.tex) | 11.2, 12 and supplementary K18 | Derive the gate intervals, first event, phase margin, optimal row and parity counts. Keep both directions of shell exit. |
| [Regular drawings](regular.tex) | 6.2–6.4, 8 | Give a regular drawing for every positive q, local height-order transport and a closed four-mask failure. |

## Inspect the calculations

| Figure | Equation source | Data and rendering |
|---|---|---|
| [The next entry](edge.pdf) | Windows §2.1, scale 0.627, half-angle yaw | [Two histories](marked_history.csv), [331 distances](seam.csv), [renderer](figures.py) |
| [Side gate and FFT](windows.pdf) | Windows §2.2 and Reader §1.2 | [Side events](side_hits.csv), [first-hit indicator](sector/input.json), [96 rulers](sector/all96.csv), [renderer](figures.py) |
| [Collar and switch timing](collar.pdf) | Braid motions §3.2 and Marked switches §§4.2–4.3 | [Pair records](marked.csv), [equations](check_geometry.py), [renderer](figures.py) |
| [Cubic move and closure](regular.pdf) | Regular drawings §5.3 | [Boundary transfers](regular_check.py), [16 minors](regular_check.txt), [renderer](regular_plot.py) |

Use [fox.csv](fox.csv) for the entire pair list, [persistent.csv](persistent.csv) for the move certificate type, [classes.csv](classes.csv) for switch classes and parity masks and [covers.csv](covers.csv) for individual row queries. Word names identify fixed input records. Rows, slots and faces start at one. Bit 0 in each mask corresponds to row 1. A context omits both compared rows. The recut fields in [marked.csv](marked.csv) compare the two single switches with no other switches. One means separated. The time column uses row units from the marked seam. Exact simultaneous faces form one event. Positive face numbers denote entry, while a positive side event denotes increasing azimuth.

## Replay from this folder

Use Python 3.12 with the package versions in [requirements.in](requirements.in). A TeX Live installation with pdfLaTeX builds the manuscript independently of the Python replay. No network calls are needed after installing dependencies.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py
pdflatex -no-shell-escape -halt-on-error geometry.tex
pdflatex -no-shell-escape -halt-on-error geometry.tex
cd ../..
python3 gate/check_gate.py --snapshot
python3 gate/check_gate.py --release
```

The replay checks the manifest first and recomputes the 31 data, text and figure outputs in temporary storage. It compares bytes on the recorded software stack. A different math library, font or PDF backend may change bytes. Inspect mismatches, never replace a failed receipt automatically. The final release command is expected to refuse release until the owner gate has the separate required evidence. This folder supplies a working section draft and scoped checks only.
