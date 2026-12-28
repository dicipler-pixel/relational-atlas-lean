# What the Pair Keeps

**Jeromie Beasley · public research preprint 1.0 · 28 December 2026**

[Read the 14-page paper](What-the-Pair-Keeps.pdf) · [Reproduce the analysis](Pair-Replay.zip) · [Evidence and limitations](EVIDENCE.md)

A photoelectron leaves a crystal. An excitation in the crystal can still give off light. Can the two records together retain a phase that neither detector could read alone?

In a related experiment with the direction of excitation reversed, we measured a **60.82° difference in electron fringe phase** between two photon ports. On the 34-sector projection of those data, the smallest change that reverses the signed quadrature while preserving **every sector count and both port totals** is exactly **5,071 pairwise label exchanges**. That number measures sensitivity under a specified mathematical operation. It is not an estimate of detector mistakes.

In helium, a contrast between neighboring flight-time windows persisted in nine of ten chronological comparisons. A narrower window erased the apparent sign crossing. In the magnetic sweeps, acquisition order alone recovered every light label. The paper retains both results and the controls that limit them.

**The question about phase after absorption is still open.** No archive used here provides randomized incident phase, a coincident escaping electron and delayed phase-sensitive read of the same solid under both field signs. Spatial fringe phase, carrier-envelope phase, and circular polarization are separate observables. The records are never stitched together.

The replay archive contains the native paper source, 44 numerical tables, analysis scripts, negative controls and two local Lean proofs. Original detector files stay in their source repositories. The paper, software and data credits are in the evidence record. This companion adds no results to the main Atlas theorem count.

## Replay from the extracted archive

Use Python 3.12 with NumPy 2.3.5, SciPy 1.17.0 and mpmath 1.3.0. Use assertions. Commands assume a shell in the extracted folder.

```bash
sha256sum -c SHA256SUMS
python3 reproduce.py ../inputs --fetch
```

The second command retrieves missing publicly accessible files into a separate folder and rechecks all results in a temporary directory. It uses approximately 226 MB of downloads. If you have a separate input copy with the two ZIPs and the selected Henke members, omit --fetch and pass its extracted inputs directory. Do not extract the nested experimental ZIPs. If the source server declines byte ranges, download the complete Henke ZIP from [the record](https://doi.org/10.5281/zenodo.22145272) and run the copy of analysis/henke/fetch.py in an otherwise empty inputs directory with that ZIP as its argument.

### Small checks without a data download

```bash
python3 analysis/swap/swap.py results/henke/arcs.csv ../new-certificate
python3 analysis/dual.py results/henke/arcs.csv
python3 formal/verify.py
```

The first command uses only the Python standard library and the published count table. Its output directory must be new. The second uses mpmath. The last requires the official Lean 4.35.0 distribution with lean, leanchecker, leanexport and nanoda_bin on PATH. There is no dependency on a repository-wide Lake build. This local proof check is separate from any registry submission or external review.

To rebuild the PDF use ReportLab and paper.py. PAIR_FONTS selects the directory with lora/Lora_400Regular.ttf, ibm-plex-sans/IBMPlexSans_400Regular.ttf and the corresponding 400Regular_Italic and 700Bold variants. PAIR_MATH selects DejaVuSans.ttf. The PDF and plots are already included. Numerical byte comparisons are sensitive to changes in library versions and platform.

© 2026 Jeromie Beasley. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for new text and figures. MIT for the original code. Source data retain their authors’ terms. AI assisted with search, calculations, formalization, writing and review.
