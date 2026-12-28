# Evidence and scope of What the Pair Keeps

Jeromie Beasley · 28 December 2026 · version 1.0

The question came from comparing the two sides of an illuminated surface, then moving, widening and reversing the observation windows. The unit of analysis in each experiment is listed below. No phase fraction, direction of pre-existing charge transport or gravitational effect was derived. The date identifies this analysis, not a new experiment.

## Experimental provenance

| ID | Actual source and material | Included | Excluded or unresolved |
|---|---|---|---|
| A | G. Klein, [anthracene](https://doi.org/10.1016/0009-2614(83)80563-6), [abstract](https://hero.epa.gov/reference/7619484/) | Published electron–fluorescence coincidence | No accessible shot list with both signs and an optical phase reference located. No digitized or reconstructed hits. |
| P | J.-W. Henke, H. Jeng, M. Sivis and C. Ropers, [paper](https://doi.org/10.1038/s41567-026-03508-9), [deposit](https://doi.org/10.5281/zenodo.22145272), CC BY 4.0 | Two original uncorrected supplementary Figure 3 count arrays at HWP 95°. The independent audit separately checks three author-processed profiles from supplementary Figure 4. | No raw shot list. No incident tagged photon, material readout after absorption or field reversal. No use of simulation, fitted arrays or prepared notebooks in the primary statistic. |
| H | S. Mikaelsson, Lund University [SND 1158 v1](https://doi.org/10.5878/dc7g-n289), [article](https://doi.org/10.1073/pnas.1921138117) | Detector events, positions and flight times. Columns interpreted by lengths and documentation. Separate acquisitions at nominal 0° and 90°. | Single acquisition per setting. No randomization, direct per-pulse phase monitor, solid or opposite field. No reconstructed momenta. |
| B | E. Isufi Neziri et al., [NiTCNE on Au](https://doi.org/10.1002/advs.202415266), [deposit](https://doi.org/10.5281/zenodo.10977169), CC BY 4.0 | Raw hysteresis records. The two signs are measured. | Scans are integrated. The auxiliary channel lacks a confirmed independent delayed wall readout. |

## Claim ledger

All paths in this section refer to the extracted replay package.

| Claim | Check and result | Boundary |
|---|---|---|
| P1 · pp. 1, 4 | results/henke/modes.csv and results/ports/orientation.csv independently give +60.820576° on 249,119 counts. Alternate rows, held-out spatial halves, bad axes, low contrast, port swaps, differential registration and alternative harmonics retained. | One spatial measurement. Selecting the carrier and orientation affects the answer. No ground for a universal angle. |
| P2 · p. 5 | results/local/local.csv preserves pooled pixels and each square’s port totals by conditional averaging. Offset and unshifted controls included. | Expected tables for a resolution test. These fractional cells never enter the empirical inputs. |
| P3 · pp. 6, 13 | analysis/swap/derived contains rational bounds and a feasible integer countertable. The independently implemented analysis/dual.py checks the universal limit using an interval bound without sorting. | Fixed carrier, sectors, port counts, exchange definition and sign. No inference on actual errors. No claim of formalizing the trigonometric certificate in Lean. |
| H1 · pp. 7–8 | results/stream and analysis/interaction. Separate raw event parsers, portfolio of cuts, every shifted table and both chronological directions. Count markers and labels audited. | The 34 by 34 diagnostic uses actual labels to standardize evaluation margins. No prospective single-shot accuracy claim. |
| H2 · pp. 9–10 | results/ranks and results/scale. Neighboring-window, stagger, quarter and eighth widths, full and partial reruns. Every fixed offset and balanced partition rule is in code. | The edge was selected on these records. In edge_family.csv strongest_edge uses the self-normalized contrast. Sparse bands dominate an unnormalized search. No p-values. |
| B1 · p. 11 | results/field and analysis/field. Independent field grid and 32 deduplicated scans. The label is recoverable from the scan schedule alone. | Photon helicity is different from the temporal phase. Adding an unidentified signal does not establish storage. |
| X1 · p. 12 | Proposed future experiment and possible observable. | Untested. Neither the design nor its equations imply technological feasibility or phase retention. |

## Local verification

Three investigators and a coordinator divided source recovery, interaction analysis, and adversarial checking. The second pass exchanged roles. A second implementation checked the Fourier orientation and held-out regions. Another reader attacked the selected helium boundary with other widths and rank statistics. A further pass compared all eligible edges. The 44 CSV files were regenerated and matched byte for byte in the reference environment. replay.log is the final receipt. Independent checks on the same data are not independent laboratory replications.

| Statement | Scope | Evidence |
|---|---|---|
| PairCounts.contrast_change_of_margins | Two row sums and one column sum force the remaining column and the signed 4x identity over integers. | formal/Solution.lean, independently written formal/Challenge.lean.in and formal/verification.txt |
| PairCounts.pooled_nonneg_iff | Nonnegativity of two specified oppositely shifted layers is equivalent to the intersection interval. | Same files, a rejected mutation on the upper endpoint and small finite exhaustive checks. |

The comparator script instantiates the fixed challenge types with the named proof terms. Lean 4.35.0 accepts the two applications, rejects a factor 3 instead of 4 and rejects removal of a capacity bound. Leanchecker replay and Nanoda on the restricted export passed. Direct lean4lean loading gave an incompatible header in the local environment. The trusted set shown by Lean is propext, Classical.choice and Quot.sound. This is a local check of the two finite statements only.

The 2 by 2 checkerboard move and matrix scaling are established tools. Relevant existing formal statements include [TauCeti.isMarkovBasis_two_by_two_table](https://github.com/TauCetiProject/TauCeti/blob/aa5dd2c1ea44a2807f18a11e6cd3bf0d4290318c/TauCeti/Examples/RingTheory/MvPolynomial/ToricIdeal.lean), [Matrix.IsDiagonalScaling.fin_two_eq](https://github.com/TauCetiProject/TauCeti/blob/aa5dd2c1ea44a2807f18a11e6cd3bf0d4290318c/TauCeti/Data/Matrix/Scaling/TwoByTwo.lean) and [Mathlib's doubly stochastic matrices](https://github.com/leanprover-community/mathlib4/blob/a75e65fc89ab867c3d7046a4b7bf28f7ce57eff9/Mathlib/Analysis/Convex/DoublyStochasticMatrix.lean). We make no claim that the elementary count identities are new. The local proof uses integer arithmetic from Init at the Atlas pin. The paper makes no upstream roadmap claim.

## Additional leads and failed matches

- [Optical spin transfer in a gated dot](https://doi.org/10.1038/s41467-019-10939-x) demonstrates the role of the initialized reference under field reversal. The electron is trapped.
- [Magnetism in GaN with europium](https://doi.org/10.1038/srep00969) compares luminescence and yield responses. Their spectra can emphasize different states. No usable paired pulse archive was identified.
- [Das et al.](https://doi.org/10.1002/aelm.202500352) report yield spectra and separate luminescence hysteresis. The supplementary workbook lacks the required link.
- [Oxide photoelectron–Auger coincidences](https://doi.org/10.1038/s41467-025-65314-w) involve a second departing electron. The supplied maps are processed and cannot stand in for raw hits.
- [Diamond and boron nitride coincidences](https://doi.org/10.5281/zenodo.8090907) have electron-beam input and archived energy–delay histograms. No shot-level optical tag.
- [Molecular coherence](https://doi.org/10.5281/zenodo.18472517) lacks the measured escaping-electron channel needed here. Calculations are excluded. [Tungsten photoemission](https://zenodo.org/records/12609441) has pulse identifiers but no documented phase-sensitive delayed material readout.

The search concerns accessible records. It cannot establish that the desired experiment has never been done. This manuscript remains a preprint.
