# Geometry evidence and limits

28 December 2026 · [Owner gate](../../gate/MASTER-GATE.md) · [Integration ledger](INTERFACE.md)

**Author question.** When a turn leaves the visible record unchanged, which additional labelled observation can detect the first difference? Hold the reader, the time origin, the allowed changes and the equivalence relation explicit. Retain the failures.

## Source lock

The parent is the [frozen 27 December paper](https://github.com/dicipler-pixel/relational-atlas-lean/tree/3b7a86cb4e9aa7d0308a61e66f67e57c1017f882/papers/labelled-determinant-responses). Its six display hashes are verified by the snapshot gate. The [manifest here](SHA256SUMS) covers every geometry file except itself. Only the required geometric inputs and replay material are included. The archived packages remain separate.

| Source object | SHA-256 | Role |
|---|---|---|
| FINAL-PAPER.md | e78e20b9885ae0a5699bbd849d7dfff03df8f3ac7ac7c16d05190e0f75182306 | Frozen sections 6, 8, 11, 12 and gaps |
| VOTKP-Comparison-Replay.zip | 2f980e6e7b76a550f775da788ec19d7a7ed093c034303ba567eb25df08e5a067 | Labelled braid inputs and previous comparison |
| knot/braids.json | 4f603a2a097a5f29a7df6c74f5572bdb0bf805f22559491b632d4f6f2bd49121 | Byte-preserved 249 inputs in this directory |
| knot/knots.csv | f7ed6053283f038cb335ea630ff7c78555e05856a44a795893cf30a220d5f3ce | Previous depths and three determinant values compared with new Fox calculation |
| Knot-Layers-v4.zip | 92bd121ff03dbe13c6da7167bfe353e645f03a90e054aced07cc975c18115ef2 | Original reader and contact controls |
| Knot-Comparison.zip | 803e16fc9dd53379cfb742770315ac79bae63b34a42b65b638bbe856b5b5c69b | Hidden turn, side windows and sampling |
| Tree-And-Knot-Lab.zip | 80fc8d114d7ac74adcc549adc9240be87eccb597e0109b604b365f77dc704ed5 | Matching nested mesh |
| nest/shape.raw | e279d79943f631a8f4fcb1dcf9ebcd8ccdd69623675186213ffa7221314e905d | Vertex decimals and cyclic face order |
| The_Inward_Eye_FFT.html | da814e1a9d37c73ba2b2bf9d631cfaad4701a285e57491bb5e6ead9c05670b59 | Directional instrument reference |
| The-Missing-Angle-Replay.zip | a2297fcca0f067a8362a40735d92442bdac4edb7ce3f107e8521b48720bf6f0f | Extracted sector and angular inputs, rational and numeric reader tests |

## Executed checks

Python 3.12.16, NumPy 2.3.5, SymPy 1.14.0, mpmath 1.3.0, Matplotlib 3.10.8. The roles listed here identify AI calculations and review, without an implication of independent human endorsement. This is a post-hoc study with access to prior results. No new blind experiment is claimed.

| Command or component of `python3 -B replay.py` | Builder and cross-check | Outcome |
|---|---|---|
| [origin](origin/replay.txt), [angular](angular/halfway.txt), [rays](sector/rays.txt), [sector](sector/proof.txt) | Geometry integration, comparison with saved inputs and direct ray minima | PASS, exit 0. 17 axes and 34 directed normals. One global gain at 8%, 95 misses. At 4.2183% the sector exists with zero sampled hits. |
| [continuous](instrument/replay.txt), [midpoint](instrument/middle.txt), [motion](instrument/full-turn.txt), [windows](windows.txt), [direct check](check_geometry.txt) | Windows builder, separate integration code, original v4 and named paths | PASS, exit 0. 204 numerical events agree with the certified words. Near the edge, errors of 0.0001, 0.0005, 0.001 and 0.0025 leave 2, 8, 15 and 38 unresolved decisions of 331. A 120-sample winding misses the turn. Order of inverse moves matters. The cube fails clearance between safe endpoints. |
| [Jones](jones.out), [Fox](fox.txt), [pair classification](persistent.csv) | Tie builder computed the state sum. Integration independently used integer Fox transfers and checked the spherical collar. | PASS, exit 0. The two classifications agree on every persistent pair. Reversing the second pole's frame incorrectly is a failed sign control. An exploratory bounded move search is excluded from the proof. |
| [Marked trial](marked.txt), [independent test](crosscheck.txt), [integer controls](controls.txt) | Integration builder, windows half-space calculation and regular-drawing checker using Fox edges | PASS, exit 0. Exhaustive common contexts for row and parity outputs. Retain 244 power ties, four-face contact without entry, empty stream and the upper-exit correction. |
| [Regular and cubic](regular_check.txt) | Regular-drawing builder, integration check of angles and closure, tie review | PASS, exit 0. 744,996 exact segment-pair checks over q = 2 through 64, plus all masks. Constant-side lenses fail. The general proof uses inequalities and local smoothing. |
| `python3 -B replay.py` | Integration, separate temporary rebuild | PASS, exit 0. 31 rebuilt files including all four calculated vector plates, byte comparisons. |
| `pdflatex -no-shell-escape -halt-on-error geometry.tex` twice | Integration, pdfTeX 1.40.26, TeX Live 2025 | PASS, exit 0. 19 pages. Repeated local PDF SHA-256 81eb3676ccfab457d1cfc4ee3996a2e9269a0fbb453109ddfb4070d9c80de6fd. Rendered contact sheets reviewed. Two loose lines, no overfull boxes or unresolved references. |

## Four checks and release

* **Owner and Atlas.** PASS for the scoped source lock, calculations and documented limits. The original requested independent mathematical review for the complete paper is OPEN. The present project neither tests unobserved physical knots nor extends the two variable-ratio prefixes to an infinite transport.
* **Mathlib.** NOT APPLICABLE to declaration additions here. This directory adds no Lean declarations, imports or wrappers. Upstream snapshot b7808c32e98265187e4a9da8ff7380cebbf94efc is distinct from the native v4.35.0 project. The formal bridge and integrated audit are OPEN.
* **Palomar.** OPEN. Policy snapshot 248e2df9927bb3af9d2c7f6fa92f31b62dbd559f. The proof lane reports a protected local comparison for five finite targets. See its [audit](../proofs/palomar/AUDIT.md). That receipt does not cover this geometry. No registry submission or acceptance.
* **Tau Ceti.** NOT APPLICABLE. There is no library PR or roadmap claim. Upstream reference aa5dd2c1ea44a2807f18a11e6cd3bf0d4290318c. No external action.
* **Integration.** From the paper root, `python3 gate/check_gate.py --snapshot` PASS, exit 0, six hashes. `python3 gate/check_gate.py --release` BLOCKED, exit 2, all 12 entries pending in the checked release manifest. The check tests bookkeeping. The final combined manuscript, formal coverage, independent review and owner release remain OPEN. No shared gate has been edited.
