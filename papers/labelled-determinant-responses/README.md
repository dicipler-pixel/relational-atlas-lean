# Labelled determinant responses
**Reconstruction, optimal information, and geometric realizations** — Jeromie Beasley

Public working branch, author review, 28 December 2026. The 27 December manuscript and reader PDF are preserved exactly below; this is a branch for preparing and checking the final paper, not a claim that the final verification has passed.

- [Frozen 27 December manuscript](FINAL-PAPER.md) · [25-page PDF](FINAL-PAPER.pdf)
- [Project master gate](gate/MASTER-GATE.md) · [claim/evidence ledger](gate/CLAIMS.tsv) · [release checklist](gate/RELEASE.json)
- `python3 gate/check_gate.py --snapshot` verifies the frozen paper and four figures.
- `python3 gate/check_gate.py --release` refuses release until the required proof and review evidence is supplied. It checks receipts and hashes, not the mathematics itself.

The earlier archive reported 16 accepted workers and 32 role-swapped passes; paper statements distinguish prior formal receipts, new standalone formal results, mathematical proofs, finite computations, source-only results and open gaps. Keep all of them distinct. No registry submission or merge has been made. Source archives, unrelated research, raw worker logs, and private files are not published here.
