# Verification boundary · 28 December 2026

**Working edition. Release remains OPEN.** The [owner-controlled record](../../gate/RELEASE.json) has twelve open entries. The snapshot checker matched all six frozen hashes. The release checker returned 2, as expected for missing release evidence. Neither was edited. The [claim register](CLAIMS.tsv) records the evidence type, scope and limits of this edition.

## Formal input

The [pinned replay record](../proofs/audit/receipts.json) uses Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. It records a combined replay over 73 external roots of 245 modules and 4,060 declarations. The [declaration inventory](../proofs/audit/modules.tsv) has 243 contributing modules. The earlier 199-module count is included. Permitted axioms are propositional extensionality, classical choice and quotient soundness. No new Lean declarations were added. These are preserved receipts, not a new kernel run or a full clean dependency build performed during integration.

The [challenge](../proofs/palomar/Challenge.lean), [solution](../proofs/palomar/Solution.lean), [comparator](../proofs/palomar/comparator.json), [metadata](../proofs/palomar/formalization.yaml) and [local verification](../proofs/palomar/verification.json) are unchanged. Thirteen finite declarations were compared in protected local export mode. Three mutated inputs were rejected. Coverage excludes the disjoint-pair example, geometric realization, complement, cover, observation instruments and new propositions.

## Current comparison snapshots

The live Mathlib master examined was 7afdd1c2b0348aa306e4f50d4c48e05b4b5ee5e6. Tau Ceti main was 14737300615988e4a23e528695ecfb9b40c5c189, selecting Mathlib 3b556f815b813d7d43e156c4ffc2c07abb413ce0. Both select Lean 4.38.0-rc2. The policy and submission snapshots examined were 248e2df9927bb3af9d2c7f6fa92f31b62dbd559f and e6254aed82dfc3bace3b4a7109c2c29a1cca56e8. This identifies the versions only. The older accepted build target was preserved. An exhaustive modern API and generality audit, independent review of the whole integrated paper, owner approval and a fresh network-resolved Lake build remain open. There is no upstream contribution, external submission or registration in this revision.

## Current computations

The full and additional scripts ran with assertions enabled. The Fourier and square checks independently compare exact ambiguity witnesses by two arithmetic methods. The bracket, incidence, Smith, assigned-word and signed-form checks use separate implementations. The four-person internal cross-review is recorded by scope in [SOURCES.md](SOURCES.md). No external consensus is inferred.
