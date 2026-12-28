module
public import Corrected
public import OctahedronRank

@[expose] public section
noncomputable section
namespace Octahedron
open Knot Knot.Count Knot.Response

/-- The same six-site example has exactly four compatible tables at each
attainable record. Every choice of omitted root admits a fixed two-edge list. -/
theorem four_tables :
    Drift.delta mat = 1 ∧ cost mat = 3 ∧
    (∀ x, Nat.card (Universal.compatible (low mag x)) = 4) ∧
    (∀ r x, Nat.card (Protocol.fits r (low mag x)) = 4) ∧
    (∀ r x l, Nonempty (↥(Protocol.fits r (low mag x)) ↪ (Fin l → F)) ↔ 2 ≤ l) ∧
    ∀ r, ∃ g : Fin 2 → Protocol.Edge mat r, ∀ x,
      Set.InjOn (fun (t : Finset (Fin 6) → ℕ) l =>
        OffRoot.extra t (g l).val.1 (g l).val.2) (Protocol.fits r (low mag x)) := by
  have defect := delta_one
  have k : cost mat - Drift.delta mat = 2 := by rw [uncorrected.2.2, defect]
  refine ⟨defect, uncorrected.2.2, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Corrected.count presented, k]
    rfl
  · intro r x
    rw [Corrected.short_count presented, k]
    rfl
  · intro r x l
    rw [Corrected.minimum presented, k]
  · intro r
    have h := Corrected.optimal_selection presented r
    rw [k] at h
    exact h

end Octahedron
