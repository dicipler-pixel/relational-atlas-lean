module
public import CrossPresentation
public import GenElements

@[expose] public section
noncomputable section
namespace Knot.Sheets.Lanes.Reject
/- A signed local relation can fail after reversing all meridians.
Three conjugate, non-involutive permutations detect this. -/
abbrev S := Equiv.Perm (Fin 4)
def o : S := Equiv.swap 0 1 * Equiv.swap 1 2
def u : S := Equiv.swap 0 1 * Equiv.swap 1 3
def v : S := o * u * o⁻¹

theorem correct : o * u = v * o := by simp [v,mul_assoc]

theorem switched : o * v ≠ u * o := by
  intro e
  exact (show (o * v) (0 : Fin 4) ≠ (u * o) (0 : Fin 4)
    by decide +kernel) (congrArg (fun x : S => x 0) e)

theorem reversed : o⁻¹ * u⁻¹ ≠ v⁻¹ * o⁻¹ := by
  intro e
  have j := congrArg Inv.inv e
  simp only [mul_inv_rev,inv_inv] at j
  exact switched j.symm

end Knot.Sheets.Lanes.Reject
#print axioms Knot.Sheets.Lanes.Rails.representation
#print axioms Knot.Sheets.Lanes.Rails.representation_arc
#print axioms Knot.Sheets.Relay.meridians_generate
#print axioms Knot.Stem.Trace.bottom
#print axioms Knot.Stem.Trace.slot_eq
