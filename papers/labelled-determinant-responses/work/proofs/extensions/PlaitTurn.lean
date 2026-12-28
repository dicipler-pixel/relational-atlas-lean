module

public import PlaitCross
public import PlaitOrder
@[expose] public section
noncomputable section
namespace Extremal
open Knot.FamilyConway

/-- The sign computed from the ordered velocities is precisely the
original rotation bit, with no mirror choice or extra turn hypothesis. -/
theorem turn_desired (m : ℕ) (i : Site (m+1)) :
    (Knot.Drawing.extremal m).turn i = true ↔ desired i := by
  have l : (visits (m+1)).left i ≤ m+1+1 := by
    rcases i with (_|(_|i)) <;> simp [visits,left]
    omega
  change decide (Knot.Regions.shade (visits (m+1)) ((visits (m+1)).left i) +
      Knot.Bracket.bit (decide (Knot.Family.p (Fin (m+1)) i = 1)) = 1) = true ↔ desired i
  rw [decide_eq_true_eq,first_shade _ l]
  have bit : ∀ a : ZMod 2, Knot.Bracket.bit (decide (a = 1)) = a := by decide
  rw [bit]
  have par (n : ℕ) : (n : ZMod 2) = 1 ↔ ¬ Even n :=
    ZMod.natCast_eq_one_iff_odd.trans Nat.not_even_iff_odd.symm
  have inv (a : ZMod 2) : 1+a = 1 ↔ ¬ a = 1 :=
    (show ∀ b : ZMod 2, 1+b = 1 ↔ ¬ b = 1 by decide) a
  have two (a : ZMod 2) : 1+(1+a) = a :=
    (show ∀ b : ZMod 2, 1+(1+b) = b by decide) a
  rcases i with (_|(_|i))
  · simp only [desired,visits,left,Knot.Family.p,Fintype.card_fin,Nat.cast_zero,zero_add,
      inv,par,not_not]
  · simp only [desired,visits,left,Knot.Family.p,Fintype.card_fin,Nat.cast_one,two,par]
  · simp only [desired,visits,left,Knot.Family.p,Nat.cast_add,add_zero,
      show (↑(2:ℕ) : ZMod 2) = 0 by decide,par]

end Extremal
end
