module

public import Knot.Cut

@[expose] public section


namespace Knot.Family

open Knot.Cut

/-- The two distinguished vertices are joined precisely when the number of
ordinary vertices is odd. Each ordinary vertex is joined to both of them. -/
def A (ι : Type) [Fintype ι] : Option (Option ι) → Option (Option ι) → ZMod 2
  | none, none => 0
  | some none, some none => 0
  | none, some none => Fintype.card ι
  | some none, none => Fintype.card ι
  | some (some _), some (some _) => 0
  | _, _ => 1

def p (ι : Type) [Fintype ι] : Option (Option ι) → ZMod 2
  | none => 1 + (Fintype.card ι : ZMod 2)
  | some none => 1 + (Fintype.card ι : ZMod 2)
  | some (some _) => 0

theorem hs (ι : Type) [Fintype ι] : ∀ i j, A ι i j = A ι j i := by
  rintro (_|(_|i)) (_|(_|j)) <;> rfl

theorem hz (ι : Type) [Fintype ι] : ∀ i, A ι i i = 0 := by
  rintro (_|(_|i)) <;> rfl


/-- The completion equation holds in both parities of the ordinary class. -/
theorem hp (ι : Type) [Fintype ι] : Completion (A ι) (p ι) := by
  have hcases : (Fintype.card ι : ZMod 2) = 0 ∨ (Fintype.card ι : ZMod 2) = 1 :=
    (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) _
  rintro (_|(_|i)) (_|(_|j)) <;>
    simp only [Fintype.sum_option, A, p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] <;>
    rcases hcases with h | h <;> simp only [h] <;> decide

end Knot.Family
