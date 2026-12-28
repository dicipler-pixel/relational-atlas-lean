import Knot.World
import Knot.Family
import Knot.Turns

/-!
PASS2 m2 checker certificate (distinct from PASS1 and from the GF(2)
Completion/idempotence bridge): for every size `m`, the extremal finite
spherical drawing and its global mirror (complemented turn vector) are both
valid `Drawing`s, have complementary turn at every site, and have the same
switched determinant tables and low-bit fibres on every switch vector.
This is a concrete family-level instantiation of visit-only rotation
irrelevance.
-/

noncomputable section
open Knot
open Knot.Count Knot.Conway

namespace Pair2Mirror

/-- Complementing the diagonal bits flips every orientation bit. -/
theorem orientation_compl {ι : Type} [Fintype ι] (p : Conway.Visits ι)
    (d : ι → Bool) :
    Regions.orientation p (fun i => !d i) = fun i => !(Regions.orientation p d i) := by
  funext i
  unfold Regions.orientation
  exact (show ∀ a : Count.F, ∀ b : Bool,
    decide (a + Bracket.bit (!b) = 1) = !(decide (a + Bracket.bit b = 1)) by decide)
    (Regions.shade p (p.left i)) (d i)

/-- The bit of the complemented Boolean sign is the complement of the
original diagonal entry. -/
theorem bit_sign_compl (x : Count.F) :
    Bracket.bit (!(decide (x = 1))) = 1 - x := by
  revert x
  decide

/-- Complementing `Family.p` satisfies the same expanded completion equation
for every finite index type. -/
theorem hp_compl (ι : Type) [Fintype ι] :
    Cut.Completion (Family.A ι) (fun i => 1 - Family.p ι i) := by
  have hcases : (Fintype.card ι : ZMod 2) = 0 ∨ (Fintype.card ι : ZMod 2) = 1 :=
    (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) _
  rintro (_|(_|i)) (_|(_|j)) <;>
    simp only [Fintype.sum_option, Family.A, Family.p, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] <;>
    rcases hcases with h | h <;> simp only [h] <;> decide

/-- The mirror drawing: same visits, complemented turn vector. -/
def mirror (m : ℕ) : Drawing (Knot.Site m) :=
  let p := Family.p (Fin (m + 1))
  let d : FamilyConway.Site (m + 1) → Bool := fun i => !(decide (p i = 1))
  Knot.Drawing.ofWord (FamilyConway.visits (m + 1)) d (by
    have hbit : Bracket.bit ∘ d = fun i => 1 - p i := by
      funext i
      exact bit_sign_compl (p i)
    rw [hbit]
    have hfam : Arcs.mat (FamilyConway.visits (m + 1)) = Family.A (Fin (m + 1)) :=
      Knot.Drawing.family_graph m
    rw [hfam]
    exact Knot.Plane.of_completion (hp_compl (Fin (m + 1))))

theorem mirror_visits (m : ℕ) :
    (mirror m).visits = (Knot.Drawing.extremal m).visits := rfl

/-- The mirror turn vector is the pointwise complement. -/
theorem mirror_turn (m : ℕ) :
    (mirror m).turn = fun i => !((Knot.Drawing.extremal m).turn i) := by
  funext i
  unfold mirror Knot.Drawing.extremal Knot.Drawing.ofWord
  have hbits : (fun i => !(decide (Family.p (Fin (m + 1)) i = 1))) =
      fun i => !(decide (Family.p (Fin (m + 1)) i = 1)) := rfl
  exact congrFun (orientation_compl (FamilyConway.visits (m + 1))
    (fun i => decide (Family.p (Fin (m + 1)) i = 1))) i

/-- The two turn vectors genuinely differ at every site. -/
theorem mirror_turn_ne (m : ℕ) (i : Knot.Site m) :
    (mirror m).turn i ≠ (Knot.Drawing.extremal m).turn i := by
  rw [mirror_turn]
  simp only
  cases (Knot.Drawing.extremal m).turn i <;> decide

/-- All switched tables agree despite complementary turn vectors. -/
theorem mirror_table (m : ℕ) (v : Knot.Site m → Bool) :
    (mirror m).table v = (Knot.Drawing.extremal m).table v :=
  Knot.Drawing.same_word (mirror m) (Knot.Drawing.extremal m) rfl v

/-- All low-bit records agree. -/
theorem mirror_bits (m : ℕ) (v : Knot.Site m → Bool) :
    (mirror m).bits v = (Knot.Drawing.extremal m).bits v := by
  unfold Drawing.bits
  rw [mirror_table]

/-- The compatible fibre cardinality is unchanged by the mirror. -/
theorem mirror_fibre (m : ℕ) (v : Knot.Site m → Bool) (r : Knot.Site m) :
    Nat.card (Drawing.possible r ((mirror m).bits v)) = 2 ^ m := by
  rw [mirror_bits]
  exact (Knot.Drawing.sharp m v r).2.1

#print axioms orientation_compl
#print axioms bit_sign_compl
#print axioms hp_compl
#print axioms mirror_turn
#print axioms mirror_turn_ne
#print axioms mirror_table
#print axioms mirror_bits
#print axioms mirror_fibre

end Pair2Mirror
