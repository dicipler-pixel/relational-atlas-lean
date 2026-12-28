module
public import GenSurjective

@[expose] public section
noncomputable section
namespace Knot.Sheets.Lanes.Rails
open Knot.Geometry
variable {C : ClassicalProjection} {k : C.KnotLift} (T : Rails C k)

/-- With no sites there is one open slot. Its passage loop already
generates every based homotopy class. -/
theorem empty_powers (h : IsEmpty C.Site) :
    Function.Surjective (zpowersHom _ (T.loop 0)) := by
  let g := zpowersHom _ (T.loop 0)
  have top : g.range = ⊤ := by
    apply T.loop_generators
    intro j hj
    rw [Fintype.card_eq_zero_iff.mpr h,zero_mul] at hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact ⟨Multiplicative.ofAdd (1:ℤ),by simp [g]⟩
  intro x
  exact show x ∈ g.range by rw [top]; exact Subgroup.mem_top _

/-- The integer reader is a left inverse to the powers map. Generation
proves surjectivity, so the distinguished geometric loop has infinite order. -/
theorem empty_of_read (h : IsEmpty C.Site)
    (single_read : ∃ f : FundamentalGroup (missing C k) T.start →* Multiplicative ℤ,
      f (T.loop 0) = Multiplicative.ofAdd (1:ℤ)) :
    ∃ e : Multiplicative ℤ ≃* FundamentalGroup (missing C k) T.start,
      e (Multiplicative.ofAdd (1:ℤ)) = T.loop 0 := by
  obtain ⟨f,hf⟩ := single_read
  have left : Function.LeftInverse f (zpowersHom _ (T.loop 0)) := by
    intro n
    rw [zpowersHom_apply,map_zpow,hf]
    apply Multiplicative.toAdd.injective
    simp
  refine ⟨MulEquiv.ofBijective _ ⟨left.injective,T.empty_powers h⟩,?_⟩
  change zpowersHom _ (T.loop 0) (Multiplicative.ofAdd (1:ℤ)) = T.loop 0
  simp

end Knot.Sheets.Lanes.Rails
