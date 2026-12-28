module
public import WMarked

@[expose] public section
noncomputable section
namespace Knot.Geometry.ClassicalProjection
open Set Knot.Sheets Knot.Sheets.Lanes Knot.Stem.Trace Knot.Wall

/-- The actual equivalence used by geometric_order sends its generators to the
positively oriented meridians. The basepoint path is common to all slots. -/
theorem chosen_marked_wirtinger (C : ClassicalProjection) (k : C.KnotLift)
    (r : C.Site) (x : C.Complement k) :
    let P := C.wirtinger k r x
    let m := Alex.meridian C.drawing (C.projection.above k) r P
    let R := Set.range (Wir.relator C.drawing (C.projection.above k) r)
    ∃ (T : Rails C k) (q : Path (show C.Complement k from T.start) x),
      (∀ i, ∃ p : Domain C, p.val.1 ∈ C.projection.slot
        (Wir.under C.drawing.visits (C.projection.above k) i + 1)) ∧
      (∀ i (p : Domain C), p.val.1 ∈ C.projection.slot
        (Wir.under C.drawing.visits (C.projection.above k) i + 1) →
        m i = FundamentalGroup.fundamentalGroupMulEquivOfPath q (element T.above_all p)⁻¹) ∧
      (FreeGroup.lift m = P.toMonoidHom.comp (PresentedGroup.mk R)) ∧
      Function.Surjective (FreeGroup.lift m) ∧
      (FreeGroup.lift m).ker = Subgroup.normalClosure R ∧
      ∀ i, Alex.degree C.drawing (C.projection.above k) r P (m i) = Multiplicative.ofAdd 1 := by
  intro P m R
  let T := Classical.choice (rails C k)
  let _ : PathConnectedSpace (C.Complement k) := complement_paths C k
  let q := PathConnectedSpace.somePath (show C.Complement k from T.start) x
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath q
  obtain ⟨_,_,_,slots,_⟩ := C.marked_wirtinger k r x
  have eval : FreeGroup.lift m = P.toMonoidHom.comp (PresentedGroup.mk R) := by
    apply FreeGroup.ext_hom
    intro i
    rw [FreeGroup.lift_apply_of]
    rfl
  refine ⟨T, q, slots, ?_, eval, ?_, ?_, Alex.degree_one _ _ _ P⟩
  · intro i p hp
    have h := T.geometric_circle r _ (Nat.succ_le_of_lt (under_bound C k i)) p hp
    rw [Wir.arc_after] at h
    exact congrArg e h
  · rw [eval]
    exact P.surjective.comp (PresentedGroup.mk_surjective R)
  · ext a
    rw [MonoidHom.mem_ker, eval]
    change P (PresentedGroup.mk R a) = 1 ↔ _
    rw [← map_one P, P.injective.eq_iff]
    exact PresentedGroup.mk_eq_one_iff

end Knot.Geometry.ClassicalProjection
