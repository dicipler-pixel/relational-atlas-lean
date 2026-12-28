module
public import WKernel

@[expose] public section
noncomputable section
namespace Knot.Geometry.ClassicalProjection
open Set Knot.Sheets Knot.Sheets.Lanes Knot.Stem.Trace Knot.Wall

/-- Full geometric presentation at a user-selected basepoint. Any safe
positive-normal circle in each outgoing slot is allowed. All are transported
by the SAME basepoint change and oriented with positive-side descent. -/
theorem marked_wirtinger (C : ClassicalProjection) (k : C.KnotLift)
    (r : C.Site) (x : C.Complement k) :
    ∃ (T : Rails C k) (q : Path (show C.Complement k from T.start) x)
      (m : C.Site → C.PiOne k x),
      (∀ i, ∃ p : Domain C, p.val.1 ∈ C.projection.slot
        (Wir.under C.drawing.visits (C.projection.above k) i + 1)) ∧
      (∀ i (p : Domain C), p.val.1 ∈ C.projection.slot
        (Wir.under C.drawing.visits (C.projection.above k) i + 1) →
        m i = FundamentalGroup.fundamentalGroupMulEquivOfPath q (element T.above_all p)⁻¹) ∧
      Function.Surjective (FreeGroup.lift m) ∧
      (FreeGroup.lift m).ker =
        Subgroup.normalClosure (Set.range (Wir.relator C.drawing (C.projection.above k) r)) := by
  obtain ⟨T⟩ := rails C k
  let _ : PathConnectedSpace (C.Complement k) := complement_paths C k
  let q := PathConnectedSpace.somePath (show C.Complement k from T.start) x
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath q
  let m := fun i => e (T.gen i)
  refine ⟨T,q,m,?_,?_,?_⟩
  · intro i
    have hj := Nat.succ_le_of_lt (under_bound C k i)
    obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (C.projection.slot_nonempty _ hj)
    obtain ⟨a,sa⟩ := exists_safe C (C.projection.slot_solo _ hj ht)
    exact ⟨⟨(t,a),sa⟩,ht⟩
  · intro i p hp
    have u := T.geometric_circle r _ (Nat.succ_le_of_lt (under_bound C k i)) p hp
    rw [Wir.arc_after,T.geometric_gen] at u
    exact congrArg e u
  · have f : FreeGroup.lift m = e.toMonoidHom.comp (FreeGroup.lift T.gen) := by
      apply FreeGroup.ext_hom
      intro i
      rw [FreeGroup.lift_apply_of,MonoidHom.comp_apply,FreeGroup.lift_apply_of]
      rfl
    obtain ⟨s,g⟩ := T.exact_crossings r
    rw [f,← g]
    refine ⟨e.surjective.comp s,?_⟩
    ext a
    change e (FreeGroup.lift T.gen a) = 1 ↔ FreeGroup.lift T.gen a = 1
    rw [← map_one e,e.injective.eq_iff]
end Knot.Geometry.ClassicalProjection
