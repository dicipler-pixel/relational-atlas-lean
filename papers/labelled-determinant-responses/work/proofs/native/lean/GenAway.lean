module
public import GenAlong

@[expose] public section
noncomputable section
namespace Knot.Sheets.Relay
open Set Metric Filter Topology unitInterval Knot.Geometry Knot.Winding FundamentalGroup
variable (C : ClassicalProjection) (k : C.KnotLift)
variable {b : C.Complement k} (P : ∀ x, Q b x) (H : Subgroup (C.PiOne k b))

def Local (x : C.Complement k) : Prop :=
  ∃ U : Set (C.Complement k), IsOpen U ∧ x ∈ U ∧ Tested P (clear C k) H U

/-- Exceptional vertical lines do not need a local generation test. -/
theorem by_finite (B : Set Pt) (fin : B.Finite)
    (shadow : B ⊆ Prod.fst '' Set.range (C.projection.spaceCurve k))
    (test : ∀ z : C.Complement k, z.val.1 ∉ B → Local C k P H z) : H = ⊤ := by
  let _ : LocallyPathConnectedSpace (C.Complement k) := complement_lpc C k
  apply generate P (clear C k) H (clear_dense C k)
  intro z
  by_cases zz : z.val.1 ∈ B
  · let W := Prod.fst ⁻¹' (B \ {z.val.1})ᶜ ∩ missing C k
    have o : IsOpen W := ((fin.sdiff).isClosed.isOpen_compl.preimage continuous_fst).inter
      (open_missing C k)
    obtain ⟨ε,ho,w⟩ := Metric.isOpen_iff.mp o z.val
      ⟨fun e => e.2 (Set.mem_singleton _),z.property⟩
    let V := (Subtype.val : C.Complement k → Space) ⁻¹' ball z.val ε
    refine ⟨V,isOpen_ball.preimage continuous_subtype_val,mem_ball_self ho,?_⟩
    intro x y gx gy p hp
    have j : JoinedIn V x y := ⟨p,hp⟩
    have nx : x.val.1 ≠ z.val.1 := fun e => gx (e.symm ▸ shadow zz)
    have ny : y.val.1 ≠ z.val.1 := fun e => gy (e.symm ▸ shadow zz)
    obtain ⟨a,ha⟩ := detour z.val x.val y.val ho j.source_mem j.target_mem nx ny
    let q : Path x y := {
      toFun := fun t => ⟨a t,(w (ha t).1).2⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext a.source
      target' := Subtype.ext a.target }
    have m := good_along P (clear C k) H (clear_dense C k) q gx gy (by
      intro t
      exact test (q t) (fun r => (w (ha t).1).1 ⟨r,(ha t).2⟩))
    have hom : p.Homotopic q := by
      refine ⟨{
        toFun := fun r => ⟨(1-(r.1:ℝ)) • (p r.2).val + (r.1:ℝ) • (q r.2).val,
          (w (convex_ball z.val ε (hp r.2) (ha r.2).1 (sub_nonneg.mpr r.1.property.2)
            r.1.property.1 (sub_add_cancel _ _))).2⟩
        continuous_toFun := by fun_prop
        map_zero_left := ?_
        map_one_left := ?_
        prop' := ?_ }⟩
      · intro r
        apply Subtype.ext
        simp
      · intro r
        apply Subtype.ext
        simp
      · intro r s k'
        apply Subtype.ext
        rcases k' with k'|k'
        · subst s
          simp [← add_smul]
        · rw [Set.mem_singleton_iff] at k'
          subst s
          simp [← add_smul]
    rwa [Path.Homotopic.Quotient.eq.mpr hom]
  exact test z zz
end Knot.Sheets.Relay
