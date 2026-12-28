module
public import GenRelay
public import Construct
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section
noncomputable section
namespace Knot.Sheets.Relay
open Set Metric Filter Topology unitInterval Knot.Geometry Knot.Winding FundamentalGroup
variable (C : ClassicalProjection) (k : C.KnotLift)

def clear (x : C.Complement k) : Prop :=
  x.val.1 ∉ Prod.fst '' Set.range (C.projection.spaceCurve k)

theorem clear_dense (x : C.Complement k) (U : Set (C.Complement k)) (h : U ∈ 𝓝 x) :
    ∃ z ∈ U, clear C k z := by
  have op : IsOpenEmbedding (Subtype.val : C.Complement k → Pt × ℝ) :=
    (open_missing C k).isOpenEmbedding_subtypeVal
  have m := op.isOpenMap.image_mem_nhds h
  let R := fun y : Pt => (y,x.val.2)
  have u : R ⁻¹' (Subtype.val '' U) ∈ 𝓝 x.val.1 :=
    (show Continuous R by unfold R; fun_prop).continuousAt.preimage_mem_nhds m
  by_contra! d
  let B := Prod.fst '' Set.range (C.projection.spaceCurve k)
  have w : x.val.1 ∈ interior (closure B) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset u
    rintro y ⟨z,hz,e⟩
    have a : z.val.1 = y := congrArg Prod.fst e
    exact subset_closure (a ▸ (show z.val.1 ∈ B from not_not.mp (d z hz)))
  rw [show interior (closure B) = ∅ from projected_thin C k] at w
  exact w

def Chord (x y : C.Complement k) : Prop :=
  ∀ t, Path.segment x.val y.val t ∈ missing C k

def chord {x y : C.Complement k} (h : Chord C k x y) : Path x y where
  toFun t := ⟨Path.segment x.val y.val t,h t⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

variable {b : C.Complement k} (P : ∀ x, Q b x) (H : Subgroup (C.PiOne k b))

/-- To prove generation it suffices to check only local straight chords,
with both endpoints on vertical lines missing the knot. -/
theorem by_chords (h :
    ∀ z : C.Complement k, ∃ U ∈ 𝓝 z, ∀ x ∈ U, ∀ y ∈ U, clear C k x → clear C k y →
      ∀ a : Chord C k x y, closed P (.mk (chord C k a)) ∈ H) : H = ⊤ := by
  let _ : LocallyPathConnectedSpace (C.Complement k) := complement_lpc C k
  apply generate P (clear C k) H (clear_dense C k)
  intro z
  obtain ⟨U,u,t⟩ := h z
  have op : IsOpenEmbedding (Subtype.val : C.Complement k → Pt × ℝ) :=
    (open_missing C k).isOpenEmbedding_subtypeVal
  obtain ⟨ε,ho,w⟩ := Metric.mem_nhds_iff.mp (op.isOpenMap.image_mem_nhds u)
  have a : ball z.val ε ⊆ missing C k := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := w ht
    exact x.property
  let V := (Subtype.val : C.Complement k → Pt × ℝ) ⁻¹' ball z.val ε
  have vu (x : C.Complement k) (v : x ∈ V) : x ∈ U := by
    obtain ⟨y,g,e⟩ := w v
    exact Subtype.ext e ▸ g
  refine ⟨V,isOpen_ball.preimage continuous_subtype_val,mem_ball_self ho,?_⟩
  intro x y gx gy p hp
  have j : JoinedIn V x y := ⟨p,hp⟩
  have c : Inside (ball z.val ε) (Path.segment x.val y.val) := by
    rw [Inside,← range_subset_iff,Path.range_segment]
    exact (convex_ball _ _).segment_subset j.source_mem j.target_mem
  have m : Chord C k x y := fun r => a (c r)
  let q := chord C k m
  have hom : p.Homotopic q := by
    refine ⟨{
      toFun := fun r => ⟨(1-(r.1:ℝ)) • (p r.2).val + (r.1:ℝ) • (q r.2).val,
        a (convex_ball z.val ε (hp r.2) (c r.2) (sub_nonneg.mpr r.1.property.2)
          r.1.property.1 (sub_add_cancel _ _))⟩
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
  rw [Path.Homotopic.Quotient.eq.mpr hom]
  exact t x (vu _ j.source_mem) y (vu _ j.target_mem) gx gy m

end Knot.Sheets.Relay
