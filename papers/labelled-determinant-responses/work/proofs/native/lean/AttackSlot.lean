module
public import AttackTrace

@[expose] public section
noncomputable section
namespace Knot.Stem.Trace
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Relay Set unitInterval Real

variable (C : ClassicalProjection) (k : C.KnotLift)

theorem disk_off {t r : ℝ} (w : Safe C t r) (z : Pt) (hz : |z.1| ≤ r) (ne : z ≠ 0) :
    plane C k t (normal C t) z ∈ missing C k := by
  rintro ⟨a,h⟩
  obtain ⟨u,hu,rfl⟩ := AddCircle.eq_coe_Ico a
  rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self hu)] at h
  obtain ⟨p,q⟩ := Prod.mk.inj h
  by_cases x : z.1 = 0
  · rw [x,zero_smul,add_zero] at p
    have e := w.1 u (Ico_subset_Icc_self hu) p
    subst u
    exact ne (Prod.ext x (add_left_cancel (q.symm.trans (add_zero _).symm)))
  exact w.2.2 _ hz x u (Ico_subset_Icc_self hu) p

theorem safe_circle (p : Domain C) (s : I) :
    plane C k p.val.1 (normal C p.val.1) (circlePoint p.val.2 s) ∈ missing C k := by
  apply disk_off C k p.property
  · simp only [circlePoint,abs_mul,abs_of_pos p.property.2.1]
    exact mul_le_of_le_one_right p.property.2.1.le (abs_cos_le_one _)
  exact (circle_small (ε:=p.val.2 + 1) ⟨p.property.2.1,lt_add_one _⟩ s).2

def tube : C(Domain C × I, C.Complement k) where
  toFun z := ⟨_,safe_circle C k z.1 z.2⟩
  continuous_toFun := by
    have hf := C.smooth.continuous
    have hn := normal_cont C
    have hk := k.continuous
    unfold plane circlePoint
    fun_prop

theorem tube_loop (p : Domain C) : tube C k (p,0) = tube C k (p,1) := by
  apply Subtype.ext
  simp [tube,circlePoint]

def loop (p : Domain C) := circle (tube C k) (tube_loop C k) p

theorem loop_val (p : Domain C) (s : I) : (loop C k p s).val =
    plane C k p.val.1 (normal C p.val.1) (circlePoint p.val.2 s) := rfl

theorem free_start (p : Domain C) : clear C k (start (tube C k) p) := by
  rintro ⟨_,⟨a,rfl⟩,e⟩
  obtain ⟨u,hu,rfl⟩ := AddCircle.eq_coe_Ico a
  rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self hu)] at e
  have z := p.property.2.1
  apply p.property.2.2 p.val.2 (abs_of_pos z).le z.ne' u (Ico_subset_Icc_self hu)
  change C.f u = C.f p.val.1 + (circlePoint p.val.2 0).1 • normal C p.val.1 at e
  simpa [circlePoint] using e

variable {C k} {h : ℝ} (w : High C k h)

/-- The positive normal points into the clear sky. With a roof stem we obtain
a canonical based element at each valid radius. -/
def element (p : Domain C) : C.PiOne k (roof w 0) :=
  closed (stems w) (.mk (loop C k p))

theorem element_based (p : Domain C) :
    element w p = based (stem w (free_start C k p)) (loop C k p) := by
  unfold element closed based
  rw [stems_eq w (free_start C k p)]
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm]

theorem eq_of_joined {p q : Domain C} (j : Joined p q) : element w p = element w q := by
  obtain ⟨v⟩ := j
  have b : Path.Homotopic.Quotient.mk ((follow (tube C k) v).trans (loop C k q)) =
      .mk ((loop C k p).trans (follow (tube C k) v)) :=
    Path.Homotopic.Quotient.eq.mpr
      (Path.Homotopic.map_trans_evalAt (family (tube C k) (tube_loop C k)) v)
  have e := congrArg (closed (stems w)) b
  have f : ∀ u, OpenSky (follow (tube C k) v u) :=
    fun u x hx eq => (free_start C k (v u) ⟨x,hx,eq⟩).elim
  have clear_path := clear_wall w (free_start C k p) (free_start C k q) _ f
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    compose,compose,clear_path,mul_one,one_mul] at e
  exact e.symm

/-- In each open slot between visits, any two valid radii and any two
locations yield exactly the same based meridian, with the standard roof. -/
theorem slot_eq (j : ℕ) (hj : j ≤ Fintype.card C.Site * 2) {t u : ℝ}
    (ht : t ∈ C.projection.slot j) (hu : u ∈ C.projection.slot j)
    {r s : ℝ} (a : Safe C t r) (b : Safe C u s) :
    element w ⟨(t,r),a⟩ = element w ⟨(u,s),b⟩ :=
  eq_of_joined w (trace C isPreconnected_Ioo (fun _ ht' => C.projection.slot_solo j hj ht')
    ht hu a b)

theorem slot_exists (j : ℕ) (hj : j ≤ Fintype.card C.Site * 2) :
    ∃ g : C.PiOne k (roof w 0), (∃ t ∈ C.projection.slot j, ∃ r, Safe C t r) ∧
      ∀ t ∈ C.projection.slot j, ∀ r, ∀ a : Safe C t r, element w ⟨(t,r),a⟩ = g := by
  obtain ⟨u,b⟩ := nonempty_Ioo.mpr (C.projection.slot_nonempty j hj)
  obtain ⟨s,d⟩ := exists_safe C (C.projection.slot_solo j hj b)
  exact ⟨element w ⟨(u,s),d⟩,⟨u,b,s,d⟩,fun t a _ h' => slot_eq w j hj a b h' d⟩

end Knot.Stem.Trace
