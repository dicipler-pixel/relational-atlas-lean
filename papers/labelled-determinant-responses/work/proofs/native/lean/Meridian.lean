module
public import Exterior
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
namespace Knot.Sheets
open Knot.Geometry Knot.Winding Set Metric Topology Filter Real unitInterval
variable (C : ClassicalProjection) (k : C.KnotLift)
def point (t : ℝ) : Pt × ℝ := (C.f t,k.height t)

/-- An upright transverse plane isolates a single spatial point even at a
double projection. The two preimages have distinct heights. -/
theorem isolate (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (L : Pt →L[ℝ] ℝ)
    (good : L (deriv C.f t) ≠ 0) :
    ∃ U ∈ 𝓝 (point C k t), ∀ p ∈ U, L p.1 = L (C.f t) →
      p ∈ Set.range (C.projection.spaceCurve k) → p = point C k t := by
  obtain ⟨S,cS,eS,kS⟩ := Projection.secant_of_strict
    (C.smooth.hasStrictDerivAt (x:=t) one_ne_zero)
  let A := {s | L (S (s,t)) ≠ 0}
  have a : A ∈ 𝓝 t := by
    have n : L (S (t,t)) ≠ 0 := by rwa [eS]
    exact ((L.continuous.continuousAt.comp cS).tendsto.eventually_ne n).filter_mono
      (show Filter.map (fun s => (s,t)) (𝓝 t) ≤ 𝓝 (t,t) from
        (continuous_id.prodMk continuous_const).tendsto t)
  let B := Icc (0:ℝ) 1 \ interior A
  have b : IsCompact B := isCompact_Icc.diff isOpen_interior
  have c : Continuous (point C k) := C.smooth.continuous.prodMk k.continuous
  have ne : point C k t ∉ point C k '' B := by
    rintro ⟨s,⟨h,u⟩,e⟩
    have v : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    rcases h.2.eq_or_lt with f|f
    · subst s
      have w : point C k 0 = point C k 1 := Prod.ext C.projection.closed k.closed
      exact ht.1.ne (k.simple (left_mem_Ico.mpr zero_lt_one) v (w.trans e))
    · have eq : s = t := k.simple ⟨h.1,f⟩ v e
      exact u (eq.symm ▸ mem_interior_iff_mem_nhds.mpr a)
  refine ⟨_,(b.image c).isClosed.isOpen_compl.mem_nhds ne,?_⟩
  rintro _ u e ⟨r,rfl⟩
  obtain ⟨s,h,rfl⟩ := AddCircle.eq_coe_Ico r
  have q : C.projection.spaceCurve k (s : AddCircle (1:ℝ)) = point C k s :=
    C.projection.spaceCurve_apply k (Ico_subset_Icc_self h)
  rw [q] at u e ⊢
  have hs : s ∈ interior A := by
    by_contra bad
    exact u ⟨s,⟨Ico_subset_Icc_self h,bad⟩,rfl⟩
  have hn : L (S (s,t)) ≠ 0 := interior_subset hs
  have w := congrArg L (kS s t)
  change L (C.f s) = L (C.f t) at e
  rw [map_sub,e,sub_self,map_smul,smul_eq_mul] at w
  exact congrArg (point C k) (sub_eq_zero.mp ((mul_eq_zero.mp w.symm).resolve_right hn)).symm

def plane (t : ℝ) (n z : Pt) : Pt × ℝ :=
  (C.f t + z.1 • n,k.height t + z.2)

/-- Every noncentral point of this small transverse disk is in the exterior. -/
theorem disk (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ (n : Pt) (ε : ℝ), 0 < cross (deriv C.f t) n ∧ 0 < ε ∧
      ∀ z : Pt, ‖z‖ < ε → z ≠ 0 → plane C k t n z ∈ missing C k := by
  obtain ⟨L,n,g,orient,e⟩ : ∃ (L : Pt →L[ℝ] ℝ) (n : Pt),
      L (deriv C.f t) ≠ 0 ∧ 0 < cross (deriv C.f t) n ∧ L n = 0 := by
    by_cases u : (deriv C.f t).1 = 0
    · have v : (deriv C.f t).2 ≠ 0 := fun h => C.regular t (Prod.ext u h)
      exact ⟨ContinuousLinearMap.snd ℝ ℝ ℝ,(-(deriv C.f t).2,0),v,
        by simpa [cross,sq] using sq_pos_of_ne_zero v,rfl⟩
    · exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,(0,(deriv C.f t).1),u,
        by simpa [cross,sq] using sq_pos_of_ne_zero u,rfl⟩
  have nn : n ≠ 0 := by
    intro q
    simp [q,cross] at orient
  obtain ⟨U,hU,a⟩ := isolate C k t ht L g
  have c : Continuous (plane C k t n) := by unfold plane; fun_prop
  have b : plane C k t n 0 = point C k t := by simp [plane,point]
  have v : plane C k t n ⁻¹' U ∈ 𝓝 (0:Pt) :=
    c.continuousAt.preimage_mem_nhds (by rwa [b])
  obtain ⟨ε,hε,w⟩ := Metric.mem_nhds_iff.mp v
  refine ⟨n,ε,orient,hε,?_⟩
  intro z hz nz p
  have eq := a (plane C k t n z) (w (by rwa [mem_ball,dist_zero_right])) (by simp [plane,e]) p
  obtain ⟨f,h⟩ := Prod.mk.inj eq
  have e1 : z.1 • n = 0 := add_left_cancel (f.trans (add_zero _).symm)
  have e2 : z.2 = 0 := add_left_cancel (h.trans (add_zero _).symm)
  exact nz (Prod.ext ((smul_eq_zero.mp e1).resolve_right nn) e2)

def circlePoint (r s : ℝ) : Pt := (r*cos (2*π*s),r*sin (2*π*s))

theorem circle_small {r ε : ℝ} (h : r ∈ Ioo 0 ε) (s : ℝ) :
    ‖circlePoint r s‖ < ε ∧ circlePoint r s ≠ 0 := by
  let a := 2*π*s
  constructor
  · rw [circlePoint,Prod.norm_def,max_lt_iff]
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos h.1]
    exact ⟨lt_of_le_of_lt (mul_le_of_le_one_right h.1.le (abs_cos_le_one _)) h.2,
      lt_of_le_of_lt (mul_le_of_le_one_right h.1.le (abs_sin_le_one _)) h.2⟩
  · intro e
    have x : r*cos a = 0 := congrArg Prod.fst e
    have y : r*sin a = 0 := congrArg Prod.snd e
    have b := sin_sq_add_cos_sq a
    rw [(mul_eq_zero.mp x).resolve_left h.1.ne',(mul_eq_zero.mp y).resolve_left h.1.ne'] at b
    norm_num at b

/-- An entire continuous family. The basepoint moves with the radius.
The statement deliberately makes no group-generation assertion. -/
theorem annulus (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ (n : Pt) (ε : ℝ), 0 < cross (deriv C.f t) n ∧ 0 < ε ∧
      ∃ F : C((Ioo (0:ℝ) ε) × I,missing C k),
        (∀ r, F (r,0) = F (r,1)) ∧
        ∀ r s, (F (r,s)).val = plane C k t n (circlePoint r.val s.val) := by
  obtain ⟨n,ε,nn,hε,H⟩ := disk C k t ht
  let F : C((Ioo (0:ℝ) ε) × I,missing C k) := {
    toFun := fun z => ⟨plane C k t n (circlePoint z.1.val z.2.val),
      H _ (circle_small z.1.property z.2.val).1 (circle_small z.1.property z.2.val).2⟩
    continuous_toFun := by unfold plane circlePoint; fun_prop }
  refine ⟨n,ε,nn,hε,F,?_,fun _ _ => rfl⟩
  intro r
  apply Subtype.ext
  change plane C k t n (circlePoint r.val 0) = plane C k t n (circlePoint r.val 1)
  simp [circlePoint]

theorem both_visits (i : C.Site × Bool) :
    ∃ (n : Pt) (ε : ℝ), 0 < cross (deriv C.f (C.projection.atTime i)) n ∧ 0 < ε ∧
      ∃ F : C((Ioo (0:ℝ) ε) × I,missing C k),
        (∀ r, F (r,0) = F (r,1)) ∧
        ∀ r s, (F (r,s)).val = plane C k (C.projection.atTime i) n (circlePoint r.val s.val) :=
  annulus C k _ (C.projection.ends i)
end Knot.Sheets
