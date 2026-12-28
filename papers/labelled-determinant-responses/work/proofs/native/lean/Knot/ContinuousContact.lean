module

public import Knot.ContinuousRay

@[expose] public section


/-! A short ray about any transverse direction stays clear, uniformly
in its nearby base points and directions. A common point therefore belongs
to all neighboring side slices. -/
noncomputable section
namespace Knot.Geometry
open Winding Set Filter Topology

variable {f D : ℝ → Pt} {t : ℝ} {v w : Pt} {b : Bool}

theorem cross_smul (v w : Pt) (r : ℝ) : cross v (r • w) = r * cross v w := by
  simp [cross]
  ring

theorem cross_add (v w u : Pt) : cross v (w+u) = cross v w + cross v u := by
  simp [cross]
  ring

theorem positive.scale (h : positive b v w) {r : ℝ} (hr : 0 < r) :
    positive b v (r • w) := by
  unfold positive at *
  rw [cross_smul]
  split at h <;> rename_i he <;> simp only [he,ite_true]
  · exact mul_pos hr h
  · rw [← mul_neg]; exact mul_pos hr h

theorem positive.ne (h : positive b v w) : cross v w ≠ 0 := by
  intro e
  simp [positive,e] at h

theorem cross_cont : Continuous (fun z : Pt × Pt => cross z.1 z.2) :=
  (continuous_fst.fst.mul continuous_snd.snd).sub (continuous_fst.snd.mul continuous_snd.fst)

theorem positive.eventually (h : positive b v w) :
    ∀ᶠ z in 𝓝 (v,w), positive b z.1 z.2 := by
  cases b
  · exact continuousAt_const.eventually_lt cross_cont.neg.continuousAt h
  · exact continuousAt_const.eventually_lt cross_cont.continuousAt h

theorem positive.normal (reg : v ≠ 0) (b : Bool) : ∃ w, positive b v w := by
  have u : 0 < v.1^2 + v.2^2 := by
    by_cases h : v.1 = 0
    · have q : v.2 ≠ 0 := fun e => reg (Prod.ext h e)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero q)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  cases b
  · refine ⟨(v.2,-v.1),?_⟩; simp [positive,cross]; nlinarith
  · refine ⟨(-v.2,v.1),?_⟩; simp [positive,cross]; nlinarith

theorem wedge (hf : Continuous f) (solo : Solo f t) (sec : Secant f t v)
    (h : positive b v w) :
    ∃ U ∈ 𝓝 t, ∃ V ∈ 𝓝 w, ∃ δ > (0:ℝ), ∀ x ∈ U, ∀ z ∈ V, ∀ r ∈ Ioo 0 δ,
      Clear f (f x + r • z) 0 1 := by
  obtain ⟨S,hs,rfl,e⟩ := sec
  obtain ⟨A,hA,B,hB,ab⟩ := mem_nhds_prod_iff.mp h.eventually
  obtain ⟨L,hL,M,hM,lm⟩ := mem_nhds_prod_iff.mp (hs.preimage_mem_nhds hA)
  let K := Icc (0:ℝ) 1 ∩ (interior M)ᶜ
  have compactK : IsCompact K := isCompact_Icc.inter_right isOpen_interior.isClosed_compl
  have away : f t ∉ f '' K := by
    rintro ⟨u,⟨hu,he⟩,hu'⟩
    exact he ((solo u hu hu').symm ▸ mem_interior_iff_mem_nhds.mpr hM)
  have cont : Continuous (fun z : ℝ × Pt × ℝ => f z.1 + z.2.2 • z.2.1) :=
    (hf.comp continuous_fst).add (continuous_snd.snd.smul continuous_snd.fst)
  have start : f t + (0:ℝ) • w ∈ (f '' K)ᶜ := by simpa using away
  have ok := cont.continuousAt (x := (t,w,0))
    ((compactK.image hf).isClosed.isOpen_compl.mem_nhds start)
  obtain ⟨J,hJ,W,hW,jw⟩ := mem_nhds_prod_iff.mp ok
  obtain ⟨V,hV,R,hR,vr⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨l,u,hl,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hR
  refine ⟨L ∩ J,inter_mem hL hJ,B ∩ V,inter_mem hB hV,u,hl.2,?_⟩
  intro x hx z hz r hr y hy eq
  by_cases yM : y ∈ M
  · have g : positive b (S (x,y)) z := ab (show (S (x,y),z) ∈ A ×ˢ B from
      ⟨lm (show (x,y) ∈ L ×ˢ M from ⟨hx.1,yM⟩),hz.1⟩)
    have ev := e x y
    rw [eq,add_sub_cancel_left] at ev
    have w₀ := congrArg (cross (S (x,y))) ev
    rw [cross_smul,cross_smul,show cross (S (x,y)) (S (x,y)) = 0 from by
      unfold cross; ring,mul_zero] at w₀
    exact mul_ne_zero hr.1.ne' g.ne w₀
  · have yr : y ∈ K := ⟨hy,fun e => yM (interior_subset e)⟩
    have co : f x + r • z ∈ (f '' K)ᶜ := jw (show (x,z,r) ∈ J ×ˢ W from
      ⟨hx.2,vr (show (z,r) ∈ V ×ˢ R from ⟨hz.2,hu ⟨hl.1.trans hr.1,hr.2⟩⟩)⟩)
    exact co ⟨y,yr,eq⟩

theorem contact (hf : Continuous f) (hD : Continuous D) (solo : Solo f t)
    (reg : D t ≠ 0) (sec : Secant f t (D t)) (b : Bool) :
    ∃ z, ∀ᶠ x in 𝓝 t, z ∈ slice f D b x := by
  obtain ⟨w,h⟩ := positive.normal reg b
  obtain ⟨U,hU,V,hV,δ,hδ,clear⟩ := wedge hf solo sec h
  obtain ⟨r,hr,hr'⟩ := exists_between hδ
  let z := f t + r • w
  have e : z - f t = r • w := add_sub_cancel_left _ _
  have d : Continuous (fun x => z - f x) := continuous_const.sub hf
  have near : ∀ᶠ x in 𝓝 t, positive b (D x) (z - f x) := by
    have h' : positive b (D t) (z - f t) := e.symm ▸ h.scale hr
    exact (hD.prodMk d).continuousAt.eventually h'.eventually
  have near' : ∀ᶠ x in 𝓝 t, r⁻¹ • (z - f x) ∈ V := by
    have e' : r⁻¹ • (z - f t) = w := by rw [e,inv_smul_smul₀ hr.ne']
    have hc : Continuous (fun x => r⁻¹ • (z - f x)) := (continuous_const (y := r⁻¹)).smul d
    exact hc.continuousAt (x := t) (U := V) (e'.symm ▸ hV)
  refine ⟨z,?_⟩
  filter_upwards [near,near',hU] with x hx hx' xu
  refine ⟨hx,?_⟩
  intro s hs
  have q := clear x xu _ hx' (s*r) ⟨mul_pos hs.1 hr,
    lt_of_le_of_lt (mul_le_of_le_one_left hr.le hs.2) hr'⟩
  rwa [mul_smul,smul_inv_smul₀ hr.ne'] at q
end Knot.Geometry
