module
public import GenSolo
public import AttackSlot
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section
namespace Knot.Sheets.Relay
open Set Metric Filter Topology unitInterval Knot.Geometry Knot.Winding Knot.Stem.Trace

variable (C : ClassicalProjection)

def param (t : ℝ) (p : Space) : Space :=
  (C.f p.1.1 + p.1.2 • normal C t,p.2)

theorem param_cont (t : ℝ) : Continuous (param C t) := by
  have hf := C.smooth.continuous
  unfold param
  fun_prop

theorem vectors (a b : Pt) (h : 0 < cross a b) (y : Pt) :
    ∃ u v : ℝ, u • a + v • b = y := by
  have n : a.1 * b.2 - a.2 * b.1 ≠ 0 := h.ne'
  refine ⟨cross y b / cross a b, cross a y / cross a b,?_⟩
  ext <;> simp only [cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff n] <;> ring

theorem chart (t z : ℝ) :
    map (param C t) (𝓝 ((t,0),z)) = 𝓝 (C.f t,z) := by
  let U : Pt →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let V : Pt →L[ℝ] Pt := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (normal C t)
  let j := fun p : Pt => C.f p.1 + p.2 • normal C t
  have hf := (C.smooth.hasStrictDerivAt (x:=U (t,0)) one_ne_zero).hasStrictFDerivAt
  have df := (hf.comp (t,0) U.hasStrictFDerivAt).add V.hasStrictFDerivAt
  have ij : map j (𝓝 (t,0)) = 𝓝 (j (t,0)) := by
    apply df.map_nhds_eq_of_surj
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨u,v,e⟩ := vectors _ _ (oriented C t) y
    exact ⟨(u,v),e⟩
  have e : j (t,0) = C.f t := by simp only [j,zero_smul,add_zero]
  rw [e] at ij
  rw [nhds_prod_eq (x:=(t, (0:ℝ))) (y:=z),nhds_prod_eq (x:=C.f t) (y:=z),← ij]
  exact (prod_map_map_eq (m₁:=j) (m₂:=id) (f₁:=𝓝 (t,0)) (f₂:=𝓝 z) |>.symm).trans
    (by rw [map_id])

theorem strip {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (solo : Solo C.f t) (z : ℝ) :
    ∀ᶠ p : Space in 𝓝 ((t,0),z), p.1.1 ∈ Ioo (0:ℝ) 1 ∧
      (p.1.2 ≠ 0 → Clear C.f (param C t p).1 0 1) := by
  have sec := Projection.secant_of_strict (C.smooth.hasStrictDerivAt (x:=t) one_ne_zero)
  have plus : positive true (deriv C.f t) (normal C t) := oriented C t
  have minus : positive false (deriv C.f t) (-normal C t) := by
    change 0 < -cross _ _
    simpa [cross] using oriented C t
  obtain ⟨U,hU,V,hV,δ,hδ,g⟩ := wedge C.smooth.continuous solo sec plus
  obtain ⟨P,hP,Q,hQ,ε,hε,f⟩ := wedge C.smooth.continuous solo sec minus
  have A : Continuous (fun p : Space => p.1.1) := continuous_fst.fst
  have B : Continuous (fun p : Space => p.1.2) := continuous_fst.snd
  filter_upwards [A.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht),
    A.continuousAt.preimage_mem_nhds hU,A.continuousAt.preimage_mem_nhds hP,
    B.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hδ)] with p hp a b r
  refine ⟨hp,?_⟩
  intro n
  rcases lt_or_gt_of_ne n with l|l
  · have w := f p.1.1 b _ (mem_of_mem_nhds hQ) (-p.1.2)
      ⟨neg_pos.mpr l,neg_lt.mp r.1⟩
    simpa [param] using w
  exact g p.1.1 a _ (mem_of_mem_nhds hV) _ ⟨l,r.2⟩
end Knot.Sheets.Relay
