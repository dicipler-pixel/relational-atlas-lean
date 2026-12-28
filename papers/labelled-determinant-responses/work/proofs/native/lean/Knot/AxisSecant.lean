module

public import Knot.AxisStrict
public import Knot.ContinuousRay

@[expose] public section


/-! Strict differentiability gives a continuous-at-diagonal secant. -/
noncomputable section
namespace Knot.Geometry.Projection
open Set Filter Topology Winding

theorem secant_of_strict {f : ℝ → Pt} {d : Pt} {t : ℝ} (h : HasStrictDerivAt f d t) :
    Secant f t d := by
  let S := fun q : ℝ × ℝ => if q.1 = q.2 then d else slope f q.2 q.1
  have st : S (t,t) = d := by simp [S]
  refine ⟨S,?_,st,?_⟩
  · change Tendsto S _ (𝓝 (S (t,t)))
    rw [st,Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h.hasStrictFDerivAt.isLittleO.bound (half_pos hε)] with q hq
    by_cases e : q.1 = q.2
    · simpa [S,e] using hε
    change ‖f q.1 - f q.2 - (q.1-q.2) • d‖ ≤ ε/2 * ‖q.1-q.2‖ at hq
    apply lt_of_le_of_lt _ (half_lt_self hε)
    rw [dist_eq_norm_sub]
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (sub_ne_zero.mpr e))).mp
    have b : (q.1 - q.2) • S q = f q.1 - f q.2 := by
      rw [show S q = slope f q.2 q.1 from ite_eq_right e]
      exact sub_smul_slope f _ _
    rw [← norm_smul,smul_sub,b,mul_comm _ (ε/2)]
    exact hq
  · intro x y
    dsimp [S]
    split
    · next e => simp [e]
    · rw [← neg_sub x y, neg_smul]
      have b : (x-y) • slope f y x = f x - f y := sub_smul_slope f _ _
      rw [b,neg_sub]

end Knot.Geometry.Projection
