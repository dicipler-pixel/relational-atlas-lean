module

public import Knot.AxisRegular
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section


/-! Package the common shear for vector-valued strict derivatives.
The linear shear preserves all signed tangent determinants. -/
noncomputable section
namespace Knot.Geometry.Projection
open Set Winding

def shearLinear (w : ℝ) : Pt →L[ℝ] Pt :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ) + w • (ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem shear_continuous (w : ℝ) : Continuous (shear w) := (shearLinear w).continuous

theorem shear_strict (w : ℝ) {f : ℝ → Pt} {d : Pt} {t : ℝ}
    (h : HasStrictDerivAt f d t) :
    HasStrictDerivAt (shear w ∘ f) (shear w d) t :=
  (shearLinear w).hasStrictFDerivAt.comp_hasStrictDerivAt t h

theorem shear_ne_zero (w : ℝ) {a : Pt} (h : a ≠ 0) : shear w a ≠ 0 := by
  intro e
  exact h (shear_injective w (e.trans (show (0 : Pt) = shear w 0 by simp [shear]; rfl)))

theorem shear_det (w : ℝ) (u v : Pt) :
    (shear w u).1 * (shear w v).2 - (shear w u).2 * (shear w v).1 =
      u.1 * v.2 - u.2 * v.1 := by
  simp only [shear]
  ring

variable (p : Projection)

theorem samples_strict (D : ℝ → Pt)
    (reg : ∀ t ∈ Ioo (0:ℝ) 1, D t ≠ 0)
    (deriv : ∀ t ∈ Ioo (0:ℝ) 1, HasStrictDerivAt p.f (D t) t) :
    ∃ (w : ℝ) (s : Samples (p.sheared w)), ∀ k, k ≤ Fintype.card p.Site * 2 →
      (shear w (D (s.time k))).2 ≠ 0 ∧
      (s.flip k = true ↔ (shear w (D (s.time k))).2 < 0) := by
  let A : p.Regular := {
    dx := fun t => (D t).1
    dy := fun t => (D t).2
    fst := fun t ht => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (deriv t ht).hasDerivAt
    snd := fun t ht => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (deriv t ht).hasDerivAt
    regular := fun t ht => or_iff_not_imp_left.mpr (fun h₁ h₂ =>
      reg t ht (Prod.ext (not_not.mp h₁) h₂)) }
  exact p.samples_of_regular A

end Knot.Geometry.Projection
