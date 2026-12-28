module

public import Knot.Heights
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section


/-! Smooth one-periodic height interpolation on the parameter circle.
Each cardinal basis function is a normalized product of translated
one-minus-cosine factors. No derivative matching assumptions at the seam. -/
noncomputable section
namespace Knot.Heights
open Finset Real

def wave (a x : ℝ) : ℝ := 1 - Real.cos ((x - a) * (2 * π))

theorem wave_at (a : ℝ) : wave a a = 0 := by simp [wave]

theorem wave_period (a x : ℝ) : wave a (x+1) = wave a x := by
  have e : (x + 1 - a) * (2 * π) = (x - a) * (2 * π) + 2 * π := by ring
  rw [wave,wave,e,Real.cos_add_two_pi]

theorem wave_ne {a x : ℝ} (ha : 0 < a) (hb : a < 1) (hx : 0 < x) (hy : x < 1)
    (h : x ≠ a) : wave a x ≠ 0 := by
  have l : -(2 * π) < (x-a) * (2 * π) := by
    simpa using mul_lt_mul_of_pos_right (show -1 < x-a by linarith) Real.two_pi_pos
  have u : (x-a) * (2 * π) < 2 * π := by
    simpa using mul_lt_mul_of_pos_right (show x-a < 1 by linarith) Real.two_pi_pos
  intro e
  have c := (Real.cos_eq_one_iff_of_lt_of_lt l u).mp (sub_eq_zero.mp e).symm
  exact mul_ne_zero (sub_ne_zero.mpr h) Real.two_pi_pos.ne' c

theorem wave_smooth (a : ℝ) (n) : ContDiff ℝ n (wave a) :=
  contDiff_const.sub (Real.contDiff_cos.comp
    ((contDiff_id.sub contDiff_const).mul contDiff_const))

theorem periodic {ι : Type} [Fintype ι] (t : ι → ℝ)
    (inj : Function.Injective t) (lo : ∀ i, 0 < t i) (hi : ∀ i, t i < 1) (v : ι → ℝ) :
    ∃ h : ℝ → ℝ, (∀ n, ContDiff ℝ n h) ∧ Function.Periodic h 1 ∧ ∀ i, h (t i) = v i := by
  classical
  let B (i : ι) (x : ℝ) := ∏ j ∈ univ.erase i, wave (t j) x / wave (t j) (t i)
  have wt (i : ι) : B i (t i) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    exact div_self (wave_ne (lo j) (hi j) (lo i) (hi i)
      (fun e => (mem_erase.mp hj).1 (inj e.symm)))
  have zero (i j : ι) (h : j ≠ i) : B j (t i) = 0 := by
    apply Finset.prod_eq_zero (mem_erase.mpr ⟨h.symm,mem_univ _⟩)
    simp [wave_at]
  refine ⟨fun x => ∑ i, v i * B i x, ?_, ?_, ?_⟩
  · intro n
    apply ContDiff.sum (f := fun i x => v i * B i x)
    intro i _
    apply contDiff_const.mul
    exact contDiff_prod (f := fun j x => wave (t j) x / wave (t j) (t i))
      (fun j _ => (wave_smooth (t j) n).div_const _)
  · intro x
    simp only [B,wave_period]
  · intro i
    dsimp only
    rw [Fintype.sum_eq_single (f := fun j => v j * B j (t i)) i
      (fun j hj => by rw [zero i j hj,mul_zero]),wt,mul_one]

end Knot.Heights
