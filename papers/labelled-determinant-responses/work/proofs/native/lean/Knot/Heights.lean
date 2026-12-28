module

public import Knot.ContinuousIndex

@[expose] public section


/-! A polynomial height function with prescribed values at each visit.
Both endpoints are zero. The factor x(1-x) can be raised to any chosen
positive power, so the height can vanish to arbitrarily high order at
the seam. This construction also allows the visit set to be empty. -/
noncomputable section
namespace Knot.Heights
open Finset

variable {ι : Type} [Fintype ι] (t : ι → ℝ)
  (inj : Function.Injective t) (lo : ∀ i, 0 < t i) (hi : ∀ i, t i < 1) (v : ι → ℝ)

include inj lo hi in
theorem prescribed (n : ℕ) :
    ∃ f : ℝ → ℝ, Continuous f ∧
      ∀ i, (t i * (1 - t i)) ^ (n+1) * f (t i) = v i := by
  classical
  let basis (i : ι) (x : ℝ) := ∏ j ∈ univ.erase i, (x - t j) / (t i - t j)
  have cont (i : ι) : Continuous (basis i) :=
    continuous_finsetProd (f := fun j x => (x - t j) / (t i - t j)) _
      (fun _ _ => (continuous_id.sub continuous_const).div_const _)
  have self (i : ι) : basis i (t i) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    exact div_self (sub_ne_zero.mpr (fun e => (mem_erase.mp hj).1 (inj e.symm)))
  have other (i j : ι) (h : j ≠ i) : basis j (t i) = 0 := by
    apply Finset.prod_eq_zero (mem_erase.mpr ⟨h.symm,mem_univ _⟩)
    simp
  let a (i : ι) := v i / (t i * (1 - t i)) ^ (n+1)
  refine ⟨fun x => ∑ i, a i * basis i x,
    continuous_finsetSum (f := fun i x => a i * basis i x) _ (fun i _ =>
      continuous_const.mul (cont i)), ?_⟩
  intro i
  have nz : (t i * (1 - t i)) ^ (n+1) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (lo i).ne' (sub_ne_zero.mpr (hi i).ne'))
  dsimp only
  rw [Fintype.sum_eq_single (f := fun j => a j * basis j (t i)) i (fun j hj => by rw [other i j hj,mul_zero]),self,mul_one]
  exact mul_div_cancel₀ _ nz

include inj lo hi in
theorem interpolate :
    ∃ h : ℝ → ℝ, Continuous h ∧ h 0 = h 1 ∧ ∀ i, h (t i) = v i := by
  obtain ⟨f,hf,e⟩ := prescribed t inj lo hi v 1
  exact ⟨fun x => (x * (1 - x)) ^ (1+1) * f x,
    ((continuous_id.mul (continuous_const.sub continuous_id)).pow _).mul hf,by simp,e⟩

end Knot.Heights
