module

public import Knot.Cut
public import Knot.Pairs

@[expose] public section


/-!
Pass from quaternary readings with the mirror and mixed-difference hypotheses
to a characterization of low-bit periods. This module uses no quadratic-form
or slope assumption on the readings.
-/

namespace Knot.Readings

open Knot.Cut Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mask (s : Finset ι) (i : ι) : Bit := if i ∈ s then 1 else 0

omit [Fintype ι] in
@[simp] theorem mask_empty : mask (∅ : Finset ι) = 0 := by
  funext i
  simp [mask]

omit [Fintype ι] in
@[simp] theorem mask_singleton (i : ι) : mask {i} = Pi.single i 1 := by
  funext j
  simp [mask, Pi.single_apply]

theorem coeff_lift : ∀ a x y : Bit,
    Pairs.weight (decide (a = 1)) (decide (x = 1)) (decide (y = 1)) =
      lift a + twice (a * x) + twice (a * y) := by decide

theorem double_red : ∀ t : Four, twice (red t) = t + t := by decide

/-- Every signed starting context has the quaternary mixed-difference and mirror laws. -/
def Valid (A : ι → ι → Bit) (H : (ι → Bit) → Four) : Prop :=
  ∀ x, Pairs.Valid (fun i j => decide (A i j = 1)) (fun i => decide (x i = 1))
    (fun T => H (x + mask T))

/-- The row identity for the quaternary reading gives the binary derivative
without a choice of division by two modulo four. -/
theorem realize_slope (A : ι → ι → Bit) (p : ι → Bit) (H : (ι → Bit) → Four)
    (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (hp : Completion A p)
    (valid : Valid A H) : Slope A (fun x => red (H x)) := by
  intro x i
  have hr := Pairs.row (valid x) i
  simp only [Pairs.coeff, coeff_lift, mask_empty, add_zero, mask_singleton,
    sum_add_distrib] at hr
  have h : (∑ j, twice (A i j * x i)) = 0 := by
    rw [← map_sum, ← sum_mul, even_rows A p hs hz hp i, zero_mul, map_zero]
  rw [← map_sub, double_red, ← hr, h, add_zero, map_sum]

theorem readings_iff (A : ι → ι → Bit) (p : ι → Bit) (H : (ι → Bit) → Four)
    (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (hp : Completion A p)
    (valid : Valid A H) (x y : ι → Bit) :
    (∀ t, red (H (x + t)) = red (H (y + t))) ↔ Kernel A (x + y) :=
  record_iff A p _ hs hz hp (realize_slope A p H hs hz hp valid) x y

end Knot.Readings
