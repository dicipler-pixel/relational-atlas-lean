module
public import Mathlib.Algebra.Field.ZMod

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
A binary projection and low-bit periods on a finite labelled set.
The only topological input to the cut theorem is the existence of a
diagonal completion, given here as its expanded binary matrix equation.
-/

namespace Knot.Cut

open Finset

abbrev Bit := ZMod 2
abbrev Four := ZMod 4

/-- The representative 0 or 1 in the ring of integers modulo four. -/
def lift (x : Bit) : Four := (x.val : Four)
def red : Four →+* Bit := ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)

@[simp] theorem red_lift : ∀ x : Bit, red (lift x) = x := by decide
@[simp] theorem lift_zero : lift 0 = 0 := by decide
@[simp] theorem lift_one : lift 1 = 1 := by decide
@[simp] theorem lift_square : ∀ x : Bit, lift x * lift x = lift x := by decide
theorem evenSquare : ∀ x : Four, red x = 0 → x*x = 0 := by decide
theorem evenDouble : ∀ x : Four, red x = 0 → x+x = 0 := by decide
theorem bit_add : ∀ x : Bit, x+x = 0 := by decide

variable {ι : Type*}

/-- Even symmetric off-diagonal entries contribute zero modulo four. -/
theorem evenSymm (M : ι → ι → Four) (symm : ∀ i j, M i j = M j i)
    (even : ∀ i j, red (M i j) = 0) (s : Finset ι) :
    (∑ i ∈ s, ∑ j ∈ s, M i j) = ∑ i ∈ s, M i i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h : (∑ i ∈ s, M i a) + (∑ i ∈ s, M a i) = 0 := by
      rw [← sum_add_distrib]
      exact sum_eq_zero fun i _ => by rw [symm i a, evenDouble _ (even a i)]
    simp only [sum_insert ha, sum_add_distrib, ih]
    rw [add_assoc, ← add_assoc (∑ i ∈ s, M a i), add_comm (∑ i ∈ s, M a i), h,
      zero_add]

variable [Fintype ι]

/-- Expanded equation for the idempotence of A + diag(p) over the binary field. -/
def Completion (A : ι → ι → Bit) (p : ι → Bit) : Prop :=
  ∀ i j, (∑ k, A i k * A k j) = A i j + A i j * p j + p i * A i j

def Kernel (A : ι → ι → Bit) (v : ι → Bit) : Prop :=
  ∀ i, (∑ j, A i j * v j) = 0

/-- Each edge from the support of v to its complement is counted once. -/
def cut (A : ι → ι → Bit) (v : ι → Bit) : Four :=
  ∑ i, ∑ j, lift (A i j) * lift (v i) * (1 - lift (v j))

private def gram (A : ι → ι → Bit) (v : ι → Bit) (i j : ι) : Four :=
  ∑ k, (lift (A k i) * lift (v i)) * (lift (A k j) * lift (v j))

private def corr (A : ι → ι → Bit) (p v : ι → Bit) (i j : ι) : Four :=
  lift (p i) * lift (v i) * (lift (A i j) * lift (v j))

private def residual (A : ι → ι → Bit) (p v : ι → Bit) (i j : ι) : Four :=
  gram A v i j - lift (A i j) * lift (v i) * lift (v j)
    - corr A p v i j - corr A p v j i

private theorem residual_even (A : ι → ι → Bit) (p v : ι → Bit)
    (hs : ∀ i j, A i j = A j i) (hp : Completion A p) (i j : ι) :
    red (residual A p v i j) = 0 := by
  have h : red (gram A v i j) = ((∑ k, A i k * A k j) * v i * v j) := by
    simp only [gram, map_sum, map_mul, red_lift, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [hs k i]
    ring
  unfold residual corr
  simp only [map_sub, map_mul, red_lift, h, hp i j, hs j i]
  ring

private theorem gram_sum (A : ι → ι → Bit) (v : ι → Bit) (hv : Kernel A v) :
    (∑ i, ∑ j, gram A v i j) = 0 := by
  unfold gram
  calc
    _ = ∑ i, ∑ k, ∑ j, (lift (A k i) * lift (v i)) * (lift (A k j) * lift (v j)) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_eq_zero fun k _ => ?_
      simp only [← mul_sum, ← sum_mul]
      apply evenSquare
      simp only [map_sum, map_mul, red_lift, hv k]

private theorem corr_sum (A : ι → ι → Bit) (p v : ι → Bit) (hv : Kernel A v) :
    (∑ i, ∑ j, corr A p v i j) + (∑ i, ∑ j, corr A p v j i) = 0 := by
  rw [sum_comm (f := fun i j => corr A p v j i)]
  apply evenDouble
  simp only [corr, ← mul_sum, map_sum, map_mul, red_lift, hv _, mul_zero, sum_const_zero]

private theorem residual_diag (A : ι → ι → Bit) (p v : ι → Bit)
    (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (i : ι) :
    residual A p v i i = ∑ j, lift (A i j) * lift (v i) := by
  simp only [residual, corr, gram, hz, lift_zero, zero_mul, mul_zero, sub_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [hs j i, mul_mul_mul_comm, lift_square, lift_square]

/-- Every binary kernel vector of a symmetric zero-diagonal graph admitting a
binary idempotent completion cuts a multiple of four edges. -/
theorem kernel_cut (A : ι → ι → Bit) (p v : ι → Bit)
    (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0)
    (hp : Completion A p) (hv : Kernel A v) : cut A v = 0 := by
  have hsym : ∀ i j, residual A p v i j = residual A p v j i := by
    intro i j
    have hg : gram A v i j = gram A v j i := sum_congr rfl fun _ _ => mul_comm _ _
    unfold residual
    rw [hg, hs j i]
    ring
  have h := evenSymm _ hsym (residual_even A p v hs hp) univ
  simp only [residual_diag A p v hs hz] at h
  unfold residual at h
  simp only [sum_sub_distrib, gram_sum A v hv] at h
  rw [sub_sub, corr_sum A p v hv, sub_zero, zero_sub] at h
  have hh : (∑ i, ∑ j, lift (A i j) * lift (v i) * lift (v j)) +
      (∑ i, ∑ j, lift (A i j) * lift (v i) * lift (v j)) = 0 := by
    apply evenDouble
    have hm : ∀ i, (∑ j, A i j * v i * v j) = 0 := by
      intro i
      simp_rw [mul_comm (A i _) (v i), mul_assoc, ← mul_sum, hv i, mul_zero]
    simp only [map_sum, map_mul, red_lift, hm, sum_const_zero]
  simp only [cut, mul_sub, mul_one, sum_sub_distrib]
  rw [← h, neg_sub_left, hh, neg_zero]

/-- The additive inclusion of the binary field in the even subgroup modulo four. -/
def twice : Bit →+ Four where
  toFun x := 2 * lift x
  map_zero' := by decide
  map_add' := by exact (show ∀ x y : Bit, 2 * lift (x + y) = 2 * lift x + 2 * lift y by decide)

theorem twice_inj : Function.Injective twice :=
  fun {x y} => (show ∀ x y : Bit, twice x = twice y → x = y by decide) x y

theorem even_rows (A : ι → ι → Bit) (p : ι → Bit)
    (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (hp : Completion A p)
    (i : ι) : (∑ j, A i j) = 0 := by
  calc
    _ = ∑ j, A i j * A j i := by
      refine sum_congr rfl fun j _ => ?_
      rw [hs j i]
      exact (show ∀ x : Bit, x = x * x by decide) _
    _ = 0 := by rw [hp i i, hz i]; simp

omit [Fintype ι] in
private theorem skewSum (M : ι → ι → Four) (skew : ∀ i j, M i j + M j i = 0)
    (diag : ∀ i, M i i = 0) (s : Finset ι) : (∑ i ∈ s, ∑ j ∈ s, M i j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha, sum_add_distrib, ih, diag, zero_add, add_zero]
    rw [← sum_add_distrib]
    exact sum_eq_zero fun i _ => skew a i

private def diff (a x y u v : Bit) : Four :=
  lift a * lift (x + u) * (1 - lift (y + v))
  - lift a * lift x * (1 - lift y)
  - lift a * lift u * (1 - lift v)
  - twice (x * (a * v)) + twice (x * u * a)

set_option maxRecDepth 4000 in
private theorem diff_skew : ∀ a x y u v : Bit,
    diff a x y u v + diff a y x v u = 0 := by decide

/-- Polarization of the cut modulo four, with its cross term in the even subgroup. -/
theorem polar (A : ι → ι → Bit) (hs : ∀ i j, A i j = A j i)
    (he : ∀ i, (∑ j, A i j) = 0) (x y : ι → Bit) :
    cut A (x + y) - cut A x - cut A y = twice (∑ i, x i * (∑ j, A i j * y j)) := by
  let M := fun i j => diff (A i j) (x i) (x j) (y i) (y j)
  have sm : ∀ i j, M i j + M j i = 0 := by
    intro i j
    unfold M
    rw [hs j i]; exact diff_skew _ _ _ _ _
  have dg : ∀ i, M i i = 0 := fun i =>
    (show ∀ a b c : Bit, diff a b b c c = 0 by decide) _ _ _
  have e := skewSum M sm dg univ
  have z : (∑ i, ∑ j, twice (x i * y i * A i j)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [← map_sum, ← mul_sum, he i, mul_zero, map_zero]
  simp only [M, diff, sum_add_distrib, sum_sub_distrib, z, add_zero] at e
  apply sub_eq_zero.mp
  simp only [cut, Pi.add_apply, mul_sum, map_sum]
  exact e

variable [DecidableEq ι]

/-- Discrete derivative of the low bit, represented in the even subgroup modulo four. -/
def Slope (A : ι → ι → Bit) (B : (ι → Bit) → Bit) : Prop :=
  ∀ x i, twice (B (x + Pi.single i 1) - B x) =
    (∑ j, lift (A i j)) + twice (∑ j, A i j * x j)

theorem cut_single (A : ι → ι → Bit) (hz : ∀ i, A i i = 0) (i : ι) :
    cut A (Pi.single i 1) = ∑ j, lift (A i j) := by
  unfold cut
  rw [Fintype.sum_eq_single i]
  · refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst j; simp [hz]
    · simp [Pi.single_eq_of_ne h]
  · intro k hk; simp [Pi.single_eq_of_ne hk]

theorem single_slope (A : ι → ι → Bit) (hs : ∀ i j, A i j = A j i)
    (hz : ∀ i, A i i = 0) (he : ∀ i, (∑ j, A i j) = 0)
    (x : ι → Bit) (i : ι) :
    cut A (x + Pi.single i 1) - cut A x =
      (∑ j, lift (A i j)) + twice (∑ j, A i j * x j) := by
  have h := polar A hs he (Pi.single i 1) x
  rw [Fintype.sum_eq_single i (f := fun k => (Pi.single i 1 : ι → Bit) k * (∑ j, A k j * x j))
      (fun k hk => by simp [Pi.single_eq_of_ne hk]), Pi.single_eq_same, one_mul, cut_single A hz,
      add_comm (Pi.single i 1), sub_right_comm] at h
  rw [add_comm (∑ j, lift (A i j))]
  exact sub_eq_iff_eq_add.mp h

/-- Integrate the edge derivative by toggling the support one vertex at a time. -/
theorem cut_of_slope (A : ι → ι → Bit) (B : (ι → Bit) → Bit) (hs : ∀ i j, A i j = A j i)
    (hz : ∀ i, A i i = 0) (he : ∀ i, (∑ j, A i j) = 0) (hB : Slope A B)
    (x : ι → Bit) : twice (B x - B 0) = cut A x := by
  let vec := fun (s : Finset ι) (i : ι) => if i ∈ s then x i else 0
  suffices h : ∀ s, twice (B (vec s) - B 0) = cut A (vec s) by
    have huv : vec univ = x := by funext i; simp [vec]
    rw [← huv]; exact h univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have z : vec ∅ = 0 := by funext i; simp [vec]
    rw [z]; simp [cut]
  | @insert i s hi ih =>
    by_cases xi : x i = 0
    · have h : vec (insert i s) = vec s := by
        funext j; by_cases ji : j = i
        · subst j; simp [vec, xi]
        · simp [vec, ji]
      rw [h]; exact ih
    · have one : x i = 1 := (show ∀ a : Bit, a ≠ 0 → a = 1 by decide) _ xi
      have h : vec (insert i s) = vec s + Pi.single i 1 := by
        funext j; by_cases ji : j = i
        · subst j; simp [vec, hi, one]
        · simp [vec, ji]
      rw [h, ← sub_add_sub_cancel _ (B (vec s)), map_add, ih, hB, ← single_slope A hs hz he,
        sub_add_cancel]

/-- The constant bit costs no extra information once a kernel shift is known. -/
theorem baseline (A : ι → ι → Bit) (p : ι → Bit) (B : (ι → Bit) → Bit)
    (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (hp : Completion A p)
    (hB : Slope A B) (x v : ι → Bit) (hv : Kernel A v) : B (x + v) = B x := by
  have he := even_rows A p hs hz hp
  have h := polar A hs he x v
  simp only [kernel_cut A p v hs hz hp hv, sub_zero, hv _, mul_zero, sum_const_zero, map_zero] at h
  apply sub_left_inj (a := B 0) |>.mp
  apply twice_inj
  rw [cut_of_slope A B hs hz he hB, cut_of_slope A B hs hz he hB]
  exact sub_eq_zero.mp h

/-- Equality of all translated low-bit tables is exactly a binary kernel shift. -/
theorem record_iff (A : ι → ι → Bit) (p : ι → Bit) (B : (ι → Bit) → Bit)
    (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (hp : Completion A p)
    (hB : Slope A B) (x y : ι → Bit) :
    (∀ t, B (x + t) = B (y + t)) ↔ Kernel A (x + y) := by
  constructor
  · intro h i
    have h0 : B x = B y := by simpa using h 0
    have eq := hB x i
    rw [h0, h (Pi.single i 1), hB] at eq
    have e := twice_inj (add_left_cancel eq)
    simp only [Pi.add_apply, mul_add, sum_add_distrib, e, bit_add]
  · intro hv t
    have h : x + t + (x + y) = y + t := by
      rw [add_add_add_comm, show x + x = 0 from funext fun _ => bit_add _, zero_add, add_comm]
    rw [← h]
    exact (baseline A p B hs hz hp hB (x + t) _ hv).symm

end Knot.Cut
