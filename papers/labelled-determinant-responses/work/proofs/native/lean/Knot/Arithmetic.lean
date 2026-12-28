module

public import Knot.Family
public import Knot.Readings
public import Knot.Bracket

@[expose] public section


/-!
Arithmetic witnesses for all numbers of ordinary sites.
This file proves the laws of the quaternary readings for explicit magnitudes,
independently of any recognition or realization theorem for planar diagrams.
-/

namespace Knot.Witness

open Knot.Cut Finset

abbrev V (ι : Type) := Option (Option ι)

def sign (a : Bit) : ℤ := if a = 1 then -1 else 1

theorem sign_flip : ∀ a : Bit, sign (a + 1) = -sign a := by decide

theorem sign_compl : ∀ a : Bit, sign (1 - a) = -sign a := by decide

def Z (ι : Type) [Fintype ι] (x : V ι → Bit) : ℤ :=
  ∑ k : ι, sign (x (some (some k)))

def delta (ι : Type) [Fintype ι] : ℤ := ((Fintype.card ι : Bit).val : ℤ)

/-- Signed lift. In even cardinality this is 1 − (X+Y)Z.
In odd cardinality it is −(XY+(X+Y)Z). -/
def L (ι : Type) [Fintype ι] (x : V ι → Bit) : ℤ :=
  1 - delta ι * (1 + sign (x none) * sign (x (some none))) -
    (sign (x none) + sign (x (some none))) * Z ι x

def D (ι : Type) [Fintype ι] (x : V ι → Bit) : ℕ := (L ι x).natAbs

variable (ι : Type) [Fintype ι]

theorem mirror (x : V ι → Bit) : D ι (1 - x) = D ι x := by
  have z : Z ι (1 - x) = -Z ι x := by
    simp only [Z, Pi.sub_apply, Pi.one_apply, sign_compl, sum_neg_distrib]
  have h : L ι (1 - x) = L ι x := by
    simp only [L, z, Pi.sub_apply, Pi.one_apply, sign_compl]
    ring
  unfold D
  rw [h]

theorem Z_parity (x : V ι → Bit) : Z ι x % 2 = delta ι := by
  have h : (Z ι x : Bit) = (Fintype.card ι : Bit) := by
    have s : ∀ a : Bit, (sign a : Bit) = 1 := by decide
    simp [Z, Int.cast_sum, s]
  unfold delta
  rw [← h]
  exact (ZMod.val_intCast (n := 2) (Z ι x)).symm

theorem normalized (x : V ι → Bit) : L ι x % 4 = 1 := by
  have h := Z_parity ι x
  have s : ∀ a : Bit, sign a = 1 ∨ sign a = -1 := by decide
  unfold L
  rcases s (x none) with a | a <;> rcases s (x (some none)) with b | b <;>
    rw [a, b] <;> ring_nf <;> omega

theorem odd (x : V ι → Bit) : D ι x % 2 = 1 := by
  have h := normalized ι x
  unfold D
  omega

def Q (x : V ι → Bit) : ℤ := (L ι x - 1) / 4

theorem Q_eq (x : V ι → Bit) : 4 * Q ι x = L ι x - 1 := by
  have h := normalized ι x
  unfold Q
  omega

theorem code_eq (x : V ι → Bit) : Bracket.code (D ι x) = (Q ι x : Four) := by
  have h := normalized ι x
  unfold Bracket.code D Q
  split
  next h' =>
    have eq : ((((L ι x).natAbs - 1) / 4 : ℕ) : ℤ) = (L ι x - 1) / 4 := by omega
    rw [← eq, Int.cast_natCast]
  next h' =>
    have eq : -((((L ι x).natAbs + 1) / 4 : ℕ) : ℤ) = (L ι x - 1) / 4 := by omega
    rw [← eq, Int.cast_neg, Int.cast_natCast]

variable [DecidableEq ι]

def flip (x : V ι → Bit) (i : V ι) : V ι → Bit := x + Pi.single i 1

omit [Fintype ι] in
theorem sign_flip_eq (x : V ι → Bit) (i : V ι) :
    sign (flip ι x i i) = -sign (x i) := by
  simp [flip, sign_flip]

omit [Fintype ι] in
theorem sign_flip_ne (x : V ι → Bit) (i j : V ι) (h : j ≠ i) :
    sign (flip ι x i j) = sign (x j) := by
  simp [flip, h]

theorem Z_special₀ (x : V ι → Bit) : Z ι (flip ι x none) = Z ι x := by
  simp [Z, flip]

theorem Z_special₁ (x : V ι → Bit) : Z ι (flip ι x (some none)) = Z ι x := by
  simp [Z, flip]

theorem Z_ordinary (x : V ι → Bit) (k : ι) :
    Z ι (flip ι x (some (some k))) = Z ι x - 2 * sign (x (some (some k))) := by
  have h : Z ι (flip ι x (some (some k))) - Z ι x = -(2 * sign (x (some (some k)))) := by
    unfold Z
    rw [← sum_sub_distrib, Fintype.sum_eq_single k]
    · rw [sign_flip_eq]; ring
    · intro j hj; simp [flip, hj]
  exact sub_eq_iff_eq_add.mp h |>.trans (by ring)

private theorem sign_weight : ∀ a b c : Bit,
    (((a.val : ℤ) * sign b * sign c : ℤ) : Four) =
      Pairs.weight (decide (a = 1)) (decide (b = 1)) (decide (c = 1)) := by decide

set_option maxHeartbeats 800000 in
theorem L_mixed (x : V ι → Bit) (i j : V ι) (h : i ≠ j) :
    L ι (flip ι x i) + L ι (flip ι x j) - L ι x - L ι (flip ι (flip ι x j) i)
      = 4 * (((Family.A ι i j).val : ℤ) * sign (x i) * sign (x j)) := by
  rcases i with _|(_|i) <;> rcases j with _|(_|j) <;> try contradiction
  all_goals
    simp only [L, Z_special₀, Z_special₁, Z_ordinary, Family.A, delta, ZMod.val_one,
      ZMod.val_zero, Nat.cast_one, Nat.cast_zero]
    simp [flip, sign_flip, h]
    ring

theorem Q_mixed (x : V ι → Bit) (i j : V ι) (h : i ≠ j) :
    Q ι (flip ι x i) + Q ι (flip ι x j) - Q ι x - Q ι (flip ι (flip ι x j) i)
      = ((Family.A ι i j).val : ℤ) * sign (x i) * sign (x j) := by
  have e := L_mixed ι x i j h
  have h₁ := Q_eq ι (flip ι x i)
  have h₂ := Q_eq ι (flip ι x j)
  have h₃ := Q_eq ι x
  have h₄ := Q_eq ι (flip ι (flip ι x j) i)
  omega

omit [Fintype ι] in
theorem mask_insert (x : V ι → Bit) (s : Finset (V ι)) (i : V ι) (hi : i ∉ s) :
    x + Readings.mask (insert i s) = flip ι (x + Readings.mask s) i := by
  funext k
  by_cases ki : k = i
  · subst k; simp [flip, Readings.mask, hi]
  · simp [flip, Readings.mask, ki]

theorem mask_compl (x : V ι → Bit) (s : Finset (V ι)) :
    x + Readings.mask (sᶜ) = 1 - (x + Readings.mask s) := by
  funext i
  by_cases h : i ∈ s
  · simp [Readings.mask, h]
  · simp [Readings.mask, h]
    exact (show ∀ a : Bit, a + 1 = 1 - a by decide) _

/-- An explicit family of positive odd integer magnitudes satisfying both
the mirror law and the oriented mixed-difference law at every base point. -/
theorem valid : Readings.Valid (Family.A ι) (fun x => Bracket.code (D ι x)) := by
  intro x
  constructor
  · intro i; simp [Family.hz]
  · intro s; simp only [mask_compl, mirror]
  · intro s i j h hi hj
    have hi' : i ∉ insert j s := by simp [h, hi]
    rw [mask_insert ι x (insert j s) i hi', mask_insert ι x s j hj, mask_insert ι x s i hi]
    simp only [code_eq]
    rw [← Int.cast_add, ← Int.cast_sub, ← Int.cast_sub, Q_mixed ι _ i j h, sign_weight]
    simp [Pairs.coeff, Readings.mask, hi, hj]

end Knot.Witness
