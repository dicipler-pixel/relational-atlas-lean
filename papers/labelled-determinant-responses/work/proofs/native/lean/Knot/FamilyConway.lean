module

public import Knot.Arithmetic
public import Knot.Conway
public import Knot.Family
public import Knot.Readings

@[expose] public section


/-!
# A synthetic family satisfying the integer Conway-data interface

For m ordinary sites and two distinguished sites, take the first pass in order
a, b, 0, ..., m-1. The second pass visits a,b for odd m and b,a for even m,
then the ordinary sites in reverse order. This file checks the alternation graph
and constructs algebraic skein data. No ambient knot or topological identification
is postulated.
-/

namespace Knot.FamilyConway

abbrev Site (m : ℕ) := Option (Option (Fin m))

variable {m : ℕ}

def left : Site m → ℕ
  | none => 0
  | some none => 1
  | some (some i) => i.val + 2

def right : Site m → ℕ
  | none => if (m : ZMod 2) = 1 then m+2 else m+3
  | some none => if (m : ZMod 2) = 1 then m+3 else m+2
  | some (some i) => 2*m + 3 - i.val

theorem ordered (i : Site m) : left i < right i := by
  rcases i with (_|(_|i)) <;> simp only [left, right] <;> (try split_ifs) <;> omega

theorem distinct (m : ℕ) :
    Function.Injective (fun p : Site m × Bool =>
      if p.2 then right p.1 else left p.1) := by
  rintro ⟨(_|(_|i)),(_|_)⟩ ⟨(_|(_|j)),(_|_)⟩
  all_goals by_cases h : (m : ZMod 2) = 1 <;> simp [left, right, h] <;> (try omega)

def visits (m : ℕ) : Conway.Visits (Site m) :=
  ⟨left, right, ordered, distinct m⟩

theorem graph (m : ℕ) : (fun i j => decide (Family.A (Fin m) i j = 1)) =
    (visits m).alternate := by
  funext i j
  rcases i with (_|(_|i)) <;> rcases j with (_|(_|j))
  all_goals
    by_cases h : (m : ZMod 2) = 1
    all_goals simp [Family.A, visits, Conway.Visits.alternate, Conway.Visits.arc, left, right, h]
  all_goals try omega
  all_goals
    have sides (u v : Fin m) : u.val + 2 < 2*m + 3 - v.val := by omega
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, sides, true_and, and_true, Fin.lt_def]
    omega


open Knot.Cut

def c (x : Site m → Bit) (s : Finset (Site m)) (k : ℕ) : ℤ :=
  if k = 0 then 1 else if k = 2 then -Witness.Q (Fin m) (x + Readings.mask s) else 0

def smooth (x : Site m → Bit) (s : Finset (Site m)) (i : Site m) (k : ℕ) : ℤ :=
  Witness.sign (x i) * (c x s (k+1) - c x (insert i s) (k+1))

def twice (x : Site m → Bit) (s : Finset (Site m)) (i j : Site m) (k : ℕ) : ℤ :=
  Witness.sign (x j) * (smooth x s i (k+1) - smooth x (insert j s) i (k+1))

theorem sign_eq : ∀ b : Bit,
    Conway.sign (decide (b = 1)) = Witness.sign b := by decide

theorem sign_twice (b : Bit) (z : ℤ) : z = Witness.sign b * (Witness.sign b * z) := by
  rw [← mul_assoc, show Witness.sign b * Witness.sign b = 1 from
    (show ∀ t : Bit, Witness.sign t * Witness.sign t = 1 by decide) b, one_mul]

theorem mirror (x : Site m → Bit) :
    Witness.Q (Fin m) (1 - x) = Witness.Q (Fin m) x := by
  have z : Witness.Z (Fin m) (1 - x) = -Witness.Z (Fin m) x := by
    simp only [Witness.Z, Pi.sub_apply, Pi.one_apply, Witness.sign_compl, Finset.sum_neg_distrib]
  have h : Witness.L (Fin m) (1 - x) = Witness.L (Fin m) x := by
    simp only [Witness.L, z, Pi.sub_apply, Pi.one_apply, Witness.sign_compl]
    ring
  unfold Witness.Q
  rw [h]

theorem eval (x : Site m → Bit) (s : Finset (Site m)) :
    Witness.D (Fin m) (x + Readings.mask s) = (Conway.evaluation 0 (c x s)).natAbs := by
  unfold Witness.D Conway.evaluation
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp [c]
  have h := Witness.Q_eq (Fin m) (x + Readings.mask s)
  omega

theorem constant_of_components (i j : Site m) :
    ((Family.A (Fin m) i j).val : ℤ) = if (visits m).components i j = 1 then 1 else 0 := by
  have he : decide (Family.A (Fin m) i j = 1) = (visits m).alternate i j :=
    congrFun (congrFun (graph m) i) j
  have code : ∀ a : Bit, ∀ b c : Bool, decide (a = 1) = (b ^^ c) →
      (a.val : ℤ) = if (if b = c then 3 else 1 : ℕ) = 1 then 1 else 0 := by decide
  exact code _ _ _ he

theorem c_mixed (x : Site m → Bit) (s : Finset (Site m)) (i j : Site m)
    (ne : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    (c x s 2 - c x (insert i s) 2) -
      (c x (insert j s) 2 - c x (insert i (insert j s)) 2) =
    ((Family.A (Fin m) i j).val : ℤ) * Witness.sign (x i) * Witness.sign (x j) := by
  have hij : i ∉ insert j s := by simp [ne, hi]
  simp only [c, OfNat.ofNat_ne_zero, ite_false, ite_true]
  rw [Witness.mask_insert (Fin m) x (insert j s) i hij, Witness.mask_insert (Fin m) x s j hj,
    Witness.mask_insert (Fin m) x s i hi]
  have h := Witness.Q_mixed (Fin m) (x + Readings.mask s) i j ne
  rw [show (x + Readings.mask s) i = x i by simp [Readings.mask, hi],
      show (x + Readings.mask s) j = x j by simp [Readings.mask, hj]] at h
  rw [← h]
  ring

theorem cst (x : Site m → Bit) (s : Finset (Site m)) (i j : Site m)
    (ne : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    twice x s i j 0 = if (visits m).components i j = 1 then 1 else 0 := by
  unfold twice smooth
  rw [← mul_sub, c_mixed x s i j ne hi hj, ← constant_of_components]
  have h : ∀ a b : Bit, ∀ z : ℤ,
      Witness.sign b * (Witness.sign a * (z * Witness.sign a * Witness.sign b)) = z := by
    intro a b z
    calc
      _ = Witness.sign b * (Witness.sign b * (Witness.sign a * (Witness.sign a * z))) := by ring
      _ = z := by rw [← sign_twice, ← sign_twice]
  exact h _ _ _

/-- An integer skein-data witness for every site count and every sign vector. -/
def witness (x : Site m → Bit) :
    Conway.Data (fun i j => decide (Family.A (Fin m) i j = 1))
      (fun i => decide (x i = 1)) (fun s => Witness.D (Fin m) (x + Readings.mask s)) where
  visits := visits m
  graph := graph m
  bound := 0
  c := c x
  smooth := smooth x
  twice := twice x
  constant := fun _ => rfl
  eval := eval x
  mirror := by
    intro s k
    unfold c
    rw [Witness.mask_compl, mirror]
  skein := by
    intro s i _ k
    rw [sign_eq]
    exact sign_twice _ _
  skeinSmooth := by
    intro s i j _ _ _ k
    rw [sign_eq]
    exact sign_twice _ _
  normalized := cst x

end Knot.FamilyConway
