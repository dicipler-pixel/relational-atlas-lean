module
public import SharpContrast
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Knot.Atlas
open Knot.Bracket

def odds (h : ℚ) := (1+h)/(1-h)
def digit (h : ℚ) : ZMod 4 :=
  code (odds h).den - code (odds h).num.natAbs

theorem invert (a b : ℕ) (ha : a%2=1) (hb : b%2=1) :
    odds (H a b) = (a:ℚ)/b := by
  have h1 : (0:ℚ) < a := by exact_mod_cast (show 0<a by omega)
  have h2 : (0:ℚ) < b := by exact_mod_cast (show 0<b by omega)
  have n : (1:ℚ) - H a b ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos,H,div_lt_iff₀ (add_pos h1 h2)]
    linarith
  rw [odds,div_eq_div_iff n h2.ne',H]
  field_simp
  ring

theorem digit_exact (a b : ℕ) (ha : a%2=1) (hb : b%2=1) :
    digit (H a b) = code b - code a := by
  let r := odds (H a b)
  have nd : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have nb : (b:ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have eq : r.num * (b:ℤ) = (a:ℤ) * r.den := by
    exact_mod_cast (div_eq_div_iff nd nb).mp ((Rat.num_div_den r).trans (invert a b ha hb))
  have e : r.num.natAbs*b = a*r.den := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs eq
  have k := congrArg (· % 2) e
  rw [Nat.mul_mod,Nat.mul_mod a,ha,hb,mul_one,one_mul,Nat.mod_mod,Nat.mod_mod] at k
  have n : r.den%2=1 := by
    by_contra h
    have t : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd (by omega) (by omega)
    rw [r.reduced.gcd_eq_one] at t
    omega
  have u := congrArg code e
  rw [product_code _ _ (k.trans n) hb,product_code _ _ ha n] at u
  change code r.den - code r.num.natAbs = _
  rw [sub_eq_sub_iff_add_eq_add,add_comm,add_comm (code b)]
  exact u.symm

/-- Executable binary function on the reduced rational response. -/
def binary (h : ℚ) : ZMod 2 := if digit h = -1 then 1 else 0

theorem binary_correct (a b : ℕ) (ha : a%2=1) (hb : b%2=1) :
    binary (H a b) = extractBit (H a b) := by
  unfold binary extractBit
  rw [digit_exact a b ha hb,negative_iff a b ha hb]
  split <;> simp_all only

end Knot.Atlas
