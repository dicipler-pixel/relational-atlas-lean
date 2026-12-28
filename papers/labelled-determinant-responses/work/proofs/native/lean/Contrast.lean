module
public import Knot.Conway
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section
noncomputable section
namespace Knot.Atlas
open Knot.Bracket

theorem signed_form (a : ℕ) (ha : a % 2 = 1) :
    ∃ m : ℤ, a = (1 - 4*m).natAbs := by
  by_cases h : a % 4 = 1
  · exact ⟨(1-(a:ℤ))/4,by omega⟩
  · exact ⟨(1+(a:ℤ))/4,by omega⟩

theorem product_code (a b : ℕ) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    code (a*b) = code a + code b := by
  obtain ⟨x,rfl⟩ := signed_form a ha
  obtain ⟨y,rfl⟩ := signed_form b hb
  rw [← Int.natAbs_mul, Conway.normalize _ (x+y) (x*y) (by ring),
    Conway.normalize _ x 0 (by ring), Conway.normalize _ y 0 (by ring),Int.cast_add,neg_add]

def H (u v : ℕ) : ℚ := ((u : ℚ) - v) / ((u : ℚ) + v)

theorem same_ratio (u v a b : ℕ) (hu : u%2=1) (ha : a%2=1)
    (h : H u v = H a b) : u*b = a*v := by
  have h1 : (0:ℚ) < u := by exact_mod_cast (show 0 < u by omega)
  have h2 : (0:ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have h3 := (div_eq_div_iff (ne_of_gt (add_pos_of_pos_of_nonneg h1 (Nat.cast_nonneg (α:=ℚ) v)))
    (ne_of_gt (add_pos_of_pos_of_nonneg h2 (Nat.cast_nonneg (α:=ℚ) b)))).mp h
  have h4 : (u:ℚ)*b = (a:ℚ)*v := by linarith
  exact_mod_cast h4

/-- A relation on a rational observation. No table or choice of signs is an input. -/
def Negative (h : ℚ) : Prop :=
  ∃ u v : ℕ, u%2=1 ∧ v%2=1 ∧ H u v = h ∧ code v - code u = -1

theorem negative_iff (a b : ℕ) (ha : a%2=1) (hb : b%2=1) :
    Negative (H a b) ↔ code b - code a = -1 := by
  constructor
  · rintro ⟨u,v,hu,hv,h,e⟩
    have k := congrArg code (same_ratio u v a b hu ha h)
    rw [product_code u b hu hb,product_code a v ha hv] at k
    rw [← e,sub_eq_sub_iff_add_eq_add]
    rw [add_comm,add_comm (code v)]
    exact k
  · exact fun e => ⟨a,b,ha,hb,rfl,e⟩

end Knot.Atlas
