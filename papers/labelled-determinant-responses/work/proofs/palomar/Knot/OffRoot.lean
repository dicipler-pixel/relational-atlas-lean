module

public import Knot.Universal

@[expose] public section


/-!
# Off-root binary measurements

A presented system has even degrees by the quaternary row identity alone.
On the adjacency kernel its signed edge differences therefore sum to zero in
each row. Thus the edge differences away from one chosen site determine all
the others. One additional binary observation at an edge records whether its
quaternary mixed difference is negative.
-/

namespace Knot.OffRoot
open Count Response Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : ι → ι → F} {D : (ι → F) → ℕ}

/-- A function of the reported magnitudes only, requiring no sign vector. -/
def extra (t : Finset ι → ℕ) (i j : ι) : F :=
  if Pairs.readPair (Bracket.code ∘ t) i j = -1 then 1 else 0

/-- This single bit is the signed-edge difference. Off the graph it vanishes. -/
theorem extra_eq (hd : Presented A D) (x : ι → F) (i j : ι) :
    extra (full D x) i j = edges A x i j := by
  have test : ∀ a b c : F, (if Pairs.weight (decide (a = 1))
      (decide (b = 1)) (decide (c = 1)) = -1 then 1 else 0) = a * (b - c) := by decide
  unfold extra
  rw [Pairs.readPair_eq (hd x).valid]
  exact test (A i j) (x i) (x j)

/-- The row identity supplies even degree without a completion assumption. -/
theorem even (hd : Presented A D) (i : ι) : ∑ j, A i j = 0 := by
  have project : ∀ a : F, ∀ u v : Bool, Cut.red (Pairs.weight (decide (a = 1)) u v) = a :=
    by decide
  have e := congrArg Cut.red (Pairs.row (hd 0).valid i)
  simp only [map_sum, Pairs.coeff, graph, project, map_add, Cut.bit_add] at e
  exact e

theorem row_zero (hd : Presented A D) (v : ι → F) (hadj : adj A v = 0)
    (i : ι) : ∑ j, edges A v i j = 0 := by
  have e : ∑ j, A i j * v j = 0 := congrFun hadj i
  change ∑ j, A i j * (v i - v j) = 0
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, even hd i, zero_mul, e, sub_zero]

/-- On the adjacency kernel the deleted star carries no independent information. -/
theorem edges_zero (hd : Presented A D) (r : ι) (v : ι → F) (hadj : adj A v = 0)
    (he : ∀ i j, i ≠ r → j ≠ r → A i j = 1 → edges A v i j = 0) : edges A v = 0 := by
  have away (i j : ι) (hi : i ≠ r) (hj : j ≠ r) : edges A v i j = 0 := by
    by_cases h : A i j = 1
    · exact he i j hi hj h
    have h0 := (show ∀ a : F, a ≠ 1 → a = 0 by decide) _ h
    change A i j * (v i - v j) = 0
    rw [h0, zero_mul]
  have star (i : ι) (hi : i ≠ r) : edges A v i r = 0 := by
    have e := row_zero hd v hadj i
    rw [sum_eq_single r] at e
    · exact e
    · exact fun j _ hj => away i j hi hj
    · simp
  funext i j
  change edges A v i j = 0
  by_cases hi : i = r
  · subst i
    by_cases hj : j = r
    · subst j
      change A r r * (v r - v r) = 0
      simp
    have e : A j r * (v j - v r) = 0 := star j hj
    change A r j * (v r - v j) = 0
    rw [Universal.symmetric hd r j, ← neg_sub, mul_neg, e, neg_zero]
  by_cases hj : j = r
  · subst j; exact star i hi
  exact away i j hi hj

end Knot.OffRoot
