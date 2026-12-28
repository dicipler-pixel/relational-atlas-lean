module

public import Knot.Plane
public import Knot.Trees

@[expose] public section


/-! The surviving diagonal states are reindexed by coordinate bases of the
checkerboard space. Their equal cardinality cancels a common phase, leaving
exactly the signed tree weights in the squared integer bracket. -/
noncomputable section
namespace Knot.Plane
open Count Module Knot.Bracket

variable {ι : Type} [Fintype ι] {A : ι → ι → F} {p : ι → F}

/-- Turn a set of selected edges into a total smoothing diagonal. -/
def shift (p : ι → F) : (ι → Bool) ≃ (ι → Bool) where
  toFun s i := decide (p i = 1) ^^ s i
  invFun d i := decide (p i = 1) ^^ d i
  left_inv s := funext fun i => (show ∀ x y : Bool, (x ^^ (x ^^ y)) = y by decide) _ _
  right_inv d := funext fun i => (show ∀ x y : Bool, (x ^^ (x ^^ y)) = y by decide) _ _

theorem shift_iff (hs : ∀ i j, A i j = A j i) (he : Euler A p) (s : ι → Bool) :
    regular (Response.graph A) (shift p s) ↔ Trees.isTree A p s := by
  have t : selected p (shift p s) = (fun i => s i = true) := by
    funext i
    apply propext
    exact (show ∀ a : F, ∀ b : Bool, a ≠ bit (decide (a = 1) ^^ b) ↔ b = true by decide) _ _
  rw [regular_iff hs he,t]
  rfl

theorem tree_card {s : ι → Bool} (ht : Trees.isTree A p s) :
    Fintype.card {i // s i = true} = finrank F (op A p).ker := by
  have e := LinearEquiv.ofBijective (project (op A p).ker (fun i => s i = true)) ht
  rw [e.finrank_eq,finrank_pi]

private def adjusted (a x : F) (s t : Bool) : ZMod 4 :=
  delta (decide (a = 1) ^^ s) (decide (a = 1) ^^ t) (decide (x = 1)) -
    ((if s then 1 else 0) - (if t then 1 else 0))

private theorem step : ∀ (a x : F) (s t : Bool) (z : ZMod 4),
    realPhase (adjusted a x s t + z) =
      ((if s then (if a = x then 1 else -1) else 1) *
       (if t then (if a = x then 1 else -1) else 1)) * realPhase z := by decide

omit [Fintype ι] in
private theorem adjusted_prod (p x : ι → F) (s t : ι → Bool) (u : Finset ι) :
    realPhase (∑ i ∈ u, adjusted (p i) (x i) (s i) (t i)) =
      ∏ i ∈ u, ((if s i then Trees.weight p x i else 1) *
        (if t i then Trees.weight p x i else 1)) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [realPhase]
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, step, Finset.prod_insert hi, ih]
    rfl

theorem tree_phase (x : ι → F) {s t : ι → Bool}
    (a : Trees.isTree A p s) (b : Trees.isTree A p t) :
    realPhase (∑ i, delta (shift p s i) (shift p t i) (Response.sign x i)) =
      (∏ i, if s i then Trees.weight p x i else 1) *
      (∏ i, if t i then Trees.weight p x i else 1) := by
  have e : (∑ i, adjusted (p i) (x i) (s i) (t i)) =
      ∑ i, delta (shift p s i) (shift p t i) (Response.sign x i) := by
    simp only [adjusted, Finset.sum_sub_distrib, Finset.sum_boole,
      ← Fintype.card_subtype,tree_card a,tree_card b, sub_self,sub_zero]
    rfl
  rw [← e, adjusted_prod, Finset.prod_mul_distrib]

variable [DecidableEq ι]

theorem total_expand (b : (ι → Bool) → Prop) (w : ι → ℤ) [DecidablePred b] :
    Trees.total b w = ∑ s : ι → Bool, if b s then (∏ i, if s i then w i else 1) else 0 := by
  unfold Trees.total
  have eq (X Y : Fintype (ι → Bool)) : @Finset.univ _ X = @Finset.univ _ Y := by
    rw [Subsingleton.elim X Y]
  rw [eq _ (inferInstance : Fintype (ι → Bool))]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : b i <;> simp only [h,ite_true,ite_false]

theorem squared_eq (hs : ∀ i j, A i j = A j i) (he : Euler A p) (x : ι → F) :
    squared (Response.graph A) (Response.sign x) =
      (Trees.total (Trees.isTree A p) (Trees.weight p x))^2 := by
  classical
  unfold squared
  rw [total_expand,sq,Finset.sum_mul_sum,Fintype.sum_prod_type]
  symm
  apply Fintype.sum_equiv (shift p)
  intro s
  apply Fintype.sum_equiv (shift p)
  intro t
  unfold contribution
  by_cases a : Trees.isTree A p s
  · by_cases b : Trees.isTree A p t
    · rw [ite_eq_left a,ite_eq_left b,ite_eq_left
        (And.intro ((shift_iff hs he s).mpr a) ((shift_iff hs he t).mpr b))]
      exact (tree_phase x a b).symm
    · simp [b,shift_iff hs he]
  · simp [a,shift_iff hs he]

end Knot.Plane
