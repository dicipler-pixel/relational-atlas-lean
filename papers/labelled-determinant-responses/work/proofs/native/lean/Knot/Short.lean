module

public import Knot.Response

@[expose] public section


/-!
# Extending omitted-site binary observations

The first discrete derivative of a binary record is affine. Its values away
from one site therefore propagate by induction, and the mirror law supplies
the other half. The two presentations need not share a graph.
-/

namespace Knot.Short
open Count Response Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A B : ι → ι → F} {D E : (ι → F) → ℕ} {x y : ι → F}

def agree (r : ι) (a b : Finset ι → F) : Prop := ∀ s, r ∉ s → s.card ≤ 2 → a s = b s

theorem gradient (hd : Presented A D) (x : ι → F) (i : ι) (s : Finset ι) (hi : i ∉ s) :
    low D x (insert i s) - low D x s = low D x {i} - low D x ∅ -
      ∑ j ∈ s, (low D x {i} + low D x {j} - low D x ∅ - low D x {i,j}) := by
  have e := congrArg Cut.red (Pairs.gradient (hd x).valid i s hi)
  simp only [map_sub, map_sum] at e
  refine e.trans (congrArg (fun z => low D x {i} - low D x ∅ - z) (sum_congr rfl ?_))
  intro j hj
  have ne : i ≠ j := fun h => hi (h.symm ▸ hj)
  rw [← Pairs.at_empty (hd x).valid i j ne, map_sub, map_sub, map_add]
  rfl

theorem mirror (hd : Presented A D) (x : ι → F) (s : Finset ι) :
    low D x sᶜ = low D x s := congrArg Cut.red ((hd x).valid.mirror s)

theorem extend (hd : Presented A D) (he : Presented B E) (r : ι)
    (ha : agree r (low D x) (low E y)) : low D x = low E y := by
  have base := ha ∅ (notMem_empty _) (by simp)
  have one (i : ι) (hi : r ≠ i) := ha {i} (by simp [hi]) (by simp)
  have two (i j : ι) (hi : r ≠ i) (hj : r ≠ j) :=
    ha {i,j} (by simp [hi, hj]) ((card_insert_le _ _).trans (by simp))
  have off (s : Finset ι) : r ∉ s → low D x s = low E y s := by
    induction s using Finset.induction_on with
    | empty => exact fun _ => base
    | @insert i s hi ih =>
      intro h
      simp only [mem_insert, not_or] at h
      obtain ⟨ri,rs⟩ := h
      have e := gradient hd x i s hi
      rw [ih rs, one i ri, base] at e
      apply sub_left_inj.mp (e.trans ((congrArg (fun z => low E y {i} - low E y ∅ - z)
        (sum_congr rfl ?_)).trans (gradient he y i s hi).symm))
      intro j hj
      have rj : r ≠ j := fun h => rs (h.symm ▸ hj)
      rw [one j rj, two i j ri rj]
  funext s
  by_cases hr : r ∈ s
  · rw [← mirror hd x s, ← mirror he y s]
    exact off _ (notMem_compl.mpr hr)
  exact off s hr

end Knot.Short
