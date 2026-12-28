module

public import Knot.Response

@[expose] public section


/-! Signed basis sums and a one-site change of weights. -/
noncomputable section
namespace Knot.Trees
open Count
variable {ι : Type} [Fintype ι]

def total (b : (ι → Bool) → Prop) (w : ι → ℤ) : ℤ := by
  classical
  exact ∑ s : ι → Bool, if b s then (∏ i, if s i then w i else 1) else 0

def weight (p x : ι → F) (i : ι) : ℤ := if p i = x i then 1 else -1

variable [DecidableEq ι]
def dropAt {R : Type} [Zero R] (w : ι → R) (i : ι) : ι → R :=
  fun j => if j = i then 0 else w j
def flip (w : ι → ℤ) (i : ι) : ι → ℤ :=
  fun j => if j = i then -w j else w j

theorem single (b : (ι → Bool) → Prop) (w : ι → ℤ) (i : ι) :
    total b (flip w i) = 2 * total b (dropAt w i) - total b w := by
  classical
  unfold total
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : b s
  · simp only [h,ite_true]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j => if s j then dropAt w i j else (1:ℤ)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j => if s j then w j else (1:ℤ)) (Finset.mem_univ i)]
    have eq (u : ι → ℤ) (hu : ∀ j, j ≠ i → u j = w j) :
        (∏ j ∈ Finset.univ.erase i, if s j then u j else (1:ℤ)) =
        (∏ j ∈ Finset.univ.erase i, if s j then w j else (1:ℤ)) :=
      Finset.prod_congr rfl (fun j hj => by rw [hu j (Finset.mem_erase.mp hj).1])
    rw [eq (flip w i) (by intro j hj; simp [flip,hj]),
        eq (dropAt w i) (by intro j hj; simp [dropAt,hj])]
    cases e : s i <;> simp only [flip,dropAt,ite_true,Bool.false_eq_true,ite_false] <;> ring
  · simp [h]

theorem twice (b : (ι → Bool) → Prop) (w : ι → ℤ) (i j : ι) :
    total b (flip (flip w i) j) =
      4*total b (dropAt (dropAt w i) j) - 2*total b (dropAt w j) -
      2*total b (dropAt w i) + total b w := by
  have h : dropAt (flip w i) j = flip (dropAt w j) i := by
    funext k
    by_cases e : k = j <;> by_cases d : k = i <;> simp [dropAt, flip,e,d]; grind
  have q : dropAt (dropAt w j) i = dropAt (dropAt w i) j := by
    funext k; by_cases e : k = j <;> by_cases d : k = i <;> simp [dropAt,e,d]
  rw [single,h,single,single,q]
  ring

end Knot.Trees
