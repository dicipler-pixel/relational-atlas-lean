module

public import Knot.Response

@[expose] public section


/-!
# Counting when the graph and response function are both unknown

A labelled binary record recovers its interlacement matrix by second differences.
The graph-bracket identity then forces all presented systems on that matrix to
agree at any common sign vector. Consequently varying the entire presentation
adds no records to a fibre. Only the reference system needs a completion.
-/

noncomputable section
namespace Knot.Universal
open Response Count

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A B : ι → ι → F} {D E : (ι → F) → ℕ} {x y p : ι → F}

/-- Read the binary adjacency matrix using just the baseline, singletons and pairs. -/
def matrix (b : Finset ι → F) (i j : ι) : F :=
  if i = j then 0 else b {i} + b {j} - b ∅ - b {i,j}

omit [Fintype ι] in
theorem matrix_comm (b : Finset ι → F) (i j : ι) : matrix b i j = matrix b j i := by
  by_cases h : i = j
  · subst j; rfl
  simp only [matrix, ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [add_comm, Finset.pair_comm i j]

theorem matrix_eq (hd : Presented A D) (x : ι → F) : matrix (low D x) = A := by
  funext i j
  have project : ∀ a : F, ∀ u v : Bool, Cut.red (Pairs.weight (decide (a = 1)) u v) = a :=
    by decide
  calc
    _ = Cut.red (Pairs.readPair (Bracket.code ∘ full D x) i j) := by
      by_cases e : i = j <;> simp [Pairs.readPair, e, matrix, low]
    _ = A i j := by
      rw [Pairs.readPair_eq (hd x).valid]
      exact project (A i j) (sign x i) (sign x j)

theorem graph_eq (hd : Presented A D) (he : Presented B E) (h : low D x = low E y) :
    A = B := by
  rw [← matrix_eq hd x, h, matrix_eq he y]

/-- Once the graph is fixed, comparing at a common sign vector removes all
component ambiguity, even when the original observations used different signs. -/
theorem full_eq (hd : Presented A D) (he : Presented B E) (h : low D x = low E y)
    (z : ι → F) : full D z = full E z := by
  have e := graph_eq hd he h
  subst B
  exact (Bracket.table_eq_iff (hd z) (he z)).mpr ((edge_iff A z z).mpr rfl)

/-- All responses on these labels obtainable from any presented system with record b. -/
def compatible (b : Finset ι → F) : Set (Finset ι → ℕ) :=
  {t | ∃ (B : ι → ι → F) (E : (ι → F) → ℕ) (y : ι → F),
    Presented B E ∧ low E y = b ∧ full E y = t}

theorem compatible_eq (hd : Presented A D) (x : ι → F) :
    compatible (low D x) = Count.compatible (full D) (low D) x := by
  ext t
  constructor
  · rintro ⟨B,E,y,he,h,rfl⟩
    have e := full_eq hd he h.symm y
    refine ⟨y, ?_, e⟩
    unfold low at h ⊢
    rw [e]
    exact h
  · rintro ⟨y,h,e⟩
    exact ⟨A,D,y,hd,h,e⟩

theorem symmetric (hd : Presented A D) (i j : ι) : A i j = A j i := by
  rw [← matrix_eq hd 0]
  exact matrix_comm _ _ _

theorem loopless (hd : Presented A D) (i : ι) : A i i = 0 := by
  rw [← matrix_eq hd 0]
  simp [matrix]

/-- Number of distinct full tables, allowing the graph to vary. -/
theorem count (hp : Cut.Completion A p) (hd : Presented A D) (x : ι → F) :
    Nat.card (compatible (low D x)) = 2 ^ cost A := by
  rw [compatible_eq hd x]
  exact Response.count A p D (symmetric hd) (loopless hd) hp hd x

theorem upper (hp : Cut.Completion A p) (hd : Presented A D) (x : ι → F) :
    Nat.card (compatible (low D x)) ≤ 2 ^ (Fintype.card ι - 3) := by
  rw [count hp hd x]
  exact Nat.pow_le_pow_right (by decide) (bound A (symmetric hd) (loopless hd))

end Knot.Universal
