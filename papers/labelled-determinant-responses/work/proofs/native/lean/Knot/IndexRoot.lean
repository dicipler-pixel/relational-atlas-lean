module

public import Knot.Drawing

@[expose] public section


/-!
# Both checkerboards and arbitrary Goeritz cofactors

Use transpositions to enumerate all vertices except the selected row
and column. In a matrix with vanishing row and column sums, changing
which row is deleted replaces at most one surviving row by the negative
sum of all old rows. The same argument applies to the columns.
-/
noncomputable section
namespace Knot.Index
open Matrix Plane Arcs Conway Count
open scoped Plane
variable {V : Type} [DecidableEq V] (o : V)

abbrev Others := {v : V // v ≠ o}
def remaining (a : V) (i : Others o) := Equiv.swap o a i.val

theorem remaining_iff (a i : V) : (∃ j, remaining o a j = i) ↔ i ≠ a := by
  constructor
  · rintro ⟨j,rfl⟩ h
    exact j.property ((Equiv.swap o a).injective (h.trans (Equiv.swap_apply_left o a).symm))
  · intro h
    refine ⟨⟨Equiv.swap o a i,?_⟩, Equiv.swap_apply_self o a i⟩
    exact fun e => h (Equiv.swap_apply_eq_iff.mp e |>.trans (Equiv.swap_apply_left o a))

theorem remaining_injective (a : V) : Function.Injective (remaining o a) :=
  fun _ _ h => Subtype.ext ((Equiv.swap o a).injective h)

def deleted (M : Matrix V V ℤ) (a b : V) :=
  M.submatrix (remaining o a) (remaining o b)

variable [Fintype V]

theorem neg_total (f : V → ℤ) (hf : ∑ i, f i = 0) :
    f o = -∑ i : Others o, f i.val := by
  have h := (Fintype.sum_subtype_add_sum_subtype (fun j => j = o) f).trans hf
  let _ : Fintype {j : V // j = o} := Subtype.fintype (fun j => j = o)
  have e : (∑ i : {j : V // j = o}, f i.val) = f o := by
    rw [Fintype.sum_eq_single (⟨o,rfl⟩ : {j : V // j = o})]
    exact fun x ne => (ne (Subtype.ext x.property)).elim
  change (∑ i : {j : V // j = o}, f i.val) + (∑ i : Others o, f i.val) = 0 at h
  rw [e] at h
  exact eq_neg_of_add_eq_zero_left h

theorem row_change (M : Matrix V V ℤ) (hc : ∀ j, (∑ i, M i j) = 0) (a b : V) :
    (deleted o M a b).det.natAbs = (deleted o M o b).det.natAbs := by
  by_cases h : a = o
  · rw [h]
  let k : Others o := ⟨a,h⟩
  let N := deleted o M o b
  have e : deleted o M a b = N.updateRow k (∑ i, (-1:ℤ) • N i) := by
    ext i j
    by_cases q : i = k
    · subst i
      rw [updateRow_self,Finset.sum_apply]
      simp only [N,deleted,submatrix_apply,remaining,k,Equiv.swap_apply_right,Equiv.swap_self,
        Equiv.refl_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul,Finset.sum_neg_distrib]
      exact neg_total o (fun u => M u (remaining o b j)) (hc _)
    have ne : i.val ≠ a := fun e => q (Subtype.ext e)
    rw [updateRow_ne q]
    simp [N,deleted,remaining,Equiv.swap_apply_of_ne_of_ne i.property ne]
  rw [e,det_updateRow_sum]
  simp [N]

theorem both_changes (M : Matrix V V ℤ) (hc : ∀ j, (∑ i, M i j) = 0)
    (hr : ∀ i, (∑ j, M i j) = 0) (a b : V) :
    (deleted o M a b).det.natAbs = (M.submatrix (fun i : Others o => i.val)
      (fun j : Others o => j.val)).det.natAbs := by
  rw [row_change o M hc a b,← det_transpose]
  change (deleted o Mᵀ b o).det.natAbs = _
  rw [row_change o Mᵀ hr b o]
  have eq : remaining o o = Subtype.val := by funext i; simp [remaining]
  rw [deleted,eq,← transpose_submatrix,det_transpose]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def fullIncidence (h t : ι → V) : Matrix V ι ℤ :=
  of fun x i => (if x = h i then 1 else 0) - (if x = t i then 1 else 0)

omit [DecidableEq ι] [Fintype ι] in
theorem column_sum (h t : ι → V) (i : ι) :
    (∑ x, fullIncidence h t x i) = 0 := by
  simp [fullIncidence,Finset.sum_sub_distrib]

def beforeDeletion (h t : ι → V) (w : ι → ℤ) :=
  let B := fullIncidence h t
  B * diagonal w * Bᵀ

theorem before_zero (h t : ι → V) (w : ι → ℤ) (j : V) :
    (∑ i, beforeDeletion h t w i j) = 0 := by
  change (∑ i, ∑ k, (fullIncidence h t * diagonal w) i k * fullIncidence h t j k) = 0
  simp only [mul_diagonal]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,column_sum,zero_mul,Finset.sum_const_zero]

omit [Fintype V] in
theorem before_symm (h t : ι → V) (w : ι → ℤ) :
    (beforeDeletion h t w)ᵀ = beforeDeletion h t w := by
  simp [beforeDeletion,transpose_mul,Matrix.mul_assoc]

variable (g : Drawing ι) (c : ℕ × Bool → F)

abbrev FaceOf := Arcs.Component g.visits (g.smooth c)

def goeritzMinor (v : ι → Bool) (a b : FaceOf g c) :=
  let p := g.visits
  let d := g.smooth c
  deleted (vertex p d 0) (beforeDeletion (Plane.head p d) (Plane.tail p d) (g.weights c v)) a b

theorem any_root (hc : Regions.Coloring g.visits g.turn c)
    (hs : ∀ k, c (k,true) ≠ c (k,false)) (v : ι → Bool) (a b : FaceOf g c) :
    (goeritzMinor g c v a b).det.natAbs = g.determinant v := by
  let p := g.visits
  let d := g.smooth c
  let M := beforeDeletion (Plane.head p d) (Plane.tail p d) (g.weights c v)
  have col : ∀ j, (∑ i, M i j) = 0 := before_zero _ _ _
  have row : ∀ i, (∑ j, M i j) = 0 := by
    have hh : Mᵀ = M := before_symm _ _ _
    intro i
    have e : (∑ j, Mᵀ j i) = 0 := by rw [hh,col]
    exact e
  exact (both_changes (vertex p d 0) M col row a b).trans (g.shade_independent c hc hs v)

end Knot.Index
