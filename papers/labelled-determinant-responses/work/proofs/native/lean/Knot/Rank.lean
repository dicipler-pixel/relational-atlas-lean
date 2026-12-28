module

public import Knot.Trees
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section


/-! Two deletions in a signed Gram determinant. This calculation takes place
in ZMod 4. All inverses below have unit determinant. -/
noncomputable section
namespace Knot.Rank
open Matrix Count Cut Trees
variable {ι r : Type} [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r]

def gram (B : Matrix r ι Four) (w : ι → Four) := B * diagonal w * Bᵀ
def transfer (B : Matrix r ι Four) (w : ι → Four) := Bᵀ * (gram B w)⁻¹ * B

omit [Fintype r] [DecidableEq r] in
theorem gram_apply (B : Matrix r ι Four) (w : ι → Four) (a b : r) :
    gram B w a b = ∑ i, (B a i * w i) * B b i := by
  rw [gram,mul_apply]; simp only [transpose_apply, mul_diagonal]

theorem symmetric (B : Matrix r ι Four) (w : ι → Four) (i j : ι) :
    transfer B w i j = transfer B w j i := by
  have e : (gram B w)ᵀ = gram B w := by
    unfold gram
    rw [transpose_mul,transpose_transpose,transpose_mul,diagonal_transpose,Matrix.mul_assoc]
  have q : (transfer B w)ᵀ = transfer B w := by
    unfold transfer
    rw [transpose_mul,transpose_mul,transpose_transpose,transpose_nonsing_inv,e,Matrix.mul_assoc]
  exact congrArg (fun X : Matrix ι ι Four => X j i) q

variable (B : Matrix r ι Four) (w : ι → Four)
omit [Fintype r] [DecidableEq r] in
theorem deletion (i : ι) (a b : r) : gram B (dropAt w i) a b =
    gram B w a b + B a i * (-w i * B b i) := by
  rw [gram_apply,gram_apply]
  apply sub_eq_iff_eq_add'.mp
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp [dropAt]; ring
  · intro j _ h; simp [dropAt,h]
  · simp

omit [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r] in
def cols {J : Type} (idx : J → ι) : Matrix r J Four := of fun a k => B a (idx k)
omit [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r] in
def rows {J : Type} (idx : J → ι) : Matrix J r Four := of fun k a => -w (idx k) * B a (idx k)

theorem small {J : Type} (idx : J → ι) (a b : J) :
    (rows B w idx * (gram B w)⁻¹ * cols B idx) a b =
    -w (idx a) * transfer B w (idx a) (idx b) := by
  unfold transfer
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [mul_apply, cols, rows, of_apply, transpose_apply, Finset.mul_sum, mul_assoc]

theorem one (hu : IsUnit (gram B w).det) (i : ι) :
    (gram B (dropAt w i)).det = (gram B w).det * (1 - w i * transfer B w i i) := by
  let idx : Unit → ι := fun _ => i
  have h : gram B (dropAt w i) = gram B w + cols B idx * rows B w idx := by
    ext a b; simp [deletion, Matrix.mul_apply, rows, cols, idx]
  rw [h, det_add_mul _ _ hu,det_unique (n:=Unit),Matrix.add_apply,one_apply_eq,small]
  simp [idx,sub_eq_add_neg]

theorem two (hu : IsUnit (gram B w).det) (i j : ι) (ne : i ≠ j) :
    (gram B (dropAt (dropAt w i) j)).det = (gram B w).det *
    ((1 - w i * transfer B w i i)*(1 - w j * transfer B w j j) -
      w i * w j * (transfer B w i j)^2) := by
  let idx : Fin 2 → ι := ![i,j]
  have h : gram B (dropAt (dropAt w i) j) = gram B w + cols B idx * rows B w idx := by
    ext a b
    rw [deletion,deletion]
    simp [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, rows, cols, idx,dropAt, Ne.symm ne,
      add_assoc, add_comm, add_left_comm]
  rw [h, det_add_mul _ _ hu, det_fin_two]
  simp only [Matrix.add_apply,one_apply,small,idx,Matrix.cons_val_zero,Matrix.cons_val_one,
    zero_ne_one,one_ne_zero,ite_false,ite_true]
  rw [symmetric B w j i]
  ring

theorem cross (hu : IsUnit (gram B w).det) (i j : ι) (ne : i ≠ j) :
    (gram B (dropAt w i)).det * (gram B (dropAt w j)).det -
    (gram B w).det * (gram B (dropAt (dropAt w i) j)).det =
    (gram B w).det^2 * w i * w j * (transfer B w i j)^2 := by
  rw [two B w hu i j ne,one B w hu i,one B w hu j]
  ring

end Knot.Rank
