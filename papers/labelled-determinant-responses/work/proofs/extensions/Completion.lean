import Knot.Reverse

/-!
PASS2 standalone linear-algebra bridge. No symmetry or zero-diagonal
hypothesis is needed: Cut.Completion is exactly matrix idempotence over F_2.
-/

noncomputable section
namespace Knot.Pass2
open Knot Count Module
open scoped Matrix

variable {ι : Type} [Fintype ι]

/-- The matrix `A + diagonal p`, with a bare function `A` read as a matrix. -/
def completionMatrix [DecidableEq ι] (A : ι → ι → F) (p : ι → F) : Matrix ι ι F :=
  fun i j => A i j + if i = j then p i else 0

omit [Fintype ι] in
/-- The explicit entry formula is literally matrix addition of `A` and `diagonal p`. -/
theorem completionMatrix_eq_add_diagonal [DecidableEq ι] (A : ι → ι → F) (p : ι → F) :
    completionMatrix A p = (show Matrix ι ι F from A) + Matrix.diagonal p := by
  rfl

/-- `Plane.op` is multiplication by `A + diagonal p`. -/
theorem op_eq_mulVec [DecidableEq ι] (A : ι → ι → F) (p v : ι → F) :
    Plane.op A p v = completionMatrix A p *ᵥ v := by
  funext i
  simp [Plane.op_apply, completionMatrix, Matrix.mulVec_apply_eq_sum,
    Finset.sum_add_distrib, add_mul]

/-- Coordinate idempotence of `Plane.op` is matrix idempotence. -/
theorem op_idempotent_iff_matrix_idempotent [DecidableEq ι] (A : ι → ι → F) (p : ι → F) :
    (∀ v, Plane.op A p (Plane.op A p v) = Plane.op A p v) ↔
      completionMatrix A p * completionMatrix A p = completionMatrix A p := by
  classical
  constructor
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec]
    simpa only [op_eq_mulVec] using h (Pi.single j 1)
  · intro h v
    simp only [op_eq_mulVec, Matrix.mulVec_mulVec, h]

/-- Expanded Completion equation iff `(A + diag p)^2 = A + diag p`.
The reverse direction is obtained by testing on coordinate vectors. -/
theorem completion_iff_op_idempotent (A : ι → ι → F) (p : ι → F) :
    Cut.Completion A p ↔
      ∀ v, Plane.op A p (Plane.op A p v) = Plane.op A p v := by
  constructor
  · intro hp
    exact Plane.idempotent hp
  · intro h
    classical
    intro i j
    have hij := congrFun (h (Pi.single j 1)) i
    have sing (k : ι) : Plane.op A p (Pi.single j 1) k =
        A k j + if k = j then p k else 0 := by
      simp [Plane.op_apply, Pi.single_apply, mul_ite]
    rw [Plane.op_apply] at hij
    simp only [sing, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hij
    have aux : ∀ a b c d e : F, a + b + (c + e) = d + e → a = d + b + c := by
      decide
    have eq : (if i = j then p i * p i else 0) = if i = j then p i else 0 := by
      split
      · exact (show ∀ a : F, a * a = a by decide) _
      · simp
    rw [eq] at hij
    exact aux _ _ _ _ _ hij

/-- STZ's algebraic condition is definitionally/provably the local Completion
condition, for an arbitrary finite index type and arbitrary binary `A,p`. -/
theorem completion_iff_matrix_idempotent [DecidableEq ι] (A : ι → ι → F) (p : ι → F) :
    Cut.Completion A p ↔
      completionMatrix A p * completionMatrix A p = completionMatrix A p :=
  (completion_iff_op_idempotent A p).trans (op_idempotent_iff_matrix_idempotent A p)

#print axioms completionMatrix_eq_add_diagonal
#print axioms op_eq_mulVec
#print axioms op_idempotent_iff_matrix_idempotent
#print axioms completion_iff_op_idempotent
#print axioms completion_iff_matrix_idempotent

end Knot.Pass2
