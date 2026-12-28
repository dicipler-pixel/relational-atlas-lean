module

public import Knot.Plane
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section


/-! An arbitrary basis of the checkerboard color-change space yields an
invertible binary Gram matrix. Its orthogonal projector and the coordinate
bases are independent of the auxiliary choice of basis. -/
noncomputable section
namespace Knot.Plane
open Matrix Module Count

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → ι → F} {p : ι → F}

omit [DecidableEq ι] in
private theorem gram {r : Type} [Fintype r] [DecidableEq r]
    (U : Matrix ι r F) (C : Matrix r ι F) (left : C * U = 1) (symm : (U*C)ᵀ = U*C) :
    IsUnit (Uᵀ * U).det ∧ U * (Uᵀ * U)⁻¹ * Uᵀ = U*C := by
  have eq : Cᵀ * Uᵀ = U*C := (transpose_mul U C).symm.trans symm
  have inv : C*Cᵀ * (Uᵀ * U) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Cᵀ, eq, Matrix.mul_assoc U, left,
        Matrix.mul_one, left]
  refine ⟨isUnit_det_of_left_inverse inv,?_⟩
  rw [Matrix.inv_eq_left_inv inv, Matrix.mul_assoc, Matrix.mul_assoc C, eq,
    ← Matrix.mul_assoc C, left, Matrix.one_mul]

theorem exists_basis (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (he : Euler A p) :
    ∃ B : Matrix (Fin (finrank F (op A p).ker)) ι F,
      IsUnit (B * Bᵀ).det ∧
      (∀ i j, (Bᵀ * (B * Bᵀ)⁻¹ * B) i j = if i = j then 1 + p i else A i j) ∧
      (∀ s : ι → Bool, Function.Bijective (fun x : Fin (finrank F (op A p).ker) → F =>
        fun i : {i // s i = true} => (Bᵀ *ᵥ x) i.val) ↔ Trees.isTree A p s) := by
  let K := (op A p).ker
  let e := (finBasis F K).equivFun.symm
  let Q := op A (1 + p)
  have hq (v : ι → F) : Q v ∈ K := by
    rw [LinearMap.mem_ker]
    unfold Q
    rw [opposite,map_add,projection he]
    funext i
    exact Cut.bit_add _
  let q := Q.codRestrict K hq
  let U := LinearMap.toMatrix' (K.subtype.comp e.toLinearMap)
  let C := LinearMap.toMatrix' (e.symm.toLinearMap.comp q)
  have hu (v : Fin (finrank F K) → F) : U *ᵥ v = (e v).val :=
    LinearMap.toMatrix'_mulVec _ _
  have hc (v : ι → F) : C *ᵥ v = e.symm (q v) :=
    LinearMap.toMatrix'_mulVec _ _
  have left : C * U = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, hu, hc, Matrix.one_mulVec]
    have onK (y : K) : q y.val = y := by
      apply Subtype.ext
      change op A (1+p) y.val = y.val
      rw [opposite,show op A p y.val = 0 from LinearMap.mem_ker.mp y.property,zero_add]
    rw [onK,e.symm_apply_apply]
  have proj (v : ι → F) : (U*C) *ᵥ v = Q v := by
    rw [← Matrix.mulVec_mulVec,hc,hu,e.apply_symm_apply]
    rfl
  have coeff (i j : ι) : (U*C) i j = if i = j then 1 + p i else A i j := by
    have h := congrFun (proj (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one] at h
    change (U*C) i j = Q (Pi.single j 1) i at h
    rw [h]
    by_cases ij : i = j
    · subst j; simp [Q,op_apply,Pi.single_apply,mul_ite,hz]
    · simp [Q,op_apply,Pi.single_apply,mul_ite,ij]
  have symm : (U*C)ᵀ = U*C := by
    ext i j
    rw [transpose_apply,coeff,coeff,hs i j]
    by_cases h : i = j
    · subst j; rfl
    · simp [h,Ne.symm h]
  obtain ⟨unit,eq⟩ := gram U C left symm
  refine ⟨Uᵀ,?_⟩
  simp only [transpose_transpose, eq]
  refine ⟨unit,coeff,fun s => ?_⟩
  simp only [hu]
  exact Function.Bijective.of_comp_iff (project K (fun i => s i = true)) e.bijective

end Knot.Plane
