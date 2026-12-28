import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Matrix.Mul

/-!
PASS2 m8 standalone certificate (direction d26).

It formalizes the scalar bridge missing from the manuscript proof
`K_ij = b_i^T G^{-1} b_j`, the general symmetric 2x2 signed Goeritz
downdate identity, the unique odd modulo-4 sign selection, and the exact
even (72/72) and odd (3,-1,-1,-1) controls.  This is a new formal artifact,
not a replay of m16's PASS1 and not a general all-n theorem.
-/

namespace PASS2.Goeritz

/-! ## General symmetric 2x2 signed downdate identity over a commutative ring -/

section Symmetric2x2

variable {α : Type*} [CommRing α]

/-- Determinant of the symmetric 2x2 matrix [[a,b],[b,c]]. -/
def mu2 (a b c : α) : α := a * c - b ^ 2

/-- Scalar `b_i^T adj(G) b_j` for `G = [[a,b],[b,c]]`, `b_i=(u0,u1)`,
`b_j=(v0,v1)`. -/
def Aij2 (a b c u0 u1 v0 v1 : α) : α :=
  u0 * (c * v0 - b * v1) + u1 * (-b * v0 + a * v1)

/-- Determinant of one-column downdate `G - 2*s*b_i*b_i^T`. -/
def detOne2 (a b c u0 u1 s : α) : α :=
  (a - 2 * s * u0 ^ 2) * (c - 2 * s * u1 ^ 2)
    - (b - 2 * s * u0 * u1) ^ 2

/-- Determinant of two-column downdate
`G - 2*s_i*b_i*b_i^T - 2*s_j*b_j*b_j^T`. -/
def detTwo2 (a b c u0 u1 v0 v1 si sj : α) : α :=
  (a - 2 * si * u0 ^ 2 - 2 * sj * v0 ^ 2)
      * (c - 2 * si * u1 ^ 2 - 2 * sj * v1 ^ 2)
    - (b - 2 * si * u0 * u1 - 2 * sj * v0 * v1) ^ 2

/-- General signed transfer identity for every commutative ring and every
`s_i, s_j` (no invertibility or sign restriction needed). -/
theorem signed_downdate_2x2 (a b c u0 u1 v0 v1 si sj : α) :
    detOne2 a b c u0 u1 si * detOne2 a b c v0 v1 sj
      - mu2 a b c * detTwo2 a b c u0 u1 v0 v1 si sj
      = 4 * si * sj * (Aij2 a b c u0 u1 v0 v1) ^ 2 := by
  unfold detOne2 detTwo2 mu2 Aij2
  ring

end Symmetric2x2

/-! ## Scalar bridge `K_ij = b_i^T G^{-1} b_j` -/

section ScalarBridge

variable {F : Type*} [Field F]

/-- `G^{-1} = (a*c-b^2)^{-1} * [[c,-b],[-b,a]]`; this is the scalar bilinear
form `b_i^T G^{-1} b_j`, written entrywise. -/
noncomputable def Kij2 (a b c u0 u1 v0 v1 : F) : F :=
  u0 * ((c * (a * c - b ^ 2)⁻¹) * v0 + ((-b) * (a * c - b ^ 2)⁻¹) * v1)
    + u1 * (((-b) * (a * c - b ^ 2)⁻¹) * v0
        + (a * (a * c - b ^ 2)⁻¹) * v1)

/-- The missing scalar bridge: `A_ij = b_i^T adj(G) b_j = mu * K_ij` where
`K_ij = b_i^T G^{-1} b_j` and `mu = det G`. -/
theorem scalar_bridge (a b c u0 u1 v0 v1 : F) (h : a * c - b ^ 2 ≠ 0) :
    Aij2 a b c u0 u1 v0 v1
      = (a * c - b ^ 2) * Kij2 a b c u0 u1 v0 v1 := by
  unfold Aij2 Kij2
  have h' : c * a - b ^ 2 ≠ 0 := by
    have e : c * a - b ^ 2 = a * c - b ^ 2 := by ring
    rwa [e]
  field_simp [h']
  ring

/-- The signed identity expressed directly through the scalar `K_ij`. -/
theorem signed_downdate_with_K (a b c u0 u1 v0 v1 si sj : F)
    (h : a * c - b ^ 2 ≠ 0) :
    detOne2 a b c u0 u1 si * detOne2 a b c v0 v1 sj
      - mu2 a b c * detTwo2 a b c u0 u1 v0 v1 si sj
      = 4 * si * sj * ((a * c - b ^ 2) * Kij2 a b c u0 u1 v0 v1) ^ 2 := by
  rw [← scalar_bridge a b c u0 u1 v0 v1 h]
  exact signed_downdate_2x2 a b c u0 u1 v0 v1 si sj

end ScalarBridge

/-! ## Odd residues modulo 4 select a unique sign -/

section OddSign

/-- If `x,y` are both odd modulo 4, equality with both `y` and `-y` is
impossible.  This is the residue lemma behind odd unsigned sign selection. -/
theorem odd_residue_sign_unique (x y : ZMod 4)
    (hx : x = 1 ∨ x = 3) (hy : y = 1 ∨ y = 3) :
    ¬ (x = y ∧ x = -y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

end OddSign

/-! ## Explicit even and odd controls as exact integer matrices -/

section Controls

open Matrix

/-- Exact even control `G`. -/
def G : Matrix (Fin 3) (Fin 3) ℤ :=
  !![4, -2, -1; -2, 4, -1; -1, -1, 4]
def bi : Fin 3 → ℤ := ![1, -1, 0]
def bj : Fin 3 → ℤ := ![1, 0, -1]
def Gi : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, 0, -1; 0, 2, -1; -1, -1, 4]
def Gj : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -2, 1; -2, 4, -1; 1, -1, 2]
def Gij : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 0, 1; 0, 2, -1; 1, -1, 2]
def AijEven : ℤ := dotProduct bi (G.adjugate.mulVec bj)

theorem G_det : G.det = 36 := by decide
theorem Gi_det : Gi.det = 12 := by decide
theorem Gj_det : Gj.det = 6 := by decide
theorem Gij_det : Gij.det = -2 := by decide
theorem AijEven_eq : AijEven = 6 := by decide
theorem G_adjugate : G * G.adjugate = (36 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by decide

theorem even_signed_identity :
    Gi.det * Gj.det - G.det * Gij.det = 4 * AijEven ^ 2 := by
  decide
theorem even_unsigned_products : |G.det * Gij.det| = |Gi.det * Gj.det| := by
  decide
theorem even_wrong_plus_lhs_zero :
    |(36 : ℤ) * 2 - (1 : ℤ) * (12 * 6)| = 0 := by decide
theorem even_correct_minus_lhs_144 :
    |(36 : ℤ) * 2 - (-1 : ℤ) * (12 * 6)| = 4 * (6 : ℤ) ^ 2 := by decide
theorem even_sign_ambiguous_mod4 :
    (72 : ZMod 4) = (1 : ZMod 4) * 72 ∧ (72 : ZMod 4) = (-1 : ZMod 4) * 72 := by
  decide

/-- Exact odd control `H = [[2,-1],[-1,2]]` and its downdates. -/
def H : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]
def hbi : Fin 2 → ℤ := ![1, -1]
def hbj : Fin 2 → ℤ := ![1, 0]
def Hi : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
def Hj : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; -1, 2]
def Hij : Matrix (Fin 2) (Fin 2) ℤ := !![-2, 1; 1, 0]
def AijOdd : ℤ := dotProduct hbi (H.adjugate.mulVec hbj)

theorem H_det : H.det = 3 := by decide
theorem Hi_det : Hi.det = -1 := by decide
theorem Hj_det : Hj.det = -1 := by decide
theorem Hij_det : Hij.det = -1 := by decide
theorem AijOdd_eq : AijOdd = 1 := by decide
theorem H_adjugate : H * H.adjugate = (3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide

theorem odd_signed_identity :
    Hi.det * Hj.det - H.det * Hij.det = 4 * AijOdd ^ 2 := by
  decide
theorem odd_unsigned_formula :
    |(3 : ℤ) * 1 - (-1 : ℤ) * (1 * 1)| = 4 * (1 : ℤ) ^ 2 := by decide
theorem odd_sign_unique_numeric :
    (3 : ZMod 4) = (-1 : ZMod 4) * 1 ∧ (3 : ZMod 4) ≠ (1 : ZMod 4) * 1 := by
  decide

end Controls

#print axioms signed_downdate_2x2
#print axioms scalar_bridge
#print axioms signed_downdate_with_K
#print axioms odd_residue_sign_unique
#print axioms even_signed_identity
#print axioms even_unsigned_products
#print axioms even_wrong_plus_lhs_zero
#print axioms even_correct_minus_lhs_144
#print axioms even_sign_ambiguous_mod4
#print axioms odd_signed_identity
#print axioms odd_unsigned_formula
#print axioms odd_sign_unique_numeric

end PASS2.Goeritz
