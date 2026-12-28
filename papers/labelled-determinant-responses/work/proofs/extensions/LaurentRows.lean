module
public import LaurentPresentation
public import Move.Matrices
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section
noncomputable section
namespace Knot.Alex
open LaurentPolynomial Wir TrivSqZeroExt Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] (g : Drawing ι) (v : ι → Bool) (r c : ι)

/-- Apply the existing row-restoration theorem over the trivial square-zero
extension R ⊕ N. Its square-zero summand carries the arbitrary module N. -/
theorem laurent_rows {N : Type} [AddCommGroup N] [Module (LaurentPolynomial ℤ) N]
    (x : ι → N) (hc : x c = 0) :
    (∀ i : Key r, (∑ j : Key r, Polynomial.toLaurent (alexanderMatrix v r c g i j) •
      x (column r c j)) = 0) ↔
      ∀ i, x (top g v r i) + (T 1 : LaurentPolynomial ℤ) • x (left g v r i) =
      x (right g v r i) + (T 1 : LaurentPolynomial ℤ) • x (top g v r i) := by
  let R := LaurentPolynomial ℤ
  let _ : Module Rᵐᵒᵖ N := Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let _ : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  let E := TrivSqZeroExt R N
  let ρ := inlHom R N
  let u : Eˣ := ⟨ρ (T 1), ρ (T (-1)),
    by rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one],
    by rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]⟩
  let j := inrHom R N
  let z : Key r → E := fun i => j (x (column r c i))
  have ev : Polynomial.eval₂RingHom (Int.castRingHom E) u.val =
      ρ.comp Polynomial.toLaurent := by
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.comp_apply,
        Polynomial.toLaurent_X]
  have transfer (a : R) (y : N) : ρ a * j y = j (a • y) := inl_mul_inr a y
  have inj : Function.Injective j := inr_injective
  have eq : (∀ i : Key r, (∑ k : Key r, Polynomial.toLaurent (alexanderMatrix v r c g i k) •
      x (column r c k)) = 0) ↔ Palette.applied u g v r c *ᵥ z = 0 := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    simp only [Palette.applied, ev, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Matrix.map_apply, RingHom.comp_apply, z, transfer, ← map_sum, Pi.zero_apply]
    exact (map_eq_zero_iff j inj).symm
  have extz : extend r c z = fun i => j (x i) := by
    funext i
    by_cases h : i = c
    · rw [h, extend_zero, hc, map_zero]
    have b : Equiv.swap r c i ≠ r := by simpa [Equiv.swap_apply_eq_iff] using h
    simp [extend, z, column, b]
  rw [eq, Palette.equations, extz, Palette.all_arcs u g v r (fun i => j (x i))]
  apply forall_congr'
  intro i
  change ρ (T 1) * j (x (left g v r i)) + (1 - ρ (T 1)) * j (x (top g v r i)) =
    j (x (right g v r i)) ↔ _
  rw [sub_mul, one_mul, transfer, transfer, ← map_sub, ← map_add, inj.eq_iff,
    ← add_sub_assoc, sub_eq_iff_eq_add, add_comm]
end Knot.Alex
