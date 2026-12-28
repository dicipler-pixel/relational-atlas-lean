module

public import Move.Invariance
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section


/-! The inverse-generator ambiguity. Reversing the generator acts by
T ↦ T⁻¹. Reverse each degree-at-most-one row, clearing denominators. -/
noncomputable section
namespace Knot.Cyclic
open Polynomial Matrix
theorem trans {P Q S : ℤ[X]} (h : Same P Q) (k : Same Q S) : Same P S := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,k⟩ := k
  refine ⟨c+a,b+d,?_⟩
  rw [pow_add,pow_add,mul_assoc,mul_assoc]
  rcases h with h|h <;> rcases k with k|k <;>
    simp only [h,mul_neg,← mul_assoc,mul_comm (X^c) (X^b)] <;>
    simp only [mul_assoc,k,mul_neg,neg_neg] <;> tauto

def variableUnit : (LaurentPolynomial ℤ)ˣ :=
  (LaurentPolynomial.isUnit_T 1).unit

theorem to_laurent (p : ℤ[X]) :
    eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) variableUnit.val p = toLaurent p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add,map_add,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,
      map_mul,map_pow,toLaurent_C,toLaurent_X]
    have e : (Int.castRingHom (LaurentPolynomial ℤ)) a = LaurentPolynomial.C a := by
      simp
    rw [e]; rfl

theorem reciprocal_eq (P Q : ℤ[X]) (n : ℕ)
    (h : ∀ (R : Type) [CommRing R] (u : Rˣ),
      eval₂ (Int.castRingHom R) u.val P =
      u.val ^ n * eval₂ (Int.castRingHom R) (u⁻¹).val Q) :
    X ^ Q.natDegree * P = X ^ n * Q.reverse := by
  apply toLaurent_injective
  rw [← to_laurent,← to_laurent,eval₂_mul,eval₂_mul,eval₂_pow,eval₂_pow,
    eval₂_X,h _ variableUnit]
  let _ : Invertible variableUnit.val := variableUnit.invertible
  let _ : Invertible (variableUnit⁻¹).val := (variableUnit⁻¹).invertible
  have z := eval₂_reverse_mul_pow (Int.castRingHom (LaurentPolynomial ℤ)) (variableUnit⁻¹).val Q
  change eval₂ _ variableUnit.val Q.reverse * (variableUnit⁻¹).val ^ Q.natDegree = _ at z
  rw [← z]
  have a : variableUnit.val ^ Q.natDegree * (variableUnit⁻¹).val ^ Q.natDegree = 1 := by
    rw [← mul_pow,show variableUnit.val * (variableUnit⁻¹).val = 1 from variableUnit.val_inv,one_pow]
  calc
    _ = variableUnit.val ^ n * eval₂ (Int.castRingHom _) variableUnit.val Q.reverse *
      (variableUnit.val ^ Q.natDegree * (variableUnit⁻¹).val ^ Q.natDegree) := by ring
    _ = _ := by rw [a,mul_one]

end Knot.Cyclic

namespace Knot.Palette
open Polynomial Matrix Cyclic Wir
variable {ι : Type} [Fintype ι] [DecidableEq ι] (g : Drawing ι) (v : ι → Bool) (r c : ι)

def back : Matrix (Key r) (Key r) ℤ[X] :=
  Matrix.of fun i j =>
    let a := incoming g.visits v r i.val
    let b := upper g.visits v r i.val
    let s := g.turn i.val ^^ v i.val
    C (ind (if s then a else i.val) (column r c j)) +
    (X-1)*C (ind b (column r c j)) - X*C (ind (if s then i.val else a) (column r c j))

theorem back_eq {R : Type} [CommRing R] (u : Rˣ) :
    (eval₂RingHom (Int.castRingHom R) u.val).mapMatrix (back g v r c) =
      u.val • applied u⁻¹ g v r c := by
  ext i j
  have h : u.val * (u⁻¹).val = 1 := u.val_inv
  simp only [back,applied,Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,Matrix.map_apply,
    of_apply,alexanderMatrix,alexanderRow,coe_eval₂RingHom,eval₂_sub,eval₂_add,eval₂_mul,
    eval₂_X,eval₂_C,eval₂_one,mul_sub,mul_add,← mul_assoc,h]
  ring

theorem back_det :
    X ^ (alexander g v r c).natDegree * (back g v r c).det =
    X ^ Fintype.card (Key r) * (alexander g v r c).reverse := by
  apply reciprocal_eq
  intro R _ u
  change eval₂RingHom _ _ _ = _ * eval₂RingHom _ _ _
  unfold alexander
  rw [RingHom.map_det,back_eq,Matrix.det_smul,RingHom.map_det]
  rfl

theorem back_represents :
    Represents (fun m u => profile g v m u⁻¹) (back g v r c).det := by
  constructor
  · intro e
    have h := back_det g v r c
    rw [e,mul_zero] at h
    exact (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (mt reverse_eq_zero.mp (nonzero g v r c))) h.symm
  refine ⟨Key r,inferInstance,inferInstance,_,rfl,?_⟩
  intro m zm t u h
  have e : (Cyclic.specialize (back g v r c) t).map
      (fun z : ℤ => (z : ZMod m)) = u.val • applied u⁻¹ g v r c := by
    rw [← back_eq]
    ext i j
    simp only [Cyclic.specialize,RingHom.mapMatrix_apply,Matrix.map_apply,
      coe_evalRingHom,coe_eval₂RingHom,h]
    exact (eval₂_at_apply (Int.castRingHom (ZMod m)) t).symm
  unfold Index.count
  rw [e]
  apply Nat.card_congr
  refine Equiv.trans ?_ ((generators u⁻¹ g v r c).trans (colored u⁻¹ g v r c))
  apply Equiv.subtypeEquivRight
  intro x
  rw [smul_mulVec,funext_iff,funext_iff]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,u.isUnit.mul_right_eq_zero]

end Knot.Palette
