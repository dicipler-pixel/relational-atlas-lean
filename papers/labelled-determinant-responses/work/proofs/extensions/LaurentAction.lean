module
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Module.LinearMap.Defs

@[expose] public section
noncomputable section
namespace Knot.Alex
open LaurentPolynomial

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- Let the Laurent indeterminate act by an additive automorphism. -/
@[instance_reducible] def deckModule (s : M ≃+ M) : Module (LaurentPolynomial ℤ) M :=
  let u : (AddMonoid.End M)ˣ := ⟨s.toAddMonoidHom, s.symm.toAddMonoidHom,
    by ext x; exact s.apply_symm_apply x, by ext x; exact s.symm_apply_apply x⟩
  Module.compHom M (AddMonoidAlgebra.liftNCRingHom (Int.castRingHom (AddMonoid.End M))
    ((Units.coeHom _).comp (zpowersHom _ u)) (fun x y => Int.cast_commute x _))

theorem deckModule_T (s : M ≃+ M) (x : M) :
    letI := deckModule s
    (T 1 : LaurentPolynomial ℤ) • x = s x := by
  let u : (AddMonoid.End M)ˣ := ⟨s.toAddMonoidHom, s.symm.toAddMonoidHom,
    by ext z; exact s.apply_symm_apply z, by ext z; exact s.symm_apply_apply z⟩
  change (AddMonoidAlgebra.liftNCRingHom (Int.castRingHom (AddMonoid.End M))
    ((Units.coeHom _).comp (zpowersHom _ u)) (fun a b => Int.cast_commute a _)
      (AddMonoidAlgebra.single (1:ℤ) 1)) x = _
  rw [AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul, MonoidHom.comp_apply,
    zpowersHom_apply, show Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) = 1 from rfl, zpow_one]
  rfl

variable [Module (LaurentPolynomial ℤ) M] [Module (LaurentPolynomial ℤ) N]

/-- Intertwining one deck step implies Laurent linearity, including inverse steps. -/
theorem deck_linear (f : M →+ N)
    (h : ∀ x, f ((T 1 : LaurentPolynomial ℤ) • x) = (T 1 : LaurentPolynomial ℤ) • f x)
    (r : LaurentPolynomial ℤ) (x : M) : f (r • x) = r • f x := by
  induction r using LaurentPolynomial.induction_on with
  | h_C a =>
    have c : (C a : LaurentPolynomial ℤ) = a :=
      (congrArg C Int.cast_id.symm).trans (map_intCast C a)
    rw [c, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  | h_add hp hq => rw [add_smul, add_smul, map_add, hp, hq]
  | h_C_mul_T n a ih =>
    rw [T_add, ← mul_assoc, mul_comm _ (T 1), mul_smul, h, ih, smul_smul]
  | h_C_mul_T_Z n a ih =>
    have inv (y : M) :
        f ((T (-1) : LaurentPolynomial ℤ) • y) = (T (-1) : LaurentPolynomial ℤ) • f y := by
      have z := congrArg (fun z => (T (-1) : LaurentPolynomial ℤ) • z)
        (h ((T (-1) : LaurentPolynomial ℤ) • y))
      simp only [smul_smul, ← T_add, add_neg_cancel, neg_add_cancel, T_zero, one_smul] at z
      exact z.symm
    rw [sub_eq_add_neg, T_add, ← mul_assoc, mul_comm _ (T (-1)), mul_smul, inv, ih, smul_smul]

end Knot.Alex
