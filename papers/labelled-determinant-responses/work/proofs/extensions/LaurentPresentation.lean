module
public import LaurentAction
public import Move.CCharacters

@[expose] public section
noncomputable section
namespace Knot.Alex
open LaurentPolynomial

variable {ι : Type} [Fintype ι] (g : Drawing ι) (v : ι → Bool) (r c : ι)
    {G : Type} [Group G] (p : Wirtinger g v r ≃* G)

/-- The full set of signed crossing rows and one pinned column present
the abelianized kernel of degree as a Laurent module. No row is discarded. -/
theorem laurent_presentation (N : Type) [AddCommGroup N] [Module (LaurentPolynomial ℤ) N]
    (x : ι → N) :
    let d := degree g v r p
    let m := meridian g v r p
    letI := deckModule (MulEquiv.toAdditive (deck d (m c)))
    (x c = 0 ∧ ∀ i, x (top g v r i) + (T 1 : LaurentPolynomial ℤ) • x (left g v r i) =
      x (right g v r i) + (T 1 : LaurentPolynomial ℤ) • x (top g v r i)) ↔
      ∃! f : Additive (ModuleGroup d) →ₗ[LaurentPolynomial ℤ] N, ∀ i,
        f (Additive.ofMul (Abelianization.of (reduced (degree_one g v r p c) (m i)))) = x i := by
  intro d m
  let _ := deckModule (MulEquiv.toAdditive (deck d (m c)))
  let s : N ≃+ N :=
    { toFun := fun y => (T 1 : LaurentPolynomial ℤ) • y
      invFun := fun y => (T (-1) : LaurentPolynomial ℤ) • y
      left_inv := fun y => by
        dsimp only
        rw [smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
      right_inv := fun y => by
        dsimp only
        rw [smul_smul, ← T_add, add_neg_cancel, T_zero, one_smul]
      map_add' := fun _ _ => smul_add _ _ _ }
  let readLinear (f : Additive (ModuleGroup d) →ₗ[LaurentPolynomial ℤ] N) :
      Test g v r c p s :=
    ⟨AddMonoidHom.toMultiplicativeRight f.toAddMonoidHom, by
      intro z
      change f (MulEquiv.toAdditive (deck d (m c)) (Additive.ofMul z)) =
        (T 1 : LaurentPolynomial ℤ) • f (Additive.ofMul z)
      rw [← deckModule_T, map_smul]⟩
  let u := universal g v r c p s
  constructor
  · intro h
    let a := u.symm ⟨x, h⟩
    let b := MonoidHom.toAdditiveLeft a.val
    have step (y : Additive (ModuleGroup d)) :
        b ((T 1 : LaurentPolynomial ℤ) • y) = (T 1 : LaurentPolynomial ℤ) • b y := by
      rw [deckModule_T]
      exact a.property y.toMul
    let f : Additive (ModuleGroup d) →ₗ[LaurentPolynomial ℤ] N :=
      { b with map_smul' := deck_linear b step }
    refine ⟨f, ?_, ?_⟩
    · intro i
      exact congrArg (fun t => t.val i) (u.apply_symm_apply ⟨x, h⟩)
    · intro l hl
      have eq : readLinear l = a := u.injective (by
        rw [show u a = _ from u.apply_symm_apply ⟨x, h⟩]
        exact Subtype.ext (funext hl))
      apply LinearMap.ext
      intro y
      exact congrArg (fun t => (t.val y.toMul).toAdd) eq
  · rintro ⟨f, hf, _⟩
    have hv : (u (readLinear f)).val = x := funext hf
    rw [← hv]
    exact (u (readLinear f)).property

end Knot.Alex
