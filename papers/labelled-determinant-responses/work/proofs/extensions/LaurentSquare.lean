module
public import LaurentRows
public import Mathlib.Algebra.Module.Presentation.Basic

@[expose] public section
noncomputable section
namespace Knot.Alex
open LaurentPolynomial Wir

variable {ι : Type} [Fintype ι] [DecidableEq ι] (g : Drawing ι) (v : ι → Bool) (r c : ι)

/-- The actual reduced Alexander matrix, with rows giving relations. -/
def squareRelations : Module.Relations (LaurentPolynomial ℤ) where
  G := Key r
  R := Key r
  relation i := ∑ j : Key r, Finsupp.single j
    (Polynomial.toLaurent (alexanderMatrix v r c g i j))

/-- Square Laurent presentation in Mathlib's sense, with explicit generator images. -/
theorem laurent_square {G : Type} [Group G] (p : Wirtinger g v r ≃* G) :
    let d := degree g v r p
    let m := meridian g v r p
    letI := deckModule (MulEquiv.toAdditive (deck d (m c)))
    ∃ S : (squareRelations g v r c).Solution (Additive (ModuleGroup d)),
      S.IsPresentation ∧ ∀ j : Key r, S.var j =
        Additive.ofMul (Abelianization.of (reduced (degree_one g v r p c) (m (column r c j)))) := by
  intro d m
  let M := Additive (ModuleGroup d)
  let s := MulEquiv.toAdditive (deck d (m c))
  let _ := deckModule s
  let a : Test g v r c p s :=
    ⟨AddMonoidHom.toMultiplicativeRight (AddMonoidHom.id M), fun _ => rfl⟩
  let x := (universal g v r c p s a).val
  have hc : x c = 0 := (universal g v r c p s a).property.1
  have rows := (laurent_rows g v r c x hc).mpr (by
    intro i
    rw [deckModule_T, deckModule_T]
    exact (universal g v r c p s a).property.2 i)
  have comb {N : Type} [AddCommGroup N] [Module (LaurentPolynomial ℤ) N]
      (z : Key r → N) (i : Key r) :
      Finsupp.linearCombination (LaurentPolynomial ℤ) z ((squareRelations g v r c).relation i) =
        ∑ j : Key r, Polynomial.toLaurent (alexanderMatrix v r c g i j) • z j := by
    change Finsupp.linearCombination (LaurentPolynomial ℤ) z (∑ j : Key r, Finsupp.single j
      (Polynomial.toLaurent (alexanderMatrix v r c g i j))) = _
    rw [map_sum]
    simp only [Finsupp.linearCombination_single]
  let S : (squareRelations g v r c).Solution M :=
    { var := fun j => x (column r c j)
      linearCombination_var_relation := fun i => by
        exact (comb (fun j => x (column r c j)) i).trans (rows i) }
  have universalS {N : Type} [AddCommGroup N] [Module (LaurentPolynomial ℤ) N]
      (Y : (squareRelations g v r c).Solution N) :
      ∃! f : M →ₗ[LaurentPolynomial ℤ] N, S.postcomp f = Y := by
    let y (i : ι) := if h : Equiv.swap r c i ≠ r then Y.var (show Key r from ⟨_,h⟩) else 0
    have yc : y c = 0 := by simp [y]
    have ycol (j : Key r) : y (column r c j) = Y.var j := by simp [y,column,j.property]
    have rel := (laurent_rows g v r c y yc).mp (by
      intro i
      simp_rw [ycol]
      exact (comb Y.var i).symm.trans (Y.linearCombination_var_relation i))
    have h : ∃! f : M →ₗ[LaurentPolynomial ℤ] N, ∀ i, f (x i) = y i :=
      (laurent_presentation g v r c p N y).mp ⟨yc, rel⟩
    have eq (f : M →ₗ[LaurentPolynomial ℤ] N) :
        S.postcomp f = Y ↔ ∀ i, f (x i) = y i := by
      constructor
      · intro hY i
        by_cases b : i = c
        · rw [b,hc,yc,map_zero]
        have ne : Equiv.swap r c i ≠ r := by simpa [Equiv.swap_apply_eq_iff] using b
        let j : Key r := ⟨_, ne⟩
        have e : f (x (column r c j)) = Y.var j := congrArg (fun Z => Z.var j) hY
        rw [← ycol] at e
        simpa only [column, j, Equiv.swap_apply_self] using e
      · intro hy
        apply Module.Relations.Solution.ext
        funext j
        exact (hy (column r c j)).trans (ycol j)
    obtain ⟨f,hf,uniq⟩ := h
    exact ⟨f, (eq f).mpr hf, fun l hl => uniq l ((eq l).mp hl)⟩
  refine ⟨S, ?_, fun _ => rfl⟩
  apply Module.Relations.Solution.IsPresentationCore.isPresentation
  exact {
    desc := fun Y => (universalS Y).exists.choose
    postcomp_desc := fun Y => (universalS Y).exists.choose_spec
    postcomp_injective := fun h => (universalS _).unique h rfl }

end Knot.Alex
