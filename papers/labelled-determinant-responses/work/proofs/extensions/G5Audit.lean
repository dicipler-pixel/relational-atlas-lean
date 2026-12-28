import ZeroProfile
import GeometricLaurent
import Mathlib.RingTheory.Ideal.Span

open Knot Knot.Alex Knot.Geometry

-- An empty pair-indexed set of generators cannot generate the unit ideal.
example {ι : Type} [IsEmpty ι] (u : ι × ι → LaurentPolynomial ℤ) :
    Ideal.span (Set.range u) = ⊥ ∧
    Ideal.span (Set.range u) ≠ Ideal.span ({1} : Set (LaurentPolynomial ℤ)) := by
  have r : Set.range u = ∅ := by
    ext x
    exact ⟨fun ⟨a,_⟩ => isEmptyElim a, fun h => False.elim h⟩
  rw [r, Ideal.span_empty, Ideal.span_singleton_one]
  exact ⟨rfl, bot_ne_top⟩

-- A path back from translation +1 has degree −1, not +1.
example {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [AddAction ℤ E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ) (a : E)
    (q : Path ((1:ℤ) +ᵥ a) a) :
    Cover.number hp a (Cover.around a 1 hp q) ≠ Multiplicative.ofAdd 1 := by
  rw [Cover.circuit_number]
  exact fun h => (show (-1 : ℤ) ≠ 1 by decide) (congrArg Multiplicative.toAdd h)

#check Knot.Geometry.ClassicalProjection.chosen_marked_wirtinger
#print axioms Knot.Geometry.ClassicalProjection.chosen_marked_wirtinger
#check Knot.Geometry.ClassicalProjection.empty_cover_profile
#print axioms Knot.Geometry.ClassicalProjection.empty_cover_profile
#check Knot.Alex.deckModule
#print axioms Knot.Alex.deckModule
#check Knot.Alex.deckModule_T
#print axioms Knot.Alex.deckModule_T
#check Knot.Alex.deck_linear
#print axioms Knot.Alex.deck_linear
#check Knot.Alex.laurent_presentation
#print axioms Knot.Alex.laurent_presentation
#check Knot.Alex.laurent_rows
#print axioms Knot.Alex.laurent_rows
#check Knot.Alex.squareRelations
#print axioms Knot.Alex.squareRelations
#check Knot.Alex.laurent_square
#print axioms Knot.Alex.laurent_square
#check Knot.Geometry.ClassicalProjection.geometric_laurent
#print axioms Knot.Geometry.ClassicalProjection.geometric_laurent
