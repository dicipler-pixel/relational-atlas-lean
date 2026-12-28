import Knot.Classical

/-!
Small PASS1 checker: the rotation bits are irrelevant to the switched table
once two spherical drawings have the same ordered visit word. This file does
not construct a ClassicalProjection for the extremal family.
-/

noncomputable section
namespace Knot.Geometry.ClassicalProjection
open Knot Knot.Count Knot.Response

/-- A geometric answer set is already the candidate set of every spherical
 drawing on the same sites with the same ordered visits. No equality of
 `turn`/`orderAt` is assumed. -/
theorem answers_eq_of_same_visits
    (C : ClassicalProjection) (k : C.KnotLift)
    (g : Drawing C.Site) (h : g.visits = C.drawing.visits) (r : C.Site) :
    C.answers k r = Drawing.possible r (g.bits (C.projection.above k)) := by
  rw [C.candidates]
  have ht : g.table (C.projection.above k) =
      C.drawing.table (C.projection.above k) :=
    Drawing.same_word g C.drawing h _
  have hb : g.bits (C.projection.above k) =
      C.drawing.bits (C.projection.above k) := by
    unfold Drawing.bits
    rw [ht]
  change Drawing.possible r (C.drawing.bits (C.projection.above k)) = _
  rw [hb]

/-- In particular, the whole switched table does not require transport of
 tangent rotation. -/
theorem table_eq_of_same_visits
    (C : ClassicalProjection) (k : C.KnotLift)
    (g : Drawing C.Site) (h : g.visits = C.drawing.visits) :
    g.table (C.projection.above k) = C.table k := by
  exact Drawing.same_word g C.drawing h _

#print axioms answers_eq_of_same_visits
#print axioms table_eq_of_same_visits

end Knot.Geometry.ClassicalProjection
