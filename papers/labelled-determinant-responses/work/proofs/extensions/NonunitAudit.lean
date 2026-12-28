module

public import PlaitTurn
public import Move.CWir
@[expose] public section
noncomputable section
namespace Extremal.Nonunit
open Knot Knot.Wir Knot.Alex

abbrev I := FamilyConway.Site 2
def a : I := none
def b : I := some none
def r : I := some (some 0)
def u : I := some (some 1)
def v : I → Bool := fun _ => false
def x (i : I) : ZMod 4 := if i = b then 2 else 0
def g := Drawing.extremal 1

/-- On the four-site extremizer, a nonunit endomorphism makes row restoration
false. The pin is a and the omitted row is the first ordinary crossing r. -/
theorem obstruction :
    x a = 0 ∧ ¬ IsUnit (2 : ZMod 4) ∧ ∀ i : I,
      (x (top g v r i) + 2*x (left g v r i) =
        x (right g v r i) + 2*x (top g v r i)) ↔ i ≠ r := by
  refine ⟨by decide, ?_, ?_⟩
  · intro h
    have z : (2 : ZMod 4) * 2 = 2 * 0 := by decide
    exact (show (2 : ZMod 4) ≠ 0 by decide) (h.mul_right_inj.mp z)
  have each (i : I) : i = a ∨ i = b ∨ i = r ∨ i = u := by
    rcases i with (_|(_|j))
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · have hj : j = 0 ∨ j = 1 := (show ∀ t : Fin 2, t = 0 ∨ t = 1 by decide) j
      rcases hj with rfl | rfl
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
  let prev := fun i : I => if i = a then u else if i = b then a else if i = r then b else r
  have upper_eq (i : I) : upper g.visits v r i = u := by
    apply previous_unique _ _ (previous _ _ _ _)
    change Previous (FamilyConway.visits 2) v (over (FamilyConway.visits 2) v i) u
    unfold Previous
    rcases each i with h|h|h|h <;> rw [h] <;> decide
  have lower_eq (i : I) : incoming g.visits v r i = prev i := by
    apply previous_unique _ _ (previous _ _ _ _)
    change Previous (FamilyConway.visits 2) v (under (FamilyConway.visits 2) v i) (prev i)
    unfold Previous
    rcases each i with h|h|h|h <;> rw [h] <;> unfold prev <;> decide
  have turn_eq (i : I) : g.turn i = decide (i = a ∨ i = u) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact (turn_desired 1 i).trans (by
      rcases each i with h|h|h|h <;> rw [h] <;> simp only [a,b,r,u,desired] <;> decide)
  intro i
  simp only [left,right,top,upper_eq,lower_eq,turn_eq]
  rcases each i with h|h|h|h <;> rw [h] <;> unfold prev <;> decide

end Extremal.Nonunit
end
#print axioms Extremal.Nonunit.obstruction

#print axioms Extremal.wave
#print axioms Extremal.slope
#print axioms Extremal.arc
#print axioms Extremal.cell
#print axioms Extremal.boundary
#print axioms Extremal.closed
#print axioms Extremal.arc_diff
#print axioms Extremal.cell_diff
#print axioms Extremal.regular
#print axioms Extremal.eval
#print axioms Extremal.f
#print axioms Extremal.periodic
#print axioms Extremal.chart
#print axioms Extremal.sector
#print axioms Extremal.local_jet
#print axioms Extremal.speed
#print axioms Extremal.sector_diff
#print axioms Extremal.sector_cover
#print axioms Extremal.derivative
#print axioms Extremal.smooth
#print axioms Extremal.immersion
#print axioms Extremal.ordinary
#print axioms Extremal.bottom
#print axioms Extremal.middle
#print axioms Extremal.strips
#print axioms Extremal.strips_bottom
#print axioms Extremal.strips_middle
#print axioms Extremal.at_cell
#print axioms Extremal.rows
#print axioms Extremal.On
#print axioms Extremal.Cap
#print axioms Extremal.wave_inj
#print axioms Extremal.cap_unique
#print axioms Extremal.spot
#print axioms Extremal.visible
#print axioms Extremal.shared
#print axioms Extremal.wave_bounds
#print axioms Extremal.wave_one
#print axioms Extremal.roots
#print axioms Extremal.root_jet
#print axioms Extremal.crossing_options
#print axioms Extremal.ordinary_only
#print axioms Extremal.desired
#print axioms Extremal.bottom_only
#print axioms Extremal.middle_only
#print axioms Extremal.collisions
#print axioms Extremal.factor
#print axioms Extremal.area
#print axioms Extremal.visit_jet
#print axioms Extremal.paired
#print axioms Extremal.det_eq
#print axioms Extremal.sign
#print axioms Extremal.root_bounds
#print axioms Extremal.root_inc
#print axioms Extremal.slot
#print axioms Extremal.stamp
#print axioms Extremal.bounds
#print axioms Extremal.chronological
#print axioms Extremal.stamp_inj
#print axioms Extremal.Covers
#print axioms Extremal.package
#print axioms Extremal.event_labels
#print axioms Extremal.rank_visits
#print axioms Extremal.first_shade
#print axioms Extremal.turn_desired
