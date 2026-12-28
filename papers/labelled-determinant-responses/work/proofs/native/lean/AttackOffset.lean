module
public import CrossSectors

@[expose] public section
noncomputable section
namespace Knot.Stem.Trace
open Knot.Geometry Knot.Winding Knot.Sheets Set Filter Topology

variable (C : ClassicalProjection) (k : C.KnotLift) (i : C.Site)

theorem over_pos : Wir.over C.drawing.visits (C.projection.above k) i =
    (C.projection.pos (i,!(C.projection.above k i))).val := by
  unfold Wir.over
  cases C.projection.above k i <;> rfl

theorem under_pos : Wir.under C.drawing.visits (C.projection.above k) i =
    (C.projection.pos (i,C.projection.above k i)).val := by
  unfold Wir.under
  cases C.projection.above k i <;> rfl

theorem over_bound : Wir.over C.drawing.visits (C.projection.above k) i <
    Fintype.card C.Site * 2 := by rw [over_pos]; exact Fin.isLt _

theorem under_bound : Wir.under C.drawing.visits (C.projection.above k) i <
    Fintype.card C.Site * 2 := by rw [under_pos]; exact Fin.isLt _

theorem step_slot (b u : Bool) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Lanes.atStep (C.projection.atTime (i,b)) h u ∈
      C.projection.slot ((C.projection.pos (i,b)).val + (if u then 1 else 0)) := by
  rw [← C.projection.lookup (i,b)]
  cases u
  · exact C.projection.approach_left (C.projection.pos (i,b)).isLt
  · exact C.projection.approach_right (C.projection.pos (i,b)).isLt

theorem over_slot (u : Bool) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Lanes.atStep (Lanes.over C k i) h u ∈
      C.projection.slot (Wir.over C.drawing.visits (C.projection.above k) i +
        (if u then 1 else 0)) := by
  rw [over_pos]
  exact step_slot C i _ u

theorem under_slot (u : Bool) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Lanes.atStep (Lanes.under C k i) h u ∈
      C.projection.slot (Wir.under C.drawing.visits (C.projection.above k) i +
        (if u then 1 else 0)) := by
  rw [under_pos]
  exact step_slot C i _ u

end Knot.Stem.Trace
