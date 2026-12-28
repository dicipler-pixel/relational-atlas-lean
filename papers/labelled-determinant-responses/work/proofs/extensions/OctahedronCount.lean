module
public import Octahedron
public import OctahedronRank
public import Corrected

/-!
# The corrected short count on the octahedral graph

The two input calculations concern adjacency alone. Presentation connects
the graph to the actual magnitude table, so all roots and all starts are
covered even when competing tables are drawn from other presentations.
-/

@[expose] public section
namespace Octahedron
open Knot

/-- Three uncorrected bits, one bit of correction, four tables at every start. -/
theorem actual_fibre :
    Count.cost mat = 3 ∧ Drift.delta mat = 1 ∧
    ∀ (r : Fin 6) (x : Fin 6 → Count.F),
      Nat.card (Protocol.fits r (Response.low mag x)) = 4 := by
  refine ⟨cost_eq, delta_one, fun r x => ?_⟩
  rw [Corrected.short_count presented, cost_eq, delta_one]
  rfl
end Octahedron
