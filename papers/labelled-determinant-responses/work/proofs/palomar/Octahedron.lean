module
public import OctahedronCode
public import OctahedronBracket

@[expose] public section
namespace Octahedron

/-- The six-site octahedral response obeys the native laws at every start. -/
theorem presented : Knot.Response.Presented mat mag := by
  intro x
  exact ⟨valid x, bracket x⟩

/-- A presentation need not admit a diagonal completion. -/
theorem counterexample : Knot.Response.Presented mat mag ∧ ¬ ∃ p, Knot.Cut.Completion mat p := by
  refine ⟨presented, ?_⟩
  rintro ⟨p,hp⟩
  exact no_completion p hp

end Octahedron

#print axioms Octahedron.counterexample
