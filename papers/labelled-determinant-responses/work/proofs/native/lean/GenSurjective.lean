module
public import GenRange
public import AttackPass

@[expose] public section
noncomputable section
namespace Knot.Sheets.Lanes.Rails
open Set Knot.Geometry Knot.Winding Knot.Stem.Trace Knot.Sheets.Relay

variable {C : ClassicalProjection} {k : C.KnotLift} (T : Rails C k)

/-- The vertical passage loops on both sides of the individual slots generate. -/
theorem loop_generators (H : Subgroup (C.PiOne k T.start))
    (test : ∀ j ≤ Fintype.card C.Site * 2, T.loop j ∈ H) : H = ⊤ :=
  T.by_loops (T.element_loop T.above_all) H test

/-- One based geometric meridian per Wirtinger arc generates the entire group.
The site argument selects the cut in the cyclic indexing. -/
theorem arc_generators (r : C.Site) : Subgroup.closure (Set.range T.gen) = ⊤ := by
  apply T.loop_generators
  intro j hj
  exact Subgroup.subset_closure ⟨_,T.gen_arc r j hj⟩

/-- The homomorphism defined by the actual geometric loops and their proved
crossing identities hits every based homotopy class. -/
theorem representation_surjective (r : C.Site) :
    Function.Surjective (T.representation r) :=
  T.onto_of_generating r (T.arc_generators r)

end Knot.Sheets.Lanes.Rails
