module
public import GenSideD

@[expose] public section
noncomputable section
namespace Knot.Wall
open Knot.Geometry

/-- The local sign is chosen on a chart of the oriented parameter circle.
At self-intersections the two oriented branches retain their own signs. -/
theorem sides (C : ClassicalProjection) (k : C.KnotLift) : Nonempty (Side C k) :=
  ⟨⟨Germ.side C k,Germ.near C k,Germ.agree C k,Germ.ray C k,Germ.transverse C k⟩⟩

end Knot.Wall
