module
public import GenZeroBase
public import WZeroMap

@[expose] public section
noncomputable section
namespace Knot.Sheets.Lanes.Rails
open Knot.Geometry
variable {C : ClassicalProjection} {k : C.KnotLift} (T : Rails C k)

/-- In a crossing-free drawing, the isomorphism takes one additive turn
to the oriented geometric passage of the unique slot. -/
theorem empty_equiv (h : IsEmpty C.Site) :
    ∃ e : Multiplicative ℤ ≃* FundamentalGroup (missing C k) T.start,
      e (Multiplicative.ofAdd (1:ℤ)) = T.loop 0 :=
  T.empty_of_read h (T.single_read h)

end Knot.Sheets.Lanes.Rails

namespace Knot.Geometry.ClassicalProjection
open Knot.Sheets Knot.Sheets.Lanes

/-- The crossing-free Wirtinger group has a single generator and no
crossing relations, at every basepoint of the actual complement. -/
theorem empty_wirtinger (C : ClassicalProjection) (k : C.KnotLift)
    (h : IsEmpty C.Site) (x : C.Complement k) :
    Nonempty (Multiplicative ℤ ≃* C.PiOne k x) := by
  obtain ⟨T⟩ := rails C k
  obtain ⟨e,_⟩ := T.empty_equiv h
  let _ : PathConnectedSpace (C.Complement k) := complement_paths C k
  exact ⟨e.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (show C.Complement k from T.start) x))⟩

end Knot.Geometry.ClassicalProjection
