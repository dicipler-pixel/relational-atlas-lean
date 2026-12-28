module
public import WExact
public import BuiltOrder
public import GenZero

@[expose] public section
noncomputable section
namespace Knot.Sheets.Lanes.Rails
open Knot.Geometry Knot.Winding Knot.Stem.Trace Knot.Wall Set
variable {C : ClassicalProjection} {k : C.KnotLift} (T : Rails C k) (r : C.Site)

/-- The map from free words to actual loops is onto and its kernel
is exactly the normal closure of the signed crossing words. -/
theorem exact_crossings :
    Function.Surjective (FreeGroup.lift T.gen) ∧
    (FreeGroup.lift T.gen).ker =
      Subgroup.normalClosure (Set.range (Wir.relator C.drawing (C.projection.above k) r)) := by
  let R := Set.range (Wir.relator C.drawing (C.projection.above k) r)
  have eval (g : FreeGroup C.Site) :
      FreeGroup.lift T.gen g = T.representation r (PresentedGroup.mk R g) := rfl
  constructor
  · intro y
    obtain ⟨a,ha⟩ := T.representation_surjective r y
    induction a using PresentedGroup.induction_on with
    | H w => exact ⟨w,(eval w).trans ha⟩
  · ext g
    rw [MonoidHom.mem_ker,eval,← map_one (T.representation r),
      (T.representation_bijective r).injective.eq_iff]
    exact PresentedGroup.mk_eq_one_iff

end Knot.Sheets.Lanes.Rails

namespace Knot.Geometry.ClassicalProjection
open Knot.Sheets Knot.Alex
variable (C : ClassicalProjection) (k : C.KnotLift)

/-- The earlier cyclic-cover statement, now with its geometric input constructed. -/
theorem geometric_order (r c : C.Site) (x : C.Complement k) :
    let f := degree C.drawing (C.projection.above k) r (C.wirtinger k r x)
    let T := system (routes C k x) f
    let a := anchor (routes C k x) f
    PathConnectedSpace (Total T) ∧
    ∃ hp : IsAddQuotientCoveringMap (down T) ℤ,
       (∀ g : C.PiOne k x, Cover.number hp a g = f g) ∧
       Nonempty (Path ((-1:ℤ) +ᵥ a) a) ∧
       ∀ q : Path ((-1:ℤ) +ᵥ a) a,
         Cyclic.Represents (Cover.counts a (-1) hp q)
           (Wir.alexander C.drawing (C.projection.above k) r c) :=
  Knot.Sheets.order C k r c (C.wirtinger k r x)

end Knot.Geometry.ClassicalProjection
