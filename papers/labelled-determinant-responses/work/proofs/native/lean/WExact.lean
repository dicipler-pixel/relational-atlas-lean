module
public import WRead
public import GenSide
public import CrossNames
public import AttackVertical

@[expose] public section
noncomputable section
namespace Knot.Sheets.Lanes.Rails
open Knot.Geometry Knot.Winding Knot.Stem.Trace Knot.Wall Set
variable {C : ClassicalProjection} {k : C.KnotLift} (T : Rails C k) (r : C.Site)

/-- The covering, its local labels and the geometric meridians are constructed. -/
theorem left_inverse :
    ∃ f : FundamentalGroup (missing C k) T.start →* GroupOf C k r,
      Function.LeftInverse f (T.representation r) := by
  obtain ⟨S⟩ := sides C k
  obtain ⟨N⟩ := names C k S r
  let V := vertical C k
  let f := N.decode V T
  have h : f.comp (T.representation r) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    change f (T.representation r (symbol C k r i)) = symbol C k r i
    rw [symbol,T.representation_gen,gen]
    have e := N.read_loop V T _ (Nat.succ_le_of_lt (under_bound C k i))
    rw [Wir.arc_after] at e
    exact e
  exact ⟨f,fun g => DFunLike.congr_fun h g⟩

theorem representation_bijective : Function.Bijective (T.representation r) := by
  obtain ⟨_,e⟩ := T.left_inverse r
  exact ⟨e.injective,T.representation_surjective r⟩

def geometric : C.Presentation k r T.start := MulEquiv.ofBijective
  (T.representation r) (T.representation_bijective r)

theorem geometric_gen (i : C.Site) :
    T.geometric r (symbol C k r i) = T.gen i :=
  T.representation_gen r i

theorem geometric_circle (j : ℕ) (hj : j ≤ Fintype.card C.Site * 2)
    (p : Domain C) (hp : p.val.1 ∈ C.projection.slot j) :
    T.geometric r (symbol C k r (Wir.arc C.drawing.visits (C.projection.above k) r j)) =
    (element T.above_all p)⁻¹ := by
  rw [T.geometric_gen,T.gen_arc r j hj,T.element_loop T.above_all j hj p hp]
  exact (inv_inv (T.loop j)).symm

end Knot.Sheets.Lanes.Rails

namespace Knot.Geometry.ClassicalProjection
open Knot.Sheets Knot.Sheets.Lanes Knot.Wall
variable (C : ClassicalProjection) (k : C.KnotLift)

/-- Based Wirtinger for every compatible lift of a classical projection with a site. -/
def wirtinger (r : C.Site) (x : C.Complement k) : C.Presentation k r x :=
  let T := Classical.choice (rails C k)
  let _ : PathConnectedSpace (C.Complement k) := complement_paths C k
  (T.geometric r).trans (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (show C.Complement k from T.start) x))

theorem geometric_wirtinger (r : C.Site) (x : C.Complement k) :
    Nonempty (C.Presentation k r x) := ⟨C.wirtinger k r x⟩

end Knot.Geometry.ClassicalProjection
