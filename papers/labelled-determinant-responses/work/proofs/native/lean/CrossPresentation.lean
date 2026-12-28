module
public import CrossSlot
public import AttackGlue

@[expose] public section
noncomputable section
open Set Metric Topology Filter FundamentalGroup
namespace Knot.Sheets.Lanes.Rails
open Knot.Geometry Knot.Winding Knot.Stem.Trace
variable {C : ClassicalProjection} {k : C.KnotLift} (T : Rails C k)

/-- One oriented geometric meridian per Wirtinger arc, based at the same point
above the entire knot. Each descends in the positive-side region of the outgoing
slot and returns through the negative-side region. -/
def gen (i : C.Site) : FundamentalGroup (missing C k) T.start :=
  T.loop (Wir.under C.drawing.visits (C.projection.above k) i + 1)

variable (r : C.Site)

theorem gen_arc (j : ℕ) (hj : j ≤ Fintype.card C.Site * 2) :
    T.gen (Wir.arc C.drawing.visits (C.projection.above k) r j) = T.loop j :=
  glued T.loop C k r T.loop_seam (fun i => (T.slot_laws i).1) j hj

/-- Every crossing relator vanishes in the actual fundamental group. -/
theorem relations (i : C.Site) :
    T.gen (Alex.top C.drawing (C.projection.above k) r i) *
    T.gen (Alex.left C.drawing (C.projection.above k) r i) =
    T.gen (Alex.right C.drawing (C.projection.above k) r i) *
    T.gen (Alex.top C.drawing (C.projection.above k) r i) := by
  unfold Alex.top Alex.left Alex.right Wir.upper Wir.incoming
  rw [apply_ite T.gen,apply_ite T.gen,T.gen_arc r _ (over_bound C k i).le,
    T.gen_arc r _ (under_bound C k i).le]
  exact (T.slot_laws i).2

def representation : Alex.Wirtinger C.drawing (C.projection.above k) r →*
    FundamentalGroup (missing C k) T.start :=
  Alex.lift C.drawing (C.projection.above k) r T.gen (T.relations r)

theorem representation_gen (i : C.Site) :
    T.representation r (Alex.gen C.drawing (C.projection.above k) r i) = T.gen i :=
  Alex.lift_apply _ _ _ _ _ _

theorem representation_arc (j : ℕ) (hj : j ≤ Fintype.card C.Site * 2) :
    T.representation r (Alex.gen C.drawing (C.projection.above k) r
      (Wir.arc C.drawing.visits (C.projection.above k) r j)) = T.loop j := by
  rw [representation_gen,T.gen_arc r j hj]

end Knot.Sheets.Lanes.Rails
