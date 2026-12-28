module
public import CrossSectors
public import Move.CWir

@[expose] public section
noncomputable section
open Set Metric Topology Filter unitInterval FundamentalGroup
namespace Knot.Sheets.Lanes
open Knot.Geometry Knot.Winding Knot.Geometry.Crossing

section
variable {X : Type} [TopologicalSpace X] {x y z w : X}

/-- From a shared stem descend by the first path and return by the second. -/
def circuit (P : Q x y) (a b : Q y z) : FundamentalGroup X x :=
  fromPath (P.trans (a.trans (b.symm.trans P.symm)))

theorem join_circuits (P : Q x y) (a b c : Q y z) :
    circuit P b c * circuit P a b = circuit P a c := by
  change fromPath ((P.trans (a.trans (b.symm.trans P.symm))).trans
    (P.trans (b.trans (c.symm.trans P.symm)))) = _
  unfold circuit
  apply congrArg fromPath
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc P.symm P,Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans,← Path.Homotopic.Quotient.trans_assoc b.symm b,
      Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

theorem cancel_tail (P : Q x y) (a b : Q y z) (c : Q z w) :
    circuit P (a.trans c) (b.trans c) = circuit P a b := by
  unfold circuit
  apply congrArg fromPath
  have flip : (b.trans c).symm = c.symm.trans b.symm := by
    obtain ⟨e,rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
    obtain ⟨f,rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm e f)
  simp only [flip,Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc c c.symm,
    Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]
end

variable {C : ClassicalProjection} {k : C.KnotLift} {i : C.Site}
variable {a b h : ℝ} {S : Levels C k a b}
namespace Square
variable (d : Square S h)

include d in
theorem clear (u v : Bool) : Clear C.f (corner C a b h u v) 0 1 := by
  simpa using (d.sideA u v).2 1 ⟨zero_lt_one,le_rfl⟩

def descent (u v : Bool) : Q S.hi.center S.lo.center :=
  let q := corner C a b h u v
  .mk ((walk S.hi S.mid q ⟨d.small u v,fun z _ => off (d.clear u v) z⟩).trans
       (walk S.mid S.lo q ⟨d.small u v,fun z _ => off (d.clear u v) z⟩))

def upperPath (v : Bool) : Q S.hi.center S.mid.center :=
  .mk (walk S.hi S.mid _ (d.ub v))

def lowerPath (u : Bool) : Q S.mid.center S.lo.center :=
  .mk (walk S.mid S.lo _ (d.oa u))

theorem split_descent (u v : Bool) :
    d.descent u v = (d.upperPath v).trans (d.lowerPath u) := by
  unfold descent upperPath lowerPath
  dsimp only
  rw [Path.Homotopic.Quotient.mk_trans,
    ray_move _ _ (d.ub v) (d.small u v) (d.sideB u v).2,
    ray_move _ _ (d.oa u) (d.small u v) (d.sideA u v).2]

variable {x : missing C k} (P : Q x S.hi.center)
/-- Descend on the positive transverse side of the overpass and return
on the negative side. The positive side is indexed by v = orient. -/
def upperLoop (u : Bool) : FundamentalGroup (missing C k) x :=
  circuit P (d.descent u (orient C a b)) (d.descent u (!(orient C a b)))

/-- On the underpass the positive side is indexed by u = !orient. -/
def lowerLoop (v : Bool) : FundamentalGroup (missing C k) x :=
  circuit P (d.descent (!(orient C a b)) v) (d.descent (orient C a b) v)

theorem upper_eq (u : Bool) : d.upperLoop P u =
    circuit P (d.upperPath (orient C a b)) (d.upperPath (!(orient C a b))) := by
  unfold upperLoop
  rw [split_descent,split_descent,cancel_tail]

theorem upper_same (u v : Bool) : d.upperLoop P u = d.upperLoop P v := by
  rw [upper_eq,upper_eq]

theorem conjugate :
    d.upperLoop P false * d.lowerLoop P (orient C a b) =
      d.lowerLoop P (!(orient C a b)) * d.upperLoop P false := by
  have t := d.upper_same P (orient C a b) (!(orient C a b))
  rw [d.upper_same P false (orient C a b),t]
  conv_lhs => rw [← t]
  unfold upperLoop lowerLoop
  rw [join_circuits,join_circuits]

/-- The precise order of the two underpass sides used by Alex.left and
Alex.right. False is the incoming visit, true the outgoing visit. -/
theorem crossing (p : Placed C k i a b) :
    d.upperLoop P false *
      (if orderBit C k i then d.lowerLoop P false else d.lowerLoop P true) =
      (if orderBit C k i then d.lowerLoop P true else d.lowerLoop P false) *
      d.upperLoop P false := by
  rw [p.geometry]
  have m := d.conjugate P
  cases e : orient C a b <;> rw [e] at m <;> exact m

end Square
end Knot.Sheets.Lanes
