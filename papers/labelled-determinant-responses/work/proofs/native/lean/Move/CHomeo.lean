module

public import Move.COrient
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

@[expose] public section


/-! The induced maps of a homeomorphism and its inverse are inverse
even with explicit endpoints, as seen on actual homotopy classes. -/
noncomputable section
namespace Knot.Alex
open FundamentalGroup
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev continuousMap (e : X ≃ₜ Y) : C(X,Y) := ⟨e,e.continuous⟩

theorem undo (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) (k : e.symm y = x)
    (p : FundamentalGroup X x) :
    mapOfEq (continuousMap e.symm) k (mapOfEq (continuousMap e) h p) = p := by
  rw [mapOfEq_apply,mapOfEq_apply]
  change fromPath (((p.toPath.map (continuousMap e)).cast h.symm h.symm).map
    (continuousMap e.symm) |>.cast k.symm k.symm) = fromPath p.toPath
  apply congrArg fromPath
  generalize p.toPath = w
  induction w using Path.Homotopic.Quotient.ind with
  | mk a =>
    change Path.Homotopic.Quotient.mk
      ((((a.map e.continuous).cast h.symm h.symm).map e.symm.continuous).cast k.symm k.symm) =
      Path.Homotopic.Quotient.mk a
    apply congrArg
    apply Path.ext
    funext t
    exact e.symm_apply_apply (a t)

def piIso (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    FundamentalGroup X x ≃* FundamentalGroup Y y where
  toFun := mapOfEq (continuousMap e) h
  invFun := mapOfEq (continuousMap e.symm) (e.symm_apply_eq.mpr h.symm)
  left_inv := undo e h _
  right_inv := undo e.symm _ h
  map_mul' _ _ := map_mul _ _ _

def moduleIso (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    Derived (FundamentalGroup X x) ≃* Derived (FundamentalGroup Y y) :=
  induced (piIso e h)

theorem moduleIso_shift (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y)
    (m : FundamentalGroup X x) (z : Derived (FundamentalGroup X x)) :
    moduleIso e h (shift m z) = shift (piIso e h m) (moduleIso e h z) :=
  natural (piIso e h) m z

end Knot.Alex
