module
public import Travel
public import Meridian
public import ReadRatio
public import Move.CComplement

@[expose] public section
noncomputable section
open Set FundamentalGroup Topology
namespace Knot.Sheets
open Knot.Geometry Knot.Alex

variable {X : Type} [TopologicalSpace X] {b : X}
variable (P : ∀ x, Q b x) (d : FundamentalGroup X b →* Multiplicative ℤ)

def anchor : Total (system P d) := ⟨b,0⟩

theorem loop_degree (p : Path b b) :
    (system P d).w p = (d (fromPath (.mk p))).toAdd := by
  have e : closed P (.mk p) = (fromPath (P b))⁻¹ *
      (fromPath (.mk p) * fromPath (P b)) := by
    unfold closed
    rw [← Path.Homotopic.Quotient.trans_assoc]
    rfl
  change (d (closed P (.mk p))).toAdd = _
  rw [e,map_mul d,map_inv d,map_mul d,mul_comm (d (fromPath (.mk p))),inv_mul_cancel_left]

def paths [PathConnectedSpace X] (b x : X) : Q b x :=
  .mk (PathConnectedSpace.somePath b x)

variable (C : ClassicalProjection) (k : C.KnotLift)
variable {x : C.Complement k}

def routes (x : C.Complement k) : ∀ y, Q x y :=
  let _ : PathConnectedSpace (C.Complement k) := complement_paths C k
  paths x


theorem degree_cover (f : C.PiOne k x →* Multiplicative ℤ)
    (sur : Function.Surjective f) :
    let T := system (routes C k x) f
    IsAddQuotientCoveringMap (down T) ℤ ∧ PathConnectedSpace (Total T) ∧
      ∀ p : Path x x, T.w p = (f (fromPath (.mk p))).toAdd := by
  let _ : LocallyPathConnectedSpace (C.Complement k) := complement_lpc C k
  obtain ⟨h,c⟩ := build (routes C k x) f (complement_local C k) sur
  exact ⟨h,c,loop_degree _ _⟩

theorem wirtinger_cover (r c : C.Site) (p : C.Presentation k r x) :
    let f := degree C.drawing (C.projection.above k) r p
    let T := system (routes C k x) f
    IsAddQuotientCoveringMap (down T) ℤ ∧ PathConnectedSpace (Total T) ∧
      ∀ loop : Path x x, T.w loop = (f (fromPath (.mk loop))).toAdd := by
  exact degree_cover C k _ (degree_onto _ _ _ p c)

end Knot.Sheets
