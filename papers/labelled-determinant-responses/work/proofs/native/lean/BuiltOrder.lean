module
public import Construct
public import Move.CCoverOrder

@[expose] public section
noncomputable section
open Set FundamentalGroup Topology
namespace Knot.Sheets
open Knot.Geometry Knot.Alex

variable {X : Type} [TopologicalSpace X] {b : X}
variable (P : ∀ x, Q b x) (d : FundamentalGroup X b →* Multiplicative ℤ)

/-- The integer attached to a loop is actually the displacement measured
by monodromy on the space just built. This also fixes the sign of the deck step. -/
theorem monodromy (hp : IsAddQuotientCoveringMap (down (system P d)) ℤ)
    (g : FundamentalGroup X b) :
    Cover.number hp (anchor P d) g = d g := by
  obtain ⟨p,e⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  have e' : fromPath (.mk p) = g := congrArg fromPath e
  rw [← e']
  let a := anchor P d
  let u : down (system P d) ⁻¹' {b} := ⟨a,rfl⟩
  have w : hp.fundamentalGroupToMulOpposite u (fromPath (.mk p)) =
      MulOpposite.op (d (fromPath (.mk p))) := by
    apply hp.fundamentalGroupToMulOpposite_apply_mk_eq
      (γ:=p) (Γ:=(lifted P d p 0).toContinuousMap)
    · rfl
    · exact (lifted P d p 0).source
    · change lifted P d p 0 1 = Total.mk b ((d (fromPath (.mk p))).toAdd + 0)
      rw [Path.target,zero_add,add_zero,loop_degree]
  exact congrArg MulOpposite.unop w

variable (C : ClassicalProjection) (k : C.KnotLift)
variable {x : C.Complement k}

theorem build_from_degree (f : C.PiOne k x →* Multiplicative ℤ)
    (sur : Function.Surjective f) :
    let T := system (routes C k x) f
    PathConnectedSpace (Total T) ∧
    ∃ hp : IsAddQuotientCoveringMap (down T) ℤ,
      ∀ g : C.PiOne k x, Cover.number hp (anchor (routes C k x) f) g = f g := by
  let _ : LocallyPathConnectedSpace (C.Complement k) := complement_lpc C k
  obtain ⟨h,c⟩ := build (routes C k x) f (complement_local C k) sur
  exact ⟨c,h,monodromy _ _ h⟩

/-- No covering map, monodromy orientation, chosen lift of a generator or
connectedness assumption is supplied by the caller. The geometric identification
of the diagram group with the complement group is still required. -/
theorem order (r c : C.Site) (p : C.Presentation k r x) :
    let f := degree C.drawing (C.projection.above k) r p
    let T := system (routes C k x) f
    let a := anchor (routes C k x) f
    PathConnectedSpace (Total T) ∧
    ∃ hp : IsAddQuotientCoveringMap (down T) ℤ,
       (∀ g : C.PiOne k x, Cover.number hp a g = f g) ∧
       Nonempty (Path ((-1:ℤ) +ᵥ a) a) ∧
       ∀ q : Path ((-1:ℤ) +ᵥ a) a,
         Cyclic.Represents (Cover.counts a (-1) hp q)
           (Wir.alexander C.drawing (C.projection.above k) r c) := by
  let f := degree C.drawing (C.projection.above k) r p
  let a := anchor (routes C k x) f
  obtain ⟨conn,hp,h⟩ := build_from_degree C k f (degree_onto _ _ _ p c)
  let _ : PathConnectedSpace (Total (system (routes C k x) f)) := conn
  refine ⟨conn,hp,h,PathConnectedSpace.joined _ _,?_⟩
  intro q
  let m := meridian C.drawing (C.projection.above k) r p c
  have pos : Cover.number hp a m = Multiplicative.ofAdd (-(-1:ℤ)) := by
    rw [h m,neg_neg]
    exact degree_one _ _ _ p c
  rw [Cover.same_counts hp a (-1) q (cyclic _ _ _ p c) m pos]
  exact C.order_from_complement k r c p

end Knot.Sheets
