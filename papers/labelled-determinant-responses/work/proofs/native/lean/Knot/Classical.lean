module

public import Knot.RegularDrawing
public import Knot.SpaceCurve
public import Knot.ColorBridge
public import Knot.IndexRoot
public import Knot.WirDerivative
public import Knot.Turns

@[expose] public section


/-!
# Main entry point

A one-periodic regular C¹ projection with only transverse double points
and a seam away from crossings. A lift contributes a continuous height.
No crossing list, order, face count, planarity, algebraic law, local test
segments or auxiliary paths are inputs. Theorems use the usual explicit
diagram matrices. No claim of isotopy classification is involved.
-/
noncomputable section
namespace Knot.Geometry
open Winding Set Topology
open scoped Plane

structure ClassicalProjection where
  f : ℝ → Pt
  period : Function.Periodic f 1
  smooth : ContDiff ℝ 1 f
  regular : ∀ t, deriv f t ≠ 0
  seam : ∀ t ∈ Ioo (0:ℝ) 1, f t ≠ f 0
  double : ∀ a ∈ Ioo (0:ℝ) 1, ∀ b ∈ Ioo (0:ℝ) 1, ∀ c ∈ Ioo (0:ℝ) 1,
    a ≠ b → a ≠ c → f a = f b → f a = f c → b = c
  transverse : ∀ q ∈ events f, cross (deriv f q.1) (deriv f q.2) ≠ 0

namespace ClassicalProjection
variable (C : ClassicalProjection)

def projection := Projection.ofRegular C.f (deriv C.f) C.period C.smooth.continuous
  C.seam C.double C.regular (fun _ => C.smooth.hasStrictDerivAt one_ne_zero) C.transverse

theorem derivative_periodic : Function.Periodic (deriv C.f) 1 := by
  intro t
  have h := HasDerivAt.comp_add_const t 1
    ((C.smooth.hasStrictDerivAt (x:=t+1) one_ne_zero).hasDerivAt)
  rw [show (fun x => C.f (x+1)) = C.f from funext C.period] at h
  exact h.deriv.symm

theorem data : Projection.RegularData C.projection (deriv C.f) :=
  ⟨C.smooth.continuous_deriv le_rfl,C.regular,fun _ => C.smooth.hasStrictDerivAt one_ne_zero,
    C.period,C.derivative_periodic,fun i => C.transverse _ i.property⟩

abbrev Site := C.projection.Site
abbrev KnotLift := C.projection.Lift

def drawing : Drawing C.Site := Projection.toDrawing C.data

theorem spherical :
    Regions.faces C.projection.visits (C.projection.orderAt (deriv C.f)) =
      Fintype.card C.Site + 2 := Projection.regular_sphere C.data

variable (k : C.KnotLift)
def state (s : Finset C.Site) (i : C.Site) : Bool := C.projection.above k i ^^ decide (i ∈ s)
def table := C.drawing.table (C.projection.above k)
def low := C.drawing.bits (C.projection.above k)

theorem physical (s : Finset C.Site) :
    ∃ j : C.KnotLift, IsClosedEmbedding (C.projection.spaceCurve j) ∧
      (∀ t ∈ Icc (0:ℝ) 1, C.projection.spaceCurve j t = (C.f t,j.height t)) ∧
      C.projection.above j = C.state k s ∧ C.drawing.determinant (C.projection.above j) =
        C.table k s := by
  obtain ⟨j,h,e,u⟩ := C.projection.switch_embedded k s
  have a : C.projection.above j = C.state k s := funext u
  exact ⟨j,h,e,a,by rw [a]; rfl⟩

theorem determinants (s : Finset C.Site) (r c : C.Site) :
    let v := C.state k s
    C.table k s = (Wir.fox C.projection.visits v r c).det.natAbs ∧
    C.table k s = (Polynomial.eval (-1 : ℤ) (Wir.alexander C.drawing v r c)).natAbs ∧
    C.table k s = (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
      (Wir.jacobian C.drawing v r c).det).natAbs := by
  have q := Dehn.three C.drawing (C.state k s) r c
  exact ⟨q.1,q.2,by rw [Wir.jacobian_specialize]; exact q.1⟩

theorem all_cofactors (s : Finset C.Site) (r c : C.Site)
    (shade : ℕ × Bool → Count.F) (hc : Regions.Coloring C.drawing.visits C.drawing.turn shade)
    (hs : ∀ u, shade (u,true) ≠ shade (u,false)) (a b : Index.FaceOf C.drawing shade) :
    let v := C.state k s
    (Index.goeritzMinor C.drawing shade v a b).det.natAbs =
      (Wir.fox C.projection.visits v r c).det.natAbs ∧
    (Wir.fox C.projection.visits v r c).det.natAbs =
      (Polynomial.eval (-1 : ℤ) (Wir.alexander C.drawing v r c)).natAbs := by
  have h := C.determinants k s r c
  exact ⟨(Index.any_root C.drawing shade hc hs (C.state k s) a b).trans h.1,h.1.symm.trans h.2.1⟩

theorem reconstruction (r : C.Site) :
    Decoder.decode r (Decoder.restrict r (Bracket.code ∘ C.table k)) = C.table k :=
  C.drawing.reconstruction (C.projection.above k) r

/-- The observation can use Alexander cofactors while the answer is a
Goeritz table, including the entries switching the omitted crossing. -/
theorem from_alexander (r a b : C.Site) :
    Decoder.decode r (Decoder.restrict r (Bracket.code ∘ fun s =>
      (Polynomial.eval (-1 : ℤ) (Wir.alexander C.drawing (C.state k s) a b)).natAbs)) =
      C.table k := by
  have e := funext fun s => (C.determinants k s a b).2.1
  exact (congrArg (fun t => Decoder.decode r (Decoder.restrict r (Bracket.code ∘ t))) e.symm).trans
    (C.reconstruction k r)

/-- Candidate answers on this fixed projection, allowing different
embedded lifts, subject to the same short low-bit observations. -/
def answers (r : C.Site) : Set (Finset C.Site → ℕ) :=
  {t | ∃ j : C.KnotLift, IsClosedEmbedding (C.projection.spaceCurve j) ∧
    Short.agree r (C.low j) (C.low k) ∧ C.table j = t}

theorem candidates (r : C.Site) :
    C.answers k r = Drawing.possible r (C.low k) := by
  ext t
  constructor
  · rintro ⟨j,_,h,e⟩
    exact ⟨C.drawing,C.projection.above j,h,e⟩
  · unfold low
    rw [C.drawing.possible_eq,Protocol.fits_eq C.drawing.presented,
      Universal.compatible_eq C.drawing.presented]
    rintro ⟨y,h,rfl⟩
    obtain ⟨j,eq,_,_,emb,_⟩ := C.projection.realize_embedded (C.drawing.over y)
    refine ⟨j,emb,?_,?_⟩
    · unfold low
      rw [eq,C.drawing.bits_eq,C.drawing.bits_eq,C.drawing.signs_over,h]
      exact fun _ _ _ => rfl
    · unfold table
      rw [eq,C.drawing.table_eq,C.drawing.signs_over]

theorem count (r : C.Site) :
    Nat.card (C.answers k r) = 2 ^ (Fintype.card C.Site - Count.rho C.drawing.A -
      Nat.card (Components.Component C.drawing.A)) := by
  rw [C.candidates]
  exact C.drawing.count _ r

theorem upper (r : C.Site) :
    Nat.card (C.answers k r) ≤ 2 ^ (Fintype.card C.Site - 3) := by
  rw [C.candidates]
  exact C.drawing.upper _ r

theorem minimum (r : C.Site) (l : ℕ) :
    Nonempty (↥(C.answers k r) ↪ (Fin l → Count.F)) ↔
    Fintype.card C.Site - Count.rho C.drawing.A -
      Nat.card (Components.Component C.drawing.A) ≤ l := by
  rw [C.candidates]
  exact C.drawing.minimum _ r l

end ClassicalProjection
end Knot.Geometry
