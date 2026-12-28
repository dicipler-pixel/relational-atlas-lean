module

public import Move.CHomeo
public import Knot.Classical

@[expose] public section

/-! Alexander data on the actual complement. This part is unconditional
for any regular diagram and any continuous compatible lift. Identifying
the module by a diagram matrix uses the explicitly named Presentation
hypothesis, the geometric Wirtinger theorem. -/
noncomputable section
namespace Knot.Geometry.ClassicalProjection
open Knot.Alex Winding
variable (C : ClassicalProjection) (k : C.KnotLift)

abbrev Complement := {x : Pt × ℝ // x ∉ Set.range (C.projection.spaceCurve k)}

abbrev PiOne (x : C.Complement k) := FundamentalGroup (C.Complement k) x

abbrev AlexanderGroup (x : C.Complement k) := Derived (C.PiOne k x)

def AlexanderShift (x : C.Complement k) (m : C.PiOne k x) :
    C.AlexanderGroup k x ≃* C.AlexanderGroup k x := shift m

abbrev Presentation (r : C.Site) (x : C.Complement k) :=
  Wirtinger C.drawing (C.projection.above k) r ≃* C.PiOne k x

def baseChange {x y : C.Complement k} (w : Path x y) :
    C.AlexanderGroup k x ≃* C.AlexanderGroup k y :=
  induced (FundamentalGroup.fundamentalGroupMulEquivOfPath w)

theorem base_shift {x y : C.Complement k} (w : Path x y)
    (m : C.PiOne k x) (z : C.AlexanderGroup k x) :
    C.baseChange k w (C.AlexanderShift k x m z) =
    C.AlexanderShift k y (FundamentalGroup.fundamentalGroupMulEquivOfPath w m)
      (C.baseChange k w z) :=
  natural _ _ _

variable (D : ClassicalProjection) (l : D.KnotLift)
variable (E : (Pt × ℝ) ≃ₜ (Pt × ℝ))
variable (h : E '' Set.range (C.projection.spaceCurve k) = Set.range (D.projection.spaceCurve l))

def complementIso (h : E '' Set.range (C.projection.spaceCurve k) =
    Set.range (D.projection.spaceCurve l)) : C.Complement k ≃ₜ D.Complement l :=
  E.subtype (fun x => by
    rw [← h]
    exact not_congr (E.injective.mem_set_image.symm))

/-- The action is natural under an ambient homeomorphism carrying the
whole embedded image onto the other one. This requires no presentation. -/
theorem complement_natural (h : E '' Set.range (C.projection.spaceCurve k) =
    Set.range (D.projection.spaceCurve l)) (x : C.Complement k) :
    let y := C.complementIso k D l E h x
    ∃ (a : C.PiOne k x ≃* D.PiOne l y) (b : C.AlexanderGroup k x ≃* D.AlexanderGroup l y),
      ∀ m z, b (C.AlexanderShift k x m z) = D.AlexanderShift l y (a m) (b z) :=
  ⟨piIso (C.complementIso k D l E h) rfl,induced _,fun m z => natural _ m z⟩

variable {x : C.Complement k} {y : D.Complement l}

theorem pi_cyclic (r c : C.Site) (p : C.Presentation k r x) :
    Nonempty (Abelianization (C.PiOne k x) ≃* Multiplicative ℤ) :=
  ⟨cyclic _ _ _ p c⟩

def complement_presentation (r c : C.Site) (p : C.Presentation k r x)
    {M : Type} [AddCommGroup M] (s : M ≃+ M) :
    Probe s (meridian _ _ _ p c) ≃ Valid C.drawing (C.projection.above k) r c s :=
  present _ _ _ p s c

def complement_scalars (r c : C.Site) (p : C.Presentation k r x)
    {R : Type} [CommRing R] (T : Rˣ) :
    Probe (scale T) (meridian _ _ _ p c) ≃ Solutions C.drawing (C.projection.above k) r c T :=
  scalarPresent _ _ _ p c T

theorem compare_complements (r c : C.Site) (r' c' : D.Site)
    (p : C.Presentation k r x) (q : D.Presentation l r' y)
    (u : C.Complement k ≃ₜ D.Complement l) (hu : u x = y) :
    (∀ (R : Type) [CommRing R] (T : Rˣ), Nonempty
      (Solutions C.drawing (C.projection.above k) r c T ≃
        Solutions D.drawing (D.projection.above l) r' c' T)) ∨
    (∀ (R : Type) [CommRing R] (T : Rˣ), Nonempty
      (Solutions C.drawing (C.projection.above k) r c T ≃
        Solutions D.drawing (D.projection.above l) r' c' T⁻¹)) :=
  comparison _ _ _ c p _ _ _ c' q (piIso u hu)

end Knot.Geometry.ClassicalProjection
