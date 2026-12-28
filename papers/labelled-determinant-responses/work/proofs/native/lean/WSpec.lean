module
public import CrossPresentation
public import AttackGuard

@[expose] public section
noncomputable section
namespace Knot.Wall
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Lanes Knot.Sheets.Relay Knot.Stem.Trace Set Filter Topology

variable (C : ClassicalProjection) (k : C.KnotLift)
def foot (a : Clock) := (C.projection.spaceCurve k a).1
def level (a : Clock) := (C.projection.spaceCurve k a).2
def U (i : C.Site) : Clock := (over C k i : ℝ)
def D (i : C.Site) : Clock := (under C k i : ℝ)
def Above (x : C.Complement k) (a : Clock) : Prop :=
  foot C k a = x.val.1 ∧ x.val.2 < level C k a
def SoloAt (x : C.Complement k) (a : Clock) : Prop :=
  Above C k x a ∧ ∀ b, Above C k x b → b = a
def PairAt (x : C.Complement k) (i : C.Site) : Prop :=
  Above C k x (U C k i) ∧ Above C k x (D C k i) ∧
  ∀ b, Above C k x b → b = U C k i ∨ b = D C k i

structure Side where
  sign : Clock → Pt → Bool
  near : ∀ a : Clock, ∀ V ∈ 𝓝 a, ∀ᶠ y in 𝓝 (foot C k a),
    (∀ᶠ z in 𝓝 y, sign a z = sign a y) ∨ (∃ b ∈ V, foot C k b = y)
  agree : ∀ a : Clock, ∀ᶠ b in 𝓝 a,
    ∀ᶠ z in 𝓝 (foot C k b), sign a z = sign b z
  ray : ∀ (a : ℝ) (v : Pt), cross (deriv C.f a) v ≠ 0 →
    ∀ᶠ t in 𝓝[>] (0:ℝ), sign (a : Clock) (C.f a + t • v) = decide (0 < cross (deriv C.f a) v)
  transverse : ∀ a b : ℝ, C.f a = C.f b → cross (deriv C.f a) (deriv C.f b) ≠ 0 →
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      sign (a : Clock) (C.f (b+t)) = orient C a b ∧
      sign (a : Clock) (C.f (b-t)) = !(orient C a b)

abbrev GroupOf (r : C.Site) := Alex.Wirtinger C.drawing (C.projection.above k) r
abbrev symbol (r i : C.Site) := Alex.gen C.drawing (C.projection.above k) r i

structure Names (S : Side C k) (r : C.Site) where
  tag : Clock → GroupOf C k r
  slot : ∀ j : ℕ, j ≤ Fintype.card C.Site * 2 → ∀ t ∈ C.projection.slot j,
    tag (t : Clock) = symbol C k r (Wir.arc C.drawing.visits (C.projection.above k) r j)
  stable : ∀ a : Clock, (∀ i, a ≠ D C k i) → ∀ᶠ b in 𝓝 a, tag b = tag a
  upper : ∀ i, tag (U C k i) = symbol C k r (Alex.top C.drawing (C.projection.above k) r i)
  switch : ∀ i, ∀ᶠ b in 𝓝 (D C k i), b ≠ D C k i →
    tag b = if S.sign (U C k i) (foot C k b)
    then symbol C k r (Alex.left C.drawing (C.projection.above k) r i)
    else symbol C k r (Alex.right C.drawing (C.projection.above k) r i)

structure Vertical : Prop where
  casesAt : ∀ x : C.Complement k, OpenSky x ∨ (∃ a, SoloAt C k x a) ∨ (∃ i, PairAt C k x i)
  regular : ∀ x a, SoloAt C k x a → ∀ i, a ≠ D C k i
  aboveOver : ∀ i j, U C k i ≠ D C k j
  distinct : ∀ i, U C k i ≠ D C k i
  nearby : ∀ x : C.Complement k, ∀ V : Set Clock,
    (∀ a, Above C k x a → V ∈ 𝓝 a) → ∀ᶠ y in 𝓝 x, ∀ a, Above C k y a → a ∈ V
  pair_near : ∀ x : C.Complement k, ∀ᶠ y in 𝓝 x, ∀ i, PairAt C k y i → PairAt C k x i
  unique : ∀ x i j, PairAt C k x i → PairAt C k x j → i = j

end Knot.Wall
