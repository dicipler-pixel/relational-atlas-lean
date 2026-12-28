module

public import Move.Reciprocal
public import Move.CComplement

@[expose] public section


/-! A complement-only test from its fundamental group. The shift comes
from a based loop. No matrix or drawing occurs in the definition. When a
Wirtinger group isomorphism is supplied, the diagram polynomial is proved
to be the unique order up to units. -/
noncomputable section
namespace Knot.Alex
open Cyclic Polynomial

variable {G : Type} [Group G]
def profile (m : G) : Profile := fun _ T => Nat.card (Probe (scale T) m)

def IsOrder (m : G) (P : ℤ[X]) : Prop := Represents (profile m) P

theorem intrinsic {m : G} {P Q : ℤ[X]} (a : IsOrder m P) (b : IsOrder m Q) :
    Same P Q := Cyclic.unique a b

variable {H : Type} [Group H]
theorem mapped (e : G ≃* H) (m : G) (n : H) (h : Abelianization.of (e m) = Abelianization.of n) :
    profile m = profile n := by
  funext l T
  exact Nat.card_congr (transfer e (scale T) h)

theorem from_group {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Drawing ι) (v : ι → Bool) (r c : ι) (p : Wirtinger g v r ≃* G) :
    IsOrder (meridian g v r p c) (Wir.alexander g v r c) := by
  have eq : profile (meridian g v r p c) = Palette.profile g v := by
    funext l T
    exact Nat.card_congr ((scalarPresent g v r p c T).trans (Palette.colored T g v r c))
  rw [IsOrder,eq]
  exact Palette.realize g v (.inr ⟨r,c,rfl⟩)

theorem unmarked {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (g : Drawing ι) (v : ι → Bool) (r c : ι) (p : Wirtinger g v r ≃* G)
    (g' : Drawing κ) (v' : κ → Bool) (r' c' : κ) (q : Wirtinger g' v' r' ≃* H)
    (e : G ≃* H) :
    Same (Wir.alexander g v r c) (Wir.alexander g' v' r' c') ∨
    Same (Wir.alexander g v r c) (Wir.alexander g' v' r' c').reverse := by
  have a := Palette.realize g v (.inr ⟨r,c,rfl⟩)
  rcases comparison g v r c p g' v' r' c' q e with h|h
  · have b : Palette.profile g v = Palette.profile g' v' := by
      funext l T
      exact Nat.card_congr (((Palette.colored T g v r c).symm.trans
        (h _ T).some).trans (Palette.colored T g' v' r' c'))
    rw [b] at a
    exact .inl (Cyclic.unique a (Palette.realize g' v' (.inr ⟨r',c',rfl⟩)))
  · have b : Palette.profile g v = fun l (T : (ZMod l)ˣ) => Palette.profile g' v' l T⁻¹ := by
      funext l T
      exact Nat.card_congr (((Palette.colored T g v r c).symm.trans
        (h _ T).some).trans (Palette.colored T⁻¹ g' v' r' c'))
    rw [b] at a
    exact .inr (Cyclic.trans (Cyclic.unique a (Palette.back_represents g' v' r' c'))
      ⟨_,_,.inl (Palette.back_det g' v' r' c')⟩)

end Knot.Alex

namespace Knot.Geometry.ClassicalProjection
open Knot.Alex Cyclic Polynomial
variable (C : ClassicalProjection) (k : C.KnotLift)
variable {x : C.Complement k}

theorem order_from_complement (r c : C.Site) (p : C.Presentation k r x) :
    IsOrder (meridian _ _ _ p c) (Wir.alexander C.drawing (C.projection.above k) r c) :=
  from_group _ _ _ _ p

theorem homeomorphic (D : ClassicalProjection) (l : D.KnotLift) {y : D.Complement l}
    (r c : C.Site) (a b : D.Site)
    (p : C.Presentation k r x) (q : D.Presentation l a y)
    (u : C.Complement k ≃ₜ D.Complement l) (hu : u x = y) :
    let P := Wir.alexander C.drawing (C.projection.above k) r c
    let Q := Wir.alexander D.drawing (D.projection.above l) a b
    Same P Q ∨ Same P Q.reverse :=
  unmarked _ _ _ c p _ _ _ b q (piIso u hu)

theorem observed (r c : C.Site) (p : C.Presentation k r x)
    (P : ℤ[X]) (h : IsOrder (meridian _ _ _ p c) P) :
    (eval (-1) P).natAbs = C.table k ∅ := by
  have u := at_minus_one (intrinsic h (C.order_from_complement k r c p))
  have b := (C.determinants k ∅ r c).2.1
  have d : C.state k ∅ = C.projection.above k := by funext i; simp [state]
  rw [d] at b
  exact u.trans b.symm
end Knot.Geometry.ClassicalProjection
