module

public import Knot.Split
public import Knot.Regions

@[expose] public section


/-! Reverse the corner identifications on a fixed color. -/
noncomputable section
namespace Knot.Split
open Count Conway Regions
variable {ι : Type} (p : Visits ι) (o : ι → Bool) (c : ℕ × Bool → F)
variable (hc : Coloring p o c) (hs : ∀ k, c (k,true) ≠ c (k,false))

include hc hs in
theorem project_link (z : F) {a b} (e : Link p o a b) (h : c a = z) :
    Arcs.Link p (diag p o c z) a.1 b.1 := by
  cases e with
  | gap k t e => exact .gap k e
  | close k t e => exact .close k e
  | nw i =>
    have r := Arcs.Link.first (p := p) (d := diag p o c z) i
    simp only [diag,h,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false] at r
    exact r
  | se i =>
    have g := (corners p o c hc hs i).2.2.2.symm.trans h
    have r := Arcs.Link.second (p := p) (d := diag p o c z) i
    simp only [diag,g,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false] at r
    exact r
  | sw i =>
    have g : c (p.left i,o i) ≠ z := (opposite c hs _ _).symm.trans_eq h
    have r := Arcs.Link.first (p := p) (d := diag p o c z) i
    simp only [diag,decide_eq_true_eq,ite_eq_left g] at r
    exact r
  | ne i =>
    have g := (corners p o c hc hs i).2.2.1.symm.trans h
    have q : c (p.left i,o i) ≠ z := (opposite c hs _ _).symm.trans_eq g
    have r := Arcs.Link.second (p := p) (d := diag p o c z) i
    simp only [diag,decide_eq_true_eq,ite_eq_left q] at r
    exact r

include hc hs in
theorem project_path (z : F) {a b} (e : (connected p o).r a b) (h : c a = z) :
    (Arcs.connected p (diag p o c z)).r a.1 b.1 := by
  change Relation.EqvGen (Link p o) a b at e
  change Relation.EqvGen (Arcs.Link p (diag p o c z)) a.1 b.1
  induction e with
  | rel _ _ e => exact .rel _ _ (project_link p o c hc hs z e h)
  | refl => exact .refl _
  | symm a b e ih => exact .symm _ _ (ih ((transfer p o hc _ _ e).trans h))
  | trans a b t e _ ih jh =>
    exact .trans _ _ _ (ih h) (jh ((transfer p o hc _ _ e).symm.trans h))

def shade : Face p o → F := Quotient.lift c (transfer p o hc)
include hc hs in
theorem shade_embed (z : F) (v : Arcs.Component p (diag p o c z)) :
    shade p o c hc (embed p o c hc hs z v) = z := by
  refine Quotient.inductionOn v (fun k => ?_)
  exact (pick c hs z k _).mp rfl

include hc hs in
theorem inj (z : F) : Function.Injective (embed p o c hc hs z) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro k l e
  apply Quotient.sound
  have q : (connected p o).r (k,side c z k) (l,side c z l) := Quotient.exact e
  exact project_path p o c hc hs z q ((pick c hs z k _).mp rfl)

def union : Arcs.Component p (diag p o c 0) ⊕ Arcs.Component p (diag p o c 1) → Face p o :=
  Sum.elim (embed p o c hc hs 0) (embed p o c hc hs 1)

include hc hs in
theorem bijective : Function.Bijective (union p o c hc hs) := by
  constructor
  · rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (inj p o c hc hs 0 e)
    · exact False.elim (zero_ne_one ((shade_embed p o c hc hs 0 a).symm.trans
        ((congrArg (shade p o c hc) e).trans (shade_embed p o c hc hs 1 b))))
    · exact False.elim (one_ne_zero ((shade_embed p o c hc hs 1 a).symm.trans
        ((congrArg (shade p o c hc) e).trans (shade_embed p o c hc hs 0 b))))
    · exact congrArg Sum.inr (inj p o c hc hs 1 e)
  · intro f
    refine Quotient.inductionOn f ?_
    rintro ⟨k,b⟩
    rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) (c (k,b)) with e|e
    · refine ⟨.inl (Quotient.mk _ k),?_⟩
      exact congrArg (fun t => Quotient.mk (connected p o) (k,t)) ((pick c hs _ _ _).mpr e)
    · refine ⟨.inr (Quotient.mk _ k),?_⟩
      exact congrArg (fun t => Quotient.mk (connected p o) (k,t)) ((pick c hs _ _ _).mpr e)

variable [Fintype ι]
include hc hs in
theorem count :
    faces p o = Arcs.circles p (diag p o c 0) + Arcs.circles p (fun i => !(diag p o c 0 i)) := by
  have : Finite (Arcs.Component p (diag p o c 0)) := Arcs.finite_components _ _
  have : Finite (Arcs.Component p (diag p o c 1)) := Arcs.finite_components _ _
  have e := Nat.card_congr (Equiv.ofBijective _ (bijective p o c hc hs))
  have q : diag p o c 1 = (fun i => !(diag p o c 0 i)) := by
    funext i
    exact (show ∀ a : F, decide (a ≠ 1) = !(decide (a ≠ 0)) by decide) _
  rw [Nat.card_sum] at e
  unfold faces Arcs.circles
  rw [← q]
  exact e.symm

include hc hs in
theorem euler : faces p o = Fintype.card ι + 2 ↔
    Plane.Euler (Arcs.mat p) (Bracket.bit ∘ diag p o c 0) := by
  rw [count p o c hc hs]
  exact Arcs.euler_iff _ _
end Knot.Split
