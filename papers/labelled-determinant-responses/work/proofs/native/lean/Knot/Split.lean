module

public import Knot.RegionsBase
public import Knot.Plane

@[expose] public section


/-! Identify the faces with the disjoint union of the circles obtained from
the two checkerboard smoothings. This is an equivalence of the actual
quotients, with no matrix or cardinality assumptions. -/
noncomputable section
namespace Knot.Split
open Count Conway Regions
variable {ι : Type} (p : Visits ι) (o : ι → Bool) (c : ℕ × Bool → F)

def diag (z : F) (i : ι) := decide (c (p.left i,o i) ≠ z)
def side (z : F) (k : ℕ) := decide (c (k,true) = z)

variable (hc : Coloring p o c) (hs : ∀ k, c (k,true) ≠ c (k,false))

include hs in
theorem opposite (k : ℕ) (b : Bool) : c (k,!b) ≠ c (k,b) := by
  cases b
  · exact hs k
  · exact (hs k).symm

include hs in
theorem pick (z : F) (k : ℕ) (b : Bool) : side c z k = b ↔ c (k,b) = z := by
  cases b
  · exact (show ∀ u v z : F, u ≠ v → (decide (u=z) = false ↔ v=z) by decide)
      _ _ _ (hs k)
  · simp [side]

include hc hs in
theorem corners (i : ι) :
    c (p.right i+1,o i) = c (p.left i,o i) ∧
    c (p.right i,o i) = c (p.left i,!o i) ∧
    c (p.left i+1,o i) = c (p.left i,!o i) ∧
    c (p.left i+1,!o i) = c (p.left i,o i) := by
  have nw := hc _ _ (.nw i)
  have sw := hc _ _ (.sw i)
  have ne := hc _ _ (.ne i)
  have se := hc _ _ (.se i)
  have aux : ∀ a b u v : F, a ≠ b → u ≠ v → b = v → a = u := by decide
  refine ⟨nw.symm,sw.symm,?_,?_⟩
  · exact ne.trans (aux _ _ _ _ (opposite c hs _ _) (opposite c hs _ _) nw.symm)
  · exact se.trans (aux _ _ _ _ (opposite c hs _ _) (opposite c hs _ _).symm sw.symm)

include hc hs in
theorem side_link (z : F) (k l : ℕ) (h : Arcs.Link p (diag p o c z) k l) :
    Link p o (k,side c z k) (l,side c z l) := by
  have same (a b : ℕ) (e : c (a,true) = c (b,true)) : side c z b = side c z a := by
    simp [side,e]
  have localSide (i : ι) (e : c (p.left i,o i) ≠ z) : c (p.left i,!o i) = z := by
    exact (show ∀ a b z : F, a ≠ b → b ≠ z → a = z by decide) _ _ _
      (opposite c hs _ _) e
  cases h with
  | gap k e => rw [same k _ (hc _ _ (.gap k true e))]; exact .gap k _ e
  | close k e => rw [same k _ (hc _ _ (.close k true e))]; exact .close k _ e
  | first i =>
    obtain ⟨a,b,_,_⟩ := corners p o c hc hs i
    by_cases h : c (p.left i,o i) = z
    · simp only [diag,h,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
      rw [(pick c hs _ _ _).mpr h,(pick c hs _ _ _).mpr (a.trans h)]
      exact .nw i
    · simp only [diag,decide_eq_true_eq,ite_eq_left h]
      have q := localSide i h
      rw [(pick c hs _ _ _).mpr q,(pick c hs _ _ _).mpr (b.trans q)]
      exact .sw i
  | second i =>
    obtain ⟨a,b,d,e⟩ := corners p o c hc hs i
    by_cases h : c (p.left i,o i) = z
    · simp only [diag,h,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
      rw [(pick c hs _ _ _).mpr (e.trans h),
        (pick c hs _ _ _).mpr ((hc _ _ (.se i)).symm.trans (e.trans h))]
      exact .se i
    · simp only [diag,decide_eq_true_eq,ite_eq_left h]
      have q := d.trans (localSide i h)
      rw [(pick c hs _ _ _).mpr q,
        (pick c hs _ _ _).mpr ((hc _ _ (.ne i)).symm.trans q)]
      exact .ne i

include hc hs in
def embed (z : F) : Arcs.Component p (diag p o c z) → Face p o :=
  Quotient.lift (fun k => Quotient.mk (connected p o) (k,side c z k)) (by
    intro a b h
    change Relation.EqvGen (Arcs.Link p (diag p o c z)) a b at h
    induction h with
    | rel x y h => exact Quotient.sound (Relation.EqvGen.rel _ _ (side_link p o c hc hs z x y h))
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h j => exact h.trans j)

end Knot.Split
