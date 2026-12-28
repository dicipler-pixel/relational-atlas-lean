module

public import Knot.Arcs

@[expose] public section


/-!
# Face walks before any checkerboard choice

A side is (arc index, left or right). Positive ordered tangents are modeled
by the first visit pointing east and the second north. The four corners
are the four identifications nw, sw, ne, se. Negative ordered tangents
reflect these identifications, interchanging left and right. Face walks
connect sides through corners and along every uncut arc.
-/
noncomputable section
namespace Knot.Regions
open Knot.Count Knot.Conway

variable {ι : Type} (p : Visits ι) (o : ι → Bool)

inductive Link : ℕ × Bool → ℕ × Bool → Prop
  | gap (k : ℕ) (b : Bool) (h : Arcs.Gap p k) : Link (k,b) (k+1,b)
  | close (k : ℕ) (b : Bool) (h : Arcs.Past p k) : Link (k,b) (0,b)
  | nw (i : ι) : Link (p.left i,o i) (p.right i+1,o i)
  | sw (i : ι) : Link (p.left i,!(o i)) (p.right i,o i)
  | ne (i : ι) : Link (p.left i+1,o i) (p.right i+1,!(o i))
  | se (i : ι) : Link (p.left i+1,!(o i)) (p.right i,!(o i))

def connected : Setoid (ℕ × Bool) := Relation.EqvGen.setoid (Link p o)
abbrev Face := Quotient (connected p o)
def faces := Nat.card (Face p o)
def Coloring (c : ℕ × Bool → F) : Prop := ∀ x y, Link p o x y → c x = c y

theorem transfer {c : ℕ × Bool → F} (h : Coloring p o c) (i j : ℕ × Bool)
    (e : (connected p o).r i j) : c i = c j := by
  change Relation.EqvGen (Link p o) i j at e
  induction e with
  | rel _ _ e => exact h _ _ e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

def faceEquiv : {c // Coloring p o c} ≃ (Face p o → F) where
  toFun c := Quotient.lift c.val (transfer p o c.property)
  invFun f := ⟨fun i => f (Quotient.mk (connected p o) i),
    fun i j h => congrArg f (Quotient.sound (Relation.EqvGen.rel (r := Link p o) i j h))⟩
  left_inv _ := rfl
  right_inv f := by funext q; exact Quotient.inductionOn q (fun _ => rfl)

variable [Fintype ι]
open Finset

theorem finite_faces : Finite (Face p o) := by
  let n := univ.sup p.right
  let q := Quotient.mk (connected p o)
  have onto : Function.Surjective (fun k : Fin (n+1) × Bool => q (k.1,k.2)) := by
    intro z
    refine Quotient.inductionOn z ?_
    rintro ⟨k,b⟩
    by_cases e : k < n+1
    · exact ⟨(⟨k,e⟩,b),rfl⟩
    · have hi (i : ι) : p.right i ≤ n := le_sup (f := p.right) (mem_univ i)
      have g : Arcs.Past p k := fun i => lt_of_le_of_lt (hi i) (by omega)
      exact ⟨(⟨0,by omega⟩,b),(Quotient.sound
        (Relation.EqvGen.rel (r := Link p o) (k,b) (0,b) (.close k b g))).symm⟩
  exact Finite.of_surjective _ onto

end Knot.Regions

