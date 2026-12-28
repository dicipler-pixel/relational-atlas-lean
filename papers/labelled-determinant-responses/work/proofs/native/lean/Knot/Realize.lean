module

public import Knot.Regions
public import Knot.Plane

@[expose] public section


/-!
# Realizing a diagonal by a rotation system

Place a checkerboard along the single traversal, swapping left and right
at every visit. Even degree at every site means the two incoming arcs
have opposite shades. The requested smoothing determines which tangent
orientation matches these shades. All four corner identifications hold.
No crossing signs are fixed by this construction.
-/
noncomputable section
namespace Knot.Regions
open Knot.Count Knot.Conway Knot.Bracket

variable {ι : Type} [Fintype ι] (p : Visits ι) (d : ι → Bool)

/-- The shade on a distinguished side, swapping once per encountered visit. -/
def shade := Arcs.paint p 0 1

theorem shade_left (i : ι) : shade p (p.left i+1) = shade p (p.left i) + 1 := by
  apply sub_eq_iff_eq_add'.mp
  have t := Arcs.step_visit p 0 1 i (p.left i) (.inl rfl)
  exact t

theorem shade_right (i : ι) : shade p (p.right i+1) = shade p (p.right i) + 1 := by
  apply sub_eq_iff_eq_add'.mp
  have t := Arcs.step_visit p 0 1 i (p.right i) (.inr rfl)
  exact t

theorem opposite_shade (he : Plane.Euler (Arcs.mat p) (bit ∘ d)) (i : ι) :
    shade p (p.right i) = shade p (p.left i) + 1 := by
  have zero (j : ι) : Arcs.mat p j j = 0 := by simp [Arcs.mat,Visits.loopless,bit]
  have even := Cut.even_rows _ _ (Arcs.symmetric p) zero (Plane.completion he) i
  have h := Arcs.inside p 0 1 i
  simp only [Pi.one_apply, mul_one] at h
  exact (sub_eq_zero.mp (h.trans even)).trans (shade_left p i)

def color (t : ℕ × Bool) : F := shade p t.1 + bit t.2

theorem opposite_colors (k : ℕ) : color p (k,true) ≠ color p (k,false) := by
  simp [color,bit]

theorem coloring (he : Plane.Euler (Arcs.mat p) (bit ∘ d)) (o : ι → Bool) :
    Coloring p o (color p) := by
  intro x y h
  have rev : ∀ b : Bool, bit (!b) = bit b + 1 := by decide
  have two : (1:F) + 1 = 0 := by decide
  cases h with
  | gap k b g => exact congrArg (fun a => a + bit b) (Arcs.step_gap p 0 1 k g)
  | close k b g => exact congrArg (fun a => a + bit b) (Arcs.paint_past p 0 1 k g)
  | nw i => simp only [color,shade_right,opposite_shade p d he,add_assoc]
            simp [← add_assoc,show ∀ x : F, x + 1 + 1 = x by decide]
  | sw i =>
    change shade p (p.left i) + bit (!o i) = shade p (p.right i) + bit (o i)
    rw [opposite_shade p d he,rev,add_comm (bit (o i)),← add_assoc]
  | ne i =>
    change shade p (p.left i+1) + bit (o i) = shade p (p.right i+1) + bit (!o i)
    rw [shade_left,shade_right,opposite_shade p d he,rev,
      add_assoc (shade p (p.left i)) (1:F) (1:F),two,add_zero]
    ring
  | se i =>
    change shade p (p.left i+1) + bit (!o i) = shade p (p.right i) + bit (!o i)
    rw [shade_left,opposite_shade p d he]

def orientation (i : ι) := decide (shade p (p.left i) + bit (d i) = 1)

theorem diagonal :
    (fun i => decide (color p (p.left i,orientation p d i) ≠ 0)) = d := by
  funext i
  exact (show ∀ a : F, ∀ b : Bool, decide (a + bit (decide (a + bit b = 1)) ≠ 0) = b
    by decide) (shade p (p.left i)) (d i)

/-- Every diagonal satisfying the two-kernel Euler criterion is achieved
by an explicit rotation system with an actual checkerboard coloring. -/
theorem realize (he : Plane.Euler (Arcs.mat p) (bit ∘ d)) :
    ∃ o : ι → Bool, ∃ c, Coloring p o c ∧ (∀ k, c (k,true) ≠ c (k,false)) ∧
      (fun i => decide (c (p.left i,o i) ≠ 0)) = d :=
  ⟨orientation p d,color p,coloring p d he _,opposite_colors p,diagonal p d⟩

end Knot.Regions

