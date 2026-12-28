module

public import Knot.FaceSplit
public import Knot.Realize
public import Knot.Reverse
public import Knot.Components

@[expose] public section


/-!
# The precise number of spherical rotations of one word

Fix a traversal, labels and first position. Count assignments of local
tangent orders before quotienting by reflection, rotation or isotopy.
If the word admits any spherical assignment then it admits exactly two
choices per connected interlacement component, including isolated sites.
-/
noncomputable section
namespace Knot.RotationCount
open Knot.Count Knot.Conway Knot.Bracket Knot.Regions

variable {ι : Type} [Fintype ι]

/-- Changing a single solution of the diagonal equation leaves precisely
the edge-constant shifts available. -/
theorem shift (A : ι → ι → F) (a b : ι → F) (ha : Cut.Completion A a) :
    Cut.Completion A b ↔ b-a ∈ (edges A).ker := by
  have rule : ∀ z x y u v : F, z + z*y + x*z = z + z*v + u*z ↔
      z*((u-x)-(v-y)) = 0 := by decide
  rw [LinearMap.mem_ker]
  constructor
  · intro hb
    funext i j
    exact (rule (A i j) (a i) (a j) (b i) (b j)).mp ((ha i j).symm.trans (hb i j))
  · intro h i j
    exact (ha i j).trans ((rule _ _ _ _ _).mpr (congrFun (congrFun h i) j))

variable (p : Visits ι)

/-- At each site the two possible local orders exchange the two shades. -/
def bits : (ι → Bool) ≃ (ι → F) where
  toFun o := bit ∘ Split.diag p o (color p) 0
  invFun z i := decide (shade p (p.left i) + z i = 1)
  left_inv o := by
    funext i
    exact (show ∀ a : F, ∀ b : Bool, decide
      (a + bit (decide (a + bit b ≠ 0)) = 1) = b by decide) (shade p (p.left i)) (o i)
  right_inv z := by
    funext i
    exact (show ∀ a b : F, bit (decide (a + bit (decide (a + b = 1)) ≠ 0)) = b
      by decide) (shade p (p.left i)) (z i)

variable (d : ι → Bool) (he : Plane.Euler (Arcs.mat p) (bit ∘ d))
include he in
theorem criterion (o : ι → Bool) :
    faces p o = Fintype.card ι + 2 ↔ bits p o - bit ∘ d ∈ (edges (Arcs.mat p)).ker := by
  rw [Split.euler p o _ (coloring p d he o) (opposite_colors p),
    Plane.euler_iff_completion]
  exact shift _ _ (bits p o) (Plane.completion he)

/-- Each admissible rotation is specified by a binary shift constant on
every interlacing pair, relative to one reference smoothing. -/
def rotations (h : Plane.Euler (Arcs.mat p) (bit ∘ d)) :
    {o : ι → Bool // faces p o = Fintype.card ι + 2} ≃ (edges (Arcs.mat p)).ker where
  toFun o := ⟨bits p o.val - bit ∘ d,(criterion p d h _).mp o.property⟩
  invFun v := ⟨(bits p).symm (v.val + bit ∘ d),(criterion p d h _).mpr (by
    rw [Equiv.apply_symm_apply, add_sub_cancel_right]
    exact v.property)⟩
  left_inv o := Subtype.ext (by simp)
  right_inv v := Subtype.ext (by simp)

theorem count (o : ι → Bool) (sphere : faces p o = Fintype.card ι + 2) :
    Nat.card {r : ι → Bool // faces p r = Fintype.card ι + 2} =
      2 ^ Nat.card (Components.Component (Arcs.mat p)) := by
  obtain ⟨c,hc,hs⟩ := checkerboard p o sphere
  have h := (Split.euler p o c hc hs).mp sphere
  rw [Nat.card_congr (rotations p _ h),Count.size,← Components.blocks_eq]
  rfl

end Knot.RotationCount

