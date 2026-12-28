module

public import Knot.FaceSplit
public import Knot.Realize
public import Knot.Reverse

@[expose] public section


/-!
# The star moved, the graph did not

Two labelled words of six crossings, without isolated sites. The first
places the second three-crossing block just after both occurrences of
label 2. The other places that block just before the last 2. Their
interlacement matrices agree, but in one word a 2 neighbors a 3 and
in the other none do, even across the cyclic seam.
-/
noncomputable section
namespace Knot.WrongTree
open Knot.Conway Knot.Count Knot.Bracket

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-- 0 1 2 0 1 2 3 4 5 3 4 5 -/
def first : Visits (Fin 6) where
  left := ![0,1,2,6,7,8]
  right := ![3,4,5,9,10,11]
  ordered := by decide +kernel
  distinct := by unfold Function.Injective; decide +kernel

/-- 0 1 2 0 1 3 4 5 3 4 5 2 -/
def second : Visits (Fin 6) where
  left := ![0,1,2,5,6,7]
  right := ![3,4,11,8,9,10]
  ordered := by decide +kernel
  distinct := by unfold Function.Injective; decide +kernel

abbrev atSite (w : Visits (Fin 6)) (k : Fin 12) (i : Fin 6) : Prop :=
  w.left i = k.val ∨ w.right i = k.val

abbrev adjacent (k l : Fin 12) : Prop := k + 1 = l ∨ l + 1 = k

/-- Even a map preserving adjacency of consecutive positions and every
site label is impossible. This excludes rotations and reversals. -/
theorem different :
    ¬ ∃ f : Fin 12 → Fin 12, (∀ k, adjacent (f k) (f (k+1))) ∧
      (∀ k i, atSite first k i → atSite second (f k) i) := by
  have obstruction : ∀ k l : Fin 12, atSite second k 2 → atSite second l 3 →
      ¬ adjacent k l := by decide +kernel
  rintro ⟨f,h,g⟩
  exact obstruction (f 5) (f (5+1)) (g 5 2 (by decide)) (g (5+1) 3 (by decide)) (h 5)

theorem same : Arcs.mat first = Arcs.mat second := by
  funext i j
  exact (show ∀ i j, Arcs.mat first i j = Arcs.mat second i j by decide +kernel) i j

theorem no_isolates : ∀ i, ∃ j, Arcs.mat first i j = 1 := by decide +kernel

def d : Fin 6 → Bool := fun _ => false

theorem first_euler : Plane.Euler (Arcs.mat first) (bit ∘ d) := by
  apply Plane.of_completion
  unfold Cut.Completion
  decide +kernel

theorem second_euler : Plane.Euler (Arcs.mat second) (bit ∘ d) := by
  rw [← same]
  exact first_euler

theorem sphere (w : Visits (Fin 6)) (he : Plane.Euler (Arcs.mat w) (bit ∘ d)) :
    Regions.faces w (Regions.orientation w d) = 8 := by
  apply (Split.euler w _ _ (Regions.coloring w d he (Regions.orientation w d))
    (Regions.opposite_colors w)).mpr
  have e : Split.diag w (Regions.orientation w d) (Regions.color w) 0 = d :=
    Regions.diagonal w d
  rw [e]
  exact he

theorem both_spherical :
    Regions.faces first (Regions.orientation first d) = 8 ∧
    Regions.faces second (Regions.orientation second d) = 8 :=
  ⟨sphere first first_euler,sphere second second_euler⟩

end Knot.WrongTree

