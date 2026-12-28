module
public import OctahedronDiag
@[expose] public section
namespace Octahedron
open Knot.Bracket Knot.Response Knot.Readings Knot.Pairs

def flip (x : Fin 6 → ZMod 2) (i : Fin 6) (j : Fin 6) : ZMod 2 :=
  if j=i then x j + 1 else x j

theorem complement_check :
    ∀ a b c d e f : ZMod 2,
      mag ((vec a b c d e f) + 1) = mag (vec a b c d e f) := by decide +kernel

theorem complement (x : Fin 6 → ZMod 2) : mag (x+1) = mag x := by
  simpa only [vec_self] using complement_check (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

set_option maxHeartbeats 5000000 in
theorem mixed_check :
    ∀ a b c d e f : ZMod 2, ∀ i j : Fin 6, i ≠ j →
      let x := vec a b c d e f
      code (mag (flip x i)) + code (mag (flip x j)) -
        code (mag x) - code (mag (flip (flip x j) i)) =
        coeff (graph mat) (sign x) i j := by decide +kernel

theorem mixed (x : Fin 6 → ZMod 2) {i j : Fin 6} (h : i ≠ j) :
    code (mag (flip x i)) + code (mag (flip x j)) -
      code (mag x) - code (mag (flip (flip x j) i)) =
      coeff (graph mat) (sign x) i j := by
  simpa only [vec_self] using mixed_check (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) i j h

theorem flip_mask (x : Fin 6 → ZMod 2) {s : Finset (Fin 6)} {i : Fin 6} (h : i ∉ s) :
    x + mask (insert i s) = flip (x + mask s) i := by
  funext j
  by_cases e : j = i <;> simp [e,flip,mask,h]

theorem valid (x : Fin 6 → ZMod 2) :
    Knot.Pairs.Valid (graph mat) (sign x) (code ∘ full mag x) := by
  constructor
  · intro i
    simp [graph,mat]
  · intro s
    have eq : x + mask sᶜ = x + mask s + 1 := by
      funext i
      by_cases e : i ∈ s <;> simp [mask,e,add_assoc,show (1:ZMod 2)+1=0 by decide]
    simp only [Function.comp_apply,full,eq,complement]
  · intro s i j h hi hj
    have hs : i ∉ insert j s := by simp [hi,h]
    simp only [Function.comp_apply,full,flip_mask x hi,flip_mask x hs,flip_mask x hj]
    rw [mixed _ h]
    simp [coeff,sign,mask,hi,hj]
end Octahedron
