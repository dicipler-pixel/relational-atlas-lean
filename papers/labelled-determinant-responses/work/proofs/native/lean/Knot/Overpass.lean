module

public import Knot.Split
public import Knot.Trees

@[expose] public section


/-!
# Read the Goeritz sign from the incoming overpass

The first tangent points east. With positive ordered tangents the second
points north. An overpass arriving from a face of the chosen color on
its left contributes +1, and otherwise −1. A global reversal of this
convention does not change the determinant magnitude.
-/
namespace Knot.Split
open Knot.Count

theorem over_sign {ι : Type} (p : Conway.Visits ι) (o : ι → Bool) (c : ℕ × Bool → F)
    (hc : Regions.Coloring p o c) (hs : ∀ k, c (k,true) ≠ c (k,false)) (z : F)
    (v : ι → Bool) (i : ι) :
    Trees.weight (Bracket.bit ∘ diag p o c z) (fun j => Bracket.bit (o j ^^ v j)) i =
      if c (if v i then p.left i else p.right i, true) = z then 1 else -1 := by
  have ne := opposite c hs (p.left i) (o i)
  have right := hc _ _ (.sw i)
  have other := hc _ _ (.se i)
  have corner := (corners p o c hc hs i).2.2.2
  have incoming : c (if v i then p.left i else p.right i,true) =
      if o i ^^ v i then c (p.left i,!o i) else c (p.left i,o i) := by
    cases h : o i <;> cases g : v i <;> simp [h] at right other corner ⊢
    · exact other.symm.trans corner
    · exact right.symm
  rw [incoming]
  have eq : ∀ x y z : F, ∀ b : Bool, y ≠ x →
      (if Bracket.bit (decide (x ≠ z)) = Bracket.bit b then (1:ℤ) else -1) =
      if (if b then y else x) = z then 1 else -1 := by decide
  exact eq _ _ _ _ ne

end Knot.Split
