module

public import Knot.Drawing

@[expose] public section


/-! Pinned colorings of the successive arcs of a closed, one-component diagram.
Colors propagate unchanged across an overpass, and reflect about its color at
the underpass. The arc at the seam has color zero. -/
namespace Knot.FoxColor
open Conway
variable {ι : Type} (p : Visits ι) (v : ι → Bool) {R : Type} [CommRing R]

def localRule (b : Bool) (l l' r r' : R) : Prop :=
  if b then l = l' ∧ r + r' = l + l else r = r' ∧ l + l' = r + r

structure Valid (x : ℕ → R) : Prop where
  zero : x 0 = 0
  gap : ∀ k, Arcs.Gap p k → x k = x (k+1)
  close : ∀ k, Arcs.Past p k → x k = x 0
  cross : ∀ i, localRule (v i) (x (p.left i)) (x (p.left i+1)) (x (p.right i)) (x (p.right i+1))

abbrev Colors (R : Type) [CommRing R] := {x : ℕ → R // Valid p v x}

end Knot.FoxColor
