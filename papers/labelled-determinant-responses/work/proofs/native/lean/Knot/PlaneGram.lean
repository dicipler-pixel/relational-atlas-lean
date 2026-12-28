module

public import Knot.PlaneIncidence
public import Knot.Goeritz

@[expose] public section


/-! The signed reduced incidence determinant is the same integer sum that
arises from the regular states in the checkerboard calculation. -/
noncomputable section
namespace Knot.Plane
open Count Arcs Matrix Conway

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem gram (u : Visits ι) (d : ι → Bool) (w : ι → ℤ) :
    (incidence u d * diagonal w * (incidence u d)ᵀ).det =
      Trees.total (Trees.isTree (mat u) (Bracket.bit ∘ d)) w := by
  have h : Binet.isBase ((incidence u d).map (fun z : ℤ => (z : F))) =
      Trees.isTree (mat u) (Bracket.bit ∘ d) := funext fun s => propext (basis_iff u d s)
  rw [← h]
  exact Goeritz.gram (vertex u d 0) (head u d) (tail u d) w

end Knot.Plane
