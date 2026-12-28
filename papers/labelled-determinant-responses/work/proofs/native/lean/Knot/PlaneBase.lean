module

public import Knot.Response

@[expose] public section


/-! Binary circuit-color changes and the checkerboard Euler condition. -/
noncomputable section
namespace Knot.Plane
open Count Module

variable {ι : Type} [Fintype ι]

/-- Put p on the diagonal of the interlacement operator. -/
def op (A : ι → ι → F) (p : ι → F) : (ι → F) →ₗ[F] (ι → F) where
  toFun v i := (∑ j, A i j * v j) + p i * v i
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' c x := by funext i; simp [Finset.mul_sum, mul_left_comm, mul_add]

theorem op_apply (A : ι → ι → F) (p v : ι → F) (i : ι) :
    op A p v i = (∑ j, A i j * v j) + p i * v i := rfl

/-- The two opposite face systems have n+2 independent color bits total,
counting the arbitrary constant on each side. -/
def Euler (A : ι → ι → F) (p : ι → F) : Prop :=
  finrank F (op A p).ker + finrank F (op A (1+p)).ker = Fintype.card ι

theorem inKernel (A : ι → ι → F) (d : ι → Bool) (v : ι → F) :
    Bracket.inKernel (Response.graph A) d v ↔ v ∈ (op A (Bracket.bit ∘ d)).ker := by
  have recover : ∀ a : F, Bracket.bit (decide (a = 1)) = a := by decide
  simp only [Bracket.inKernel, Response.graph, recover, LinearMap.mem_ker]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩
end Knot.Plane
