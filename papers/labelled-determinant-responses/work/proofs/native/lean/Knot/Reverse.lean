module

public import Knot.Plane

@[expose] public section


/-! The reverse direction of the checkerboard Euler criterion. -/
namespace Knot.Plane
open Count Module Finset
variable {ι : Type} [Fintype ι] {A : ι → ι → F} {p : ι → F}

theorem idempotent (hp : Cut.Completion A p) (v : ι → F) :
    op A p (op A p v) = op A p v := by
  funext i
  have double : (∑ j, A i j * ∑ k, A j k * v k) =
      ∑ k, (A i k + A i k * p k + p i * A i k) * v k := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← sum_mul,hp]
  simp only [op_apply,mul_add,sum_add_distrib]
  rw [double]
  have sq : p i * (p i * v i) = p i * v i := by
    rw [← mul_assoc,show ∀ x : F, x*x=x by decide]
  rw [sq,← add_assoc,add_assoc _ _ (p i * ∑ j, A i j * v j)]
  simp only [Finset.mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  exact (show ∀ a b c d : F, (a + a*b + c*a)*d + (a*(b*d) + c*(a*d)) = a*d by decide) _ _ _ _

theorem of_completion (hp : Cut.Completion A p) : Euler A p := by
  have h : (op A (1+p)).ker = (op A p).range := by
    apply le_antisymm
    · exact fun v hv => ⟨v,(fixed A p v).mp hv⟩
    · rintro _ ⟨u,rfl⟩
      exact (fixed A p _).mpr (idempotent hp u)
  unfold Euler
  rw [h,add_comm,LinearMap.finrank_range_add_finrank_ker,finrank_pi]

theorem euler_iff_completion : Euler A p ↔ Cut.Completion A p :=
  ⟨completion,of_completion⟩

end Knot.Plane
