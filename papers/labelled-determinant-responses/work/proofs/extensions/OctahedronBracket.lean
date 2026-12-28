module
public import OctahedronDiag
@[expose] public section
namespace Octahedron
open Knot.Bracket Knot.Response Knot.Readings

/-- The phase sum restricted to exactly the thirteen surviving diagonals. -/
def partialSum (x : Fin 6 → ZMod 2) : ℤ :=
  ∑ p ∈ allowed ×ˢ allowed, realPhase (∑ i, delta (p.1 i) (p.2 i) (sign x i))

theorem restrict (x : Fin 6 → ZMod 2) :
    squared (graph mat) (sign x) = partialSum x := by
  unfold squared partialSum
  rw [← Finset.sum_subset (s₁ := allowed ×ˢ allowed) (Finset.subset_univ _) (by
    intro p _ h
    rw [Finset.mem_product] at h
    simp only [contribution, regular_iff, ite_eq_right h])]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rw [Finset.mem_product] at hp
  simp only [contribution, regular_iff, ite_eq_left hp]

def arg (x : Fin 6 → ZMod 2) (d : State) : ZMod 4 :=
  ∑ i, if d i ^^ sign x i then 1 else 0

def amplitude (x : Fin 6 → ZMod 2) (t : ZMod 4) : ℤ :=
  ∑ d ∈ allowed, realPhase (arg x d + t)

theorem split_phase (x : Fin 6 → ZMod 2) (a b : State) :
    realPhase (∑ i, delta (a i) (b i) (sign x i)) =
      realPhase (arg x a + 0) * realPhase (arg x b + 0) +
      realPhase (arg x a + 1) * realPhase (arg x b + 1) := by
  have rule : ∀ u v : ZMod 4, realPhase (u-v) =
      realPhase (u + 0) * realPhase (v + 0) + realPhase (u + 1) * realPhase (v + 1) := by decide
  simp only [delta,Finset.sum_sub_distrib]
  exact rule (arg x a) (arg x b)

theorem norm_eq (x : Fin 6 → ZMod 2) :
    partialSum x = amplitude x 0 ^ 2 + amplitude x 1 ^ 2 := by
  unfold partialSum amplitude
  rw [Finset.sum_product,sq,sq,Finset.sum_mul_sum,Finset.sum_mul_sum]
  simp_rw [split_phase,Finset.sum_add_distrib]

set_option maxHeartbeats 5000000 in
theorem phase_check :
    ∀ a b c d e f : ZMod 2,
      (mag (vec a b c d e f) : ℤ)^2 = amplitude (vec a b c d e f) 0 ^ 2 +
        amplitude (vec a b c d e f) 1 ^ 2 := by
  decide +kernel

theorem phase (x : Fin 6 → ZMod 2) :
    (mag x : ℤ)^2 = squared (graph mat) (sign x) := by
  rw [restrict,norm_eq]
  simpa only [vec_self] using phase_check (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem switched_eq (x : Fin 6 → ZMod 2) (s : Finset (Fin 6)) :
    switched (sign x) s = sign (x + mask s) := by
  funext i
  by_cases h : i ∈ s
  · simp only [switched,sign,h,decide_true,Bool.xor_true,Pi.add_apply,mask,ite_true]
    exact (show ∀ a : ZMod 2, (!decide (a = 1)) = decide (a + 1 = 1) by decide) _
  · simp [switched,sign,mask,h]

theorem bracket (x : Fin 6 → ZMod 2) (s : Finset (Fin 6)) :
    (full mag x s : ℤ)^2 = squared (graph mat) (switched (sign x) s) := by
  rw [switched_eq]
  exact phase (x + mask s)
end Octahedron

