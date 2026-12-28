module
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
noncomputable section
open Set Metric Topology
namespace Knot.Sheets

def LocalPaths (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ y (p q : Path x y), (∀ t, p t ∈ U) → (∀ t, q t ∈ U) → p.Homotopic q

/-- Work directly in the open set, so the homotopy avoids the removed image. -/
theorem open_balls {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : Set V) (o : IsOpen D) : LocalPaths D := by
  intro x
  obtain ⟨ε,hε,u⟩ := Metric.isOpen_iff.mp o x.val x.property
  refine ⟨Subtype.val ⁻¹' ball x.val ε,isOpen_ball.preimage continuous_subtype_val,
    mem_ball_self hε,?_⟩
  intro y p q hp hq
  refine ⟨{
    toFun := fun z => ⟨(1-(z.1:ℝ)) • (p z.2).val + (z.1:ℝ) • (q z.2).val,
      u (convex_ball x.val ε (hp z.2) (hq z.2) (sub_nonneg.mpr z.1.property.2)
        z.1.property.1 (sub_add_cancel _ _))⟩
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    apply Subtype.ext
    simp
  · intro t
    apply Subtype.ext
    simp
  · intro t s h
    apply Subtype.ext
    rcases h with h|h
    · subst s
      simp [← add_smul]
    · rw [Set.mem_singleton_iff] at h
      subst s
      simp [← add_smul]
end Knot.Sheets
