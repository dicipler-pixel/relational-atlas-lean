module

public import Knot.ProjectionLift
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section


/-! The parameter circle is ℝ modulo the integers. A simple closed
height lift induces a topological embedding of this circle in real
three-space. Every switch experiment can be performed on such a curve. -/
noncomputable section
namespace Knot.Geometry.Projection
open Set Topology Winding

variable (p : Projection) (k : p.Lift)

def spaceCurve : AddCircle (1 : ℝ) → Pt × ℝ :=
  AddCircle.liftIco 1 0 (fun t => (p.f t,k.height t))

theorem spaceCurve_apply {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    p.spaceCurve k (t : AddCircle (1:ℝ)) = (p.f t,k.height t) := by
  rcases ht.2.eq_or_lt with e|e
  · subst t
    rw [AddCircle.coe_period,← AddCircle.coe_zero,spaceCurve,
      AddCircle.liftIco_zero_coe_apply (left_mem_Ico.mpr zero_lt_one)]
    exact Prod.ext p.closed k.closed
  · exact AddCircle.liftIco_zero_coe_apply (f := fun x => (p.f x,k.height x)) ⟨ht.1,e⟩

theorem spaceCurve_injective : Function.Injective (p.spaceCurve k) := by
  intro a b he
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico a
  obtain ⟨u,hu,rfl⟩ := AddCircle.eq_coe_Ico b
  rw [p.spaceCurve_apply k (Ico_subset_Icc_self ht),p.spaceCurve_apply k (Ico_subset_Icc_self hu)] at he
  exact congrArg (fun s : ℝ => (s : AddCircle (1:ℝ))) (k.simple ht hu he)

theorem spaceCurve_closedEmbedding : IsClosedEmbedding (p.spaceCurve k) := by
  have h : Continuous (p.spaceCurve k) :=
    AddCircle.liftIco_zero_continuous (f := fun x => (p.f x,k.height x))
      (Prod.ext p.closed k.closed) (p.continuous.prodMk k.continuous).continuousOn
  exact h.isClosedEmbedding (p.spaceCurve_injective k)

theorem spaceCurve_embedding : IsEmbedding (p.spaceCurve k) :=
  (p.spaceCurve_closedEmbedding k).isEmbedding

theorem embedded : ∃ γ : AddCircle (1:ℝ) → Pt × ℝ, IsEmbedding γ ∧
    ∀ t ∈ Icc (0:ℝ) 1, γ t = (p.f t,k.height t) :=
  ⟨p.spaceCurve k,p.spaceCurve_embedding k,fun _ ht => p.spaceCurve_apply k ht⟩

theorem realize_embedded (v : p.Site → Bool) :
    ∃ j : p.Lift, p.above j = v ∧ Function.Periodic j.height 1 ∧
      (∀ n, ContDiff ℝ n j.height) ∧ IsClosedEmbedding (p.spaceCurve j) ∧
      ∀ t ∈ Icc (0:ℝ) 1, p.spaceCurve j t = (p.f t,j.height t) := by
  obtain ⟨j,hj,per,sm⟩ := p.realize v
  exact ⟨j,hj,per,sm,p.spaceCurve_closedEmbedding j,fun _ ht => p.spaceCurve_apply j ht⟩

theorem switch_embedded (s : Finset p.Site) :
    ∃ j : p.Lift, IsClosedEmbedding (p.spaceCurve j) ∧
      (∀ t ∈ Icc (0:ℝ) 1, p.spaceCurve j t = (p.f t,j.height t)) ∧
      ∀ i, p.above j i = (p.above k i ^^ decide (i ∈ s)) := by
  obtain ⟨j,hj⟩ := p.switch k s
  exact ⟨j,p.spaceCurve_closedEmbedding j,fun _ ht => p.spaceCurve_apply j ht,hj⟩

end Knot.Geometry.Projection
