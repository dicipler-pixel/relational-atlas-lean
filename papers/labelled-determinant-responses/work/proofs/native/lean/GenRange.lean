module
public import GenElements
public import CrossPresentation

@[expose] public section
noncomputable section
namespace Knot.Sheets.Lanes.Rails
open Set Knot.Geometry Knot.Winding Knot.Stem.Trace Knot.Sheets.Relay

variable {C : ClassicalProjection} {k : C.KnotLift} (T : Rails C k)

theorem above_all : High C k T.high := by
  rintro _ ⟨u,rfl⟩
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico u
  rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self ht)]
  exact (T.height _ (Ico_subset_Icc_self ht)).2

theorem by_loops (identify : ∀ (j : ℕ), j ≤ Fintype.card C.Site * 2 →
    ∀ p : Domain C, p.val.1 ∈ C.projection.slot j →
      element T.above_all p = (T.loop j)⁻¹)
    (H : Subgroup (C.PiOne k T.start))
    (test : ∀ j ≤ Fintype.card C.Site * 2, T.loop j ∈ H) : H = ⊤ := by
  apply by_elements T.above_all H
  intro t ht r a
  obtain ⟨j,hj,b⟩ := slot_of_solo C.projection ht a.1
  rw [identify j hj _ b]
  exact H.inv_mem (test _ hj)

variable (r : C.Site)

theorem onto_of_generating (g : Subgroup.closure (Set.range T.gen) = ⊤) :
    Function.Surjective (T.representation r) := by
  have sub : Subgroup.closure (Set.range T.gen) ≤ (T.representation r).range := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,T.representation_gen r i⟩
  intro y
  exact sub (show y ∈ Subgroup.closure (Set.range T.gen) by rw [g]; exact Subgroup.mem_top _)

end Knot.Sheets.Lanes.Rails
