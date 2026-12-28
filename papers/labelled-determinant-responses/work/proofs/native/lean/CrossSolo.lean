module
public import WSpec

@[expose] public section
noncomputable section
open Set
namespace Knot.Wall
open Knot.Geometry Knot.Winding Knot.Stem.Trace

theorem slot_single (C : ClassicalProjection) (k : C.KnotLift) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (s : Solo C.f t) (z : ℝ) (l : z < k.height t) :
    ∃ x : C.Complement k, x.val = (C.f t,z) ∧ SoloAt C k x (t : Clock) := by
  have clear : (C.f t,z) ∈ Knot.Sheets.missing C k := by
    rintro ⟨a,e⟩
    obtain ⟨u,hu,rfl⟩ := AddCircle.eq_coe_Ico a
    rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self hu)] at e
    obtain ⟨f,h⟩ := Prod.mk.inj e
    exact l.ne (h.symm.trans (congrArg k.height (s u (Ico_subset_Icc_self hu) f)))
  refine ⟨⟨_,clear⟩,rfl,?_,?_⟩
  · unfold Above foot level
    rw [C.projection.spaceCurve_apply k (Ioo_subset_Icc_self ht)]
    exact ⟨rfl,l⟩
  rintro a ⟨e,_⟩
  obtain ⟨u,hu,rfl⟩ := AddCircle.eq_coe_Ico a
  unfold foot at e
  rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self hu)] at e
  exact congrArg (fun v : ℝ => (v : Clock)) (s u (Ico_subset_Icc_self hu) e)

theorem slot_inside (C : ClassicalProjection) {j : ℕ} (hj : j ≤ Fintype.card C.Site * 2)
    {t : ℝ} (ht : t ∈ C.projection.slot j) : t ∈ Ioo (0:ℝ) 1 := by
  change j ≤ Fintype.card C.projection.Site * 2 at hj
  have ha : 0 ≤ C.projection.lower j := by
    unfold Projection.lower
    split
    · exact le_rfl
    exact (C.projection.interior (j-1) (by omega)).1.le
  have hb : C.projection.upper j ≤ 1 := by
    unfold Projection.upper
    split
    · exact (C.projection.interior j (by assumption)).2.le
    exact le_rfl
  exact ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩

end Knot.Wall
