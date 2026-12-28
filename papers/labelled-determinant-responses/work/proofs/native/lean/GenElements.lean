module
public import GenBottom
public import WBottom

@[expose] public section
noncomputable section
namespace Knot.Sheets.Relay
open Set Metric Filter Topology unitInterval Knot.Geometry Knot.Winding Knot.Stem.Trace

variable {C : ClassicalProjection} {k : C.KnotLift} {h : ℝ}
variable (w : High C k h) (H : Subgroup (C.PiOne k (roof w 0)))

/-- Every based loop class belongs to any subgroup containing the actual
positive-normal meridian circles at all interior single-strand times. -/
theorem by_elements (test : ∀ t ∈ Ioo (0:ℝ) 1, ∀ (r : ℝ) (a : Safe C t r),
    element w ⟨(t,r),a⟩ ∈ H) : H = ⊤ := by
  apply by_bottom w H
  intro t ht r a z hz
  obtain ⟨x,y,g,e,f,i,j,q⟩ := bottom w ⟨(t,r),a⟩ z hz
  exact ⟨x,y,g,e,f,i,j,q ▸ test t ht r a⟩

theorem slot_of_solo (p : Projection) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (a : Solo p.f t) :
    ∃ j ≤ Fintype.card p.Site * 2, t ∈ p.slot j := by
  classical
  let n := Fintype.card p.Site * 2
  have nt (j : ℕ) (hj : j < n) : t ≠ p.time j := by
    intro eq
    subst t
    obtain ⟨i,hj'|hj'⟩ := p.trace.occurs j hj
    · subst j
      change Solo p.f (p.time (p.visits.left i)) at a
      rw [p.left_time] at a
      exact i.property.2.1.ne' (a _ ⟨(i.property.1.trans i.property.2.1).le,
        i.property.2.2.1.le⟩ i.property.2.2.2.symm)
    subst j
    change Solo p.f (p.time (p.visits.right i)) at a
    rw [p.right_time] at a
    exact i.property.2.1.ne (a _ ⟨i.property.1.le,
      (i.property.2.1.trans i.property.2.2.1).le⟩ i.property.2.2.2)
  have ex : ∃ j : ℕ, j = n ∨ t < p.time j := ⟨n,Or.inl rfl⟩
  have hn : Nat.find ex ≤ n := Nat.find_min' ex (Or.inl rfl)
  refine ⟨_,hn,?_⟩
  rw [Projection.slot,Projection.lower,Projection.upper]
  constructor
  · split
    · exact ht.1
    have d : Nat.find ex - 1 < Nat.find ex := by omega
    exact (not_lt.mp (fun e => Nat.find_min ex d (Or.inr e))).lt_of_ne
      (nt _ (d.trans_le hn)).symm
  split
  · rename_i e
    exact (Nat.find_spec ex).resolve_left e.ne
  exact ht.2

abbrev Slot (C : ClassicalProjection) := Fin (Fintype.card C.Site * 2 + 1)

def meridian (j : Slot C) : C.PiOne k (roof w 0) :=
  (slot_exists w j.val (Nat.le_of_lt_succ j.isLt)).choose

theorem meridian_eq {j : Slot C} {t : ℝ} (ht : t ∈ C.projection.slot j.val)
    {r : ℝ} (a : Safe C t r) : element w ⟨(t,r),a⟩ = meridian w j :=
  (slot_exists w _ (Nat.le_of_lt_succ j.isLt)).choose_spec.2 _ ht _ a

theorem by_slots (test : ∀ j : Slot C, meridian w j ∈ H) : H = ⊤ := by
  apply by_elements w H
  intro t ht r a
  obtain ⟨j,hj,b⟩ := slot_of_solo C.projection ht a.1
  rw [meridian_eq w (j:=⟨j,Nat.lt_succ_of_le hj⟩) b a]
  exact test _

/-- Unconditional finite generation by based meridian circles. The seam is still
represented on both sides in this generating list, even for a crossing-free drawing. -/
theorem meridians_generate : Subgroup.closure (Set.range (meridian w)) = ⊤ :=
  by_slots w _ (fun _ => Subgroup.subset_closure (mem_range_self _))

end Knot.Sheets.Relay
