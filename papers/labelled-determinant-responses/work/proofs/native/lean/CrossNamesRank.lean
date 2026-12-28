module
public import CrossPresentation

@[expose] public section
noncomputable section
open Set Metric Topology Filter
namespace Knot.Wall.Names
open Knot.Geometry Knot.Winding Knot.Sheets.Lanes Knot.Stem.Trace

variable (p : Projection)

def Window (t : ℝ) (j : ℕ) : Prop :=
  j ≤ Fintype.card p.Site * 2 ∧ t ∈ Ico (p.lower j) (p.upper j)

theorem exists_window {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : ∃ j, Window p t j := by
  classical
  let n := Fintype.card p.Site * 2
  have ex : ∃ j : ℕ, j = n ∨ t < p.time j := ⟨n,Or.inl rfl⟩
  have hn : Nat.find ex ≤ n := Nat.find_min' ex (Or.inl rfl)
  refine ⟨_,hn,?_⟩
  rw [Projection.lower,Projection.upper]
  constructor
  · split
    · exact ht.1
    have d : Nat.find ex - 1 < Nat.find ex := by omega
    exact not_lt.mp (fun e => Nat.find_min ex d (Or.inr e))
  split
  · rename_i e
    exact (Nat.find_spec ex).resolve_left e.ne
  exact ht.2

variable {p : Projection}
theorem ordered {i j : ℕ} (h : i < j) (hj : j ≤ Fintype.card p.Site * 2) :
    p.upper i ≤ p.lower j := by
  rw [Projection.upper,ite_eq_left (h.trans_le hj),Projection.lower,ite_eq_right (by omega : j ≠ 0)]
  rcases (show i ≤ j-1 by omega).eq_or_lt with e|e
  · rw [e]
  exact (p.trace.increasing _ _ e (by omega)).le

theorem window_unique {t : ℝ} {i j : ℕ} (a : Window p t i) (b : Window p t j) : i = j := by
  apply le_antisymm
  · exact le_of_not_gt (fun l => (b.2.2.trans_le (ordered l a.1)).not_ge a.2.1)
  exact le_of_not_gt (fun l => (a.2.2.trans_le (ordered l b.1)).not_ge b.2.1)

theorem in_unit {j : ℕ} {t : ℝ} (a : Window p t j) : t ∈ Ico (0:ℝ) 1 := by
  have hj := a.1
  have ha : 0 ≤ p.lower j := by
    unfold Projection.lower
    split
    · exact le_rfl
    exact (p.interior (j-1) (by omega)).1.le
  have hb : p.upper j ≤ 1 := by
    unfold Projection.upper
    split
    · exact (p.interior j (by assumption)).2.le
    exact le_rfl
  exact ⟨ha.trans a.2.1,a.2.2.trans_le hb⟩

abbrev Dial := AddCircle (1:ℝ)
variable (p)
def rank (x : Dial) : ℕ :=
  (exists_window p (t:=(AddCircle.equivIco (1:ℝ) 0 x).val)
    (by simpa using (AddCircle.equivIco (1:ℝ) 0 x).property)).choose

variable {p}
theorem rank_of {t : ℝ} {j : ℕ} (h : Window p t j) : rank p (t : Dial) = j := by
  have u := in_unit h
  let a := AddCircle.equivIco (1:ℝ) 0 (t : Dial)
  have y : a.val ∈ Ico (0:ℝ) 1 := by simpa using a.property
  have z : a.val = t := AddCircle.equivIco_coe_of_mem (by simpa using u)
  exact window_unique (exists_window p y).choose_spec (z.symm ▸ h)

theorem rank_slot {j : ℕ} (hj : j ≤ Fintype.card p.Site * 2)
    {t : ℝ} (h : t ∈ p.slot j) : rank p (t : Dial) = j :=
  rank_of ⟨hj,Ioo_subset_Ico_self h⟩

theorem rank_time {j : ℕ} (hj : j < Fintype.card p.Site * 2) :
    rank p (p.time j : Dial) = j+1 := by
  have e : p.lower (j+1) = p.time j := by simp [Projection.lower]
  apply rank_of
  refine ⟨hj,?_⟩
  rw [← e]
  exact left_mem_Ico.mpr (p.slot_nonempty _ hj)

theorem rank_zero (p : Projection) : rank p ((0:ℝ) : Dial) = 0 := by
  apply rank_of
  refine ⟨Nat.zero_le _,?_⟩
  simpa [Projection.lower] using left_mem_Ico.mpr (p.slot_nonempty _ (Nat.zero_le _))

end Knot.Wall.Names
