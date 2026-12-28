module

public import Knot.AxisSolo
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


/-! A regular differentiable projection admits local samples on *all*
the arcs after a single orientation-preserving coordinate shear. The
normal side of each horizontal marker is determined by the sign of the
sheared vertical derivative. This concerns local markers only.
Continuity of the two sides along an arc and corner routes are separate. -/
noncomputable section
namespace Knot.Geometry.Projection
open Set Filter Topology Winding

variable (p : Projection)

/-- A transverse vertical derivative gives a strict level crossing. -/
theorem transverse {f : ℝ → Pt} {t d : ℝ}
    (h : HasDerivAt (fun u => (f u).2) d t) (h' : d ≠ 0) : Transverse f t := by
  rcases lt_or_gt_of_ne h' with e|e
  · right
    have a := h.tendsto_slope.eventually (eventually_lt_nhds e)
    rw [eventually_nhdsWithin_iff] at a
    filter_upwards [a] with u b
    simp only [slope_def_field,div_neg_iff,sub_pos,sub_neg,mem_compl_iff,mem_singleton_iff] at b
    exact ⟨fun q => ((b q.ne).resolve_right (fun z => q.not_gt z.2)).1,
      fun q => ((b q.ne').resolve_left (fun z => q.not_gt z.2)).1⟩
  · left
    have a := h.tendsto_slope.eventually (eventually_gt_nhds e)
    rw [eventually_nhdsWithin_iff] at a
    filter_upwards [a] with u b
    simp only [slope_def_field,div_pos_iff,sub_pos,sub_neg,mem_compl_iff,mem_singleton_iff] at b
    exact ⟨fun q => ((b q.ne).resolve_left (fun z => q.not_gt z.2)).1,
      fun q => ((b q.ne').resolve_right (fun z => q.not_gt z.2)).1⟩

theorem interior (k : ℕ) (hk : k < Fintype.card p.Site * 2) : p.time k ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨i,h|h⟩ := p.trace.occurs k hk
  · subst k
    exact ⟨p.trace.start i,(p.trace.increasing _ _ (p.trace.visits.ordered i)
      (p.trace.bounded i)).trans (p.trace.finish i)⟩
  · subst k
    exact ⟨(p.trace.start i).trans (p.trace.increasing _ _ (p.trace.visits.ordered i)
      (p.trace.bounded i)),p.trace.finish i⟩

theorem between (k : ℕ) (hk : k ≤ Fintype.card p.Site * 2) :
    ∃ t ∈ Ioo (0:ℝ) 1, (∀ j, j < k → p.time j < t) ∧
      ∀ j, k ≤ j → j < Fintype.card p.Site * 2 → t < p.time j := by
  let a := if k = 0 then 0 else p.time (k-1)
  let b := if k < Fintype.card p.Site * 2 then p.time k else 1
  have ha : 0 ≤ a := by
    unfold a
    split
    · exact le_rfl
    exact (p.interior (k-1) (by omega)).1.le
  have hb : b ≤ 1 := by
    unfold b
    split
    · exact (p.interior k (by assumption)).2.le
    exact le_rfl
  have hab : a < b := by
    unfold a b
    split_ifs with e q q
    · exact (p.interior k q).1
    · exact zero_lt_one
    · exact p.trace.increasing (k-1) k (by omega) q
    · exact (p.interior (k-1) (by omega)).2
  obtain ⟨t,hat,htb⟩ := exists_between hab
  refine ⟨t,⟨ha.trans_lt hat,htb.trans_le hb⟩,?_,?_⟩
  · intro j h
    apply lt_of_le_of_lt _ hat
    unfold a
    rw [ite_eq_right (by omega : k ≠ 0)]
    rcases (show j ≤ k-1 by omega).eq_or_lt with e|e
    · rw [e]
    exact (p.trace.increasing j _ e (by omega)).le
  · intro j h hj
    apply lt_of_lt_of_le htb
    unfold b
    rw [ite_eq_left (h.trans_lt hj)]
    rcases h.eq_or_lt with e|e
    · rw [e]
    exact (p.trace.increasing _ _ e hj).le

theorem common_shear {ι : Type} [Finite ι] (x y : ι → ℝ) (h : ∀ i, x i ≠ 0 ∨ y i ≠ 0) :
    ∃ w : ℝ, ∀ i, y i + w * x i ≠ 0 := by
  obtain ⟨w,hw⟩ := (finite_range (fun i => -y i / x i)).exists_notMem
  refine ⟨w,fun i he => ?_⟩
  by_cases hx : x i = 0
  · simp [hx] at he
    exact (h i).resolve_left (not_not.mpr hx) he
  exact hw ⟨i,(div_eq_iff hx).mpr (by linarith)⟩

structure Regular where
  dx : ℝ → ℝ
  dy : ℝ → ℝ
  fst : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun u => (p.f u).1) (dx t) t
  snd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun u => (p.f u).2) (dy t) t
  regular : ∀ t ∈ Ioo (0:ℝ) 1, dx t ≠ 0 ∨ dy t ≠ 0

theorem samples_of_regular (D : p.Regular) :
    ∃ (w : ℝ) (s : Samples (p.sheared w)), ∀ k, k ≤ Fintype.card p.Site * 2 →
      let t := s.time k
      D.dy t + w * D.dx t ≠ 0 ∧ (s.flip k = true ↔ D.dy t + w * D.dx t < 0) := by
  let N := Fintype.card p.Site * 2
  choose z hz he using (fun i : Fin (N+1) => p.between i.val (Nat.le_of_lt_succ i.isLt))
  obtain ⟨w,hw⟩ := common_shear (D.dx ∘ z) (D.dy ∘ z) (fun i => D.regular _ (hz i))
  let t (k : ℕ) := if h : k ≤ N then z ⟨k,Nat.lt_succ_of_le h⟩ else 0
  have all (k : ℕ) (hk : k ≤ N) : t k ∈ Ioo (0:ℝ) 1 ∧
      (∀ j, j < k → p.time j < t k) ∧
      (∀ j, k ≤ j → j < N → t k < p.time j) ∧ D.dy (t k) + w * D.dx (t k) ≠ 0 := by
    let i : Fin (N+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    simp only [t,dite_eq_left hk]
    exact ⟨hz i,(he i).1,(he i).2,hw i⟩
  refine ⟨w,⟨t,fun k hk => (all k hk).1,fun k hk => (all k hk).2.1,
    fun k hk => (all k hk).2.2.1,?_,?_,fun k => decide (D.dy (t k) + w * D.dx (t k) < 0)⟩,?_⟩
  · intro k hk
    have a := all k hk
    exact p.solo_shear w (p.solo k hk a.1.1 a.1.2 a.2.1 a.2.2.1)
  · intro k hk
    have a := all k hk
    exact transverse ((D.snd _ a.1).add ((D.fst _ a.1).const_mul w)) a.2.2.2
  · intro k hk
    exact ⟨(all k hk).2.2.2,decide_eq_true_iff⟩

end Knot.Geometry.Projection
