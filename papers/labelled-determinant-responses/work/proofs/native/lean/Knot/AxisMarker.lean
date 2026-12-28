module

public import Knot.AxisAtlas
public import Knot.ContinuousRay

@[expose] public section


/-! Horizontal markers lie in the appropriate ray slices. The side
of an oriented tangent is fixed by its vertical derivative. -/
noncomputable section
namespace Knot.Geometry.Samples
open Winding Set Filter Topology

theorem positive_marker (p d : Pt) (a b : Bool) (hd : d.2 ≠ 0) (ha : a = true ↔ d.2 < 0)
    {ε : ℝ} (he : 0 < ε) :
    positive b d (marker p ε (b ^^ a) - p) := by
  have xyz : a = false → 0 < d.2 := by
    intro h
    exact lt_of_le_of_ne (not_lt.mp (fun e => Bool.false_ne_true (h.symm.trans (ha.mpr e)))) hd.symm
  cases a
  · have ep := mul_pos (xyz rfl) he
    cases b <;> simp [positive,cross,marker] <;> linarith
  · have en := mul_neg_of_neg_of_pos (ha.mp rfl) he
    cases b <;> simp [positive,cross,marker] <;> linarith

theorem clear_marker {f : ℝ → Pt} {t : ℝ} {δ ε : ℝ}
    (h : ∀ u ∈ Icc (0:ℝ) 1, (f u).2 = (f t).2 → u ≠ t →
      δ ≤ |(f u).1 - (f t).1|) (he : ε ∈ Ioo 0 δ) (b : Bool) :
    Ray f (f t) (marker (f t) ε b) := by
  intro r hr u hu e
  have pos := mul_pos hr.1 he.1
  have small := lt_of_le_of_lt (mul_le_of_le_one_left he.1.le hr.2) he.2
  have ey : (f u).2 = (f t).2 := by
    rw [e]
    simp [marker]
  have ex : (f u).1 - (f t).1 = if b then -(r*ε) else r*ε := by
    rw [e]
    cases b <;> simp [marker]
  have ne : u ≠ t := by
    intro a
    rw [a,sub_self] at ex
    split at ex <;> linarith
  have low := h u hu ey ne
  rw [ex] at low
  split at low <;> simp [abs_of_pos pos] at low <;> linarith

variable {ι : Type} [Fintype ι] {g : Trace ι} (s : Samples g) (D : ℝ → Pt)

theorem membership (good : ∀ k, k ≤ Fintype.card ι * 2 →
    (D (s.time k)).2 ≠ 0 ∧ (s.flip k = true ↔ (D (s.time k)).2 < 0)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k, k ≤ Fintype.card ι * 2 →
      ∀ b, s.sides ε k b ∈ slice g.f D b (s.time k) := by
  apply (eventually_all_finite (finite_Iic (Fintype.card ι * 2))).mpr
  intro k hk
  obtain ⟨δ,hδ,hd⟩ := near_level g.continuous (s.solo k hk) (s.trans k hk)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  intro b
  simp only [sides,ite_eq_left (show k ≤ Fintype.card ι * 2 from hk)]
  exact ⟨positive_marker _ _ _ _ (good k hk).1 (good k hk).2 hε.1,clear_marker hd hε _⟩

end Knot.Geometry.Samples
