module

public import Knot.ContinuousIndex

@[expose] public section


/-! A regular test segment detects one change of winding. The argument only
requires y levels on opposite sides of a test line, lateral clearance, and
disjointness from the rest of the curve. No differentiability is used. -/
noncomputable section
namespace Knot.Winding
open Count Set Filter Topology

/-- A horizontal test segment crosses just one designated short part of the
drawing. Either order of its endpoints is allowed. -/
structure Cut (f : ℝ → Pt) (s : Bool → Pt) where
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hab : a ≤ b
  hb : b ≤ 1
  level : (s true).2 = (s false).2
  straddle : (f a).2 < (s true).2 ∧ (s true).2 < (f b).2 ∨
    (f b).2 < (s true).2 ∧ (s true).2 < (f a).2
  between :
    (∀ t ∈ Icc a b, (s true).1 < (f t).1 ∧ (f t).1 < (s false).1) ∨
    (∀ t ∈ Icc a b, (s false).1 < (f t).1 ∧ (f t).1 < (s true).1)
  outside : ∀ x ∈ Icc (0:ℝ) 1, x ≤ a ∨ b ≤ x →
    (f x).2 = (s true).2 →
    (f x).1 < min (s false).1 (s true).1 ∨ max (s false).1 (s true).1 < (f x).1

variable {f : ℝ → Pt} {s : Bool → Pt} {a b : ℝ}

def segment (s : Bool → Pt) (t : ℝ) : Pt :=
  ((1-t)*(s true).1 + t*(s false).1, (s true).2)

theorem Cut.avoids (c : Cut f s) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
    (hout : x ≤ c.a ∨ c.b ≤ x) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    f x ≠ segment s t := by
  intro e
  have he : (f x).1 = (1-t)*(s true).1 + t*(s false).1 := congrArg Prod.fst e
  have h₀ := ht.1
  have h₁ := sub_nonneg.mpr ht.2
  rcases c.outside x hx hout (congrArg Prod.snd (a₂ := segment s t) e) with h|h
  · rw [lt_min_iff] at h
    by_cases k : 0 < t
    · nlinarith [mul_lt_mul_of_pos_left h.1 k,mul_le_mul_of_nonneg_left h.2.le h₁]
    · rw [le_antisymm (le_of_not_gt k) h₀] at he; linarith [h.2]
  · rw [max_lt_iff] at h
    by_cases k : 0 < t
    · nlinarith [mul_lt_mul_of_pos_left h.1 k,mul_le_mul_of_nonneg_left h.2.le h₁]
    · rw [le_antisymm (le_of_not_gt k) h₀] at he; linarith [h.2]

theorem Cut.clear (c : Cut f s) (v : Bool) : Clear f (s v) 0 1 := by
  intro x hx e
  by_cases out : x ≤ c.a ∨ c.b ≤ x
  · cases v
    · apply c.avoids x hx out 1 (right_mem_Icc.mpr zero_le_one)
      rw [e]
      simp [segment,c.level]
    · apply c.avoids x hx out 0 (left_mem_Icc.mpr zero_le_one)
      simp [e,segment]
  push Not at out
  have h : x ∈ Icc c.a c.b := ⟨out.1.le,out.2.le⟩
  rcases c.between with g|g <;> obtain ⟨h₁,h₂⟩ := g x h <;> cases v <;>
    rw [e] at h₁ h₂ <;> first | exact lt_irrefl _ h₁ | exact lt_irrefl _ h₂

theorem Cut.outside_wind (c : Cut f s) (hf : Continuous f) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a ≤ b) (e : b ≤ c.a ∨ c.b ≤ a) :
    wind f (s true) a b = wind f (s false) a b := by
  have hc : Continuous (segment s) :=
    ((continuous_const.sub continuous_id |>.mul continuous_const).add
      (continuous_id.mul continuous_const)).prodMk continuous_const
  have h : ∀ t ∈ Icc (0:ℝ) 1, Clear f (segment s t) a b := by
    intro t ht x hx
    apply c.avoids x (Icc_subset_Icc ha hb hx) _ t ht
    exact e.imp (le_trans hx.2) (fun k => le_trans k hx.1)
  have e₀ : segment s 0 = s true := by simp [segment]
  have e₁ : segment s 1 = s false := by simp [segment,c.level]
  simpa only [e₀,e₁] using constant_wind hf hab hc h (Or.inr fun _ _ => rfl)

theorem Cut.cross (c : Cut f s) (hf : Continuous f) :
    wind f (s true) c.a c.b + wind f (s false) c.a c.b = 1 := by
  have ea := left_mem_Icc.mpr c.hab
  rcases c.between with g|g
  · rw [wind_chart hf c.hab (Or.inl fun x hx => (g x hx).1),
      wind_chart hf c.hab (Or.inr (Or.inl fun x hx => (g x hx).2))]
    rcases c.straddle with h|h
    · simp [cut,tag,(g _ ea).1,not_lt.mpr (g _ ea).2.le,not_lt.mpr h.1.le,h.2]
    · simp [cut,tag,(g _ ea).1,not_lt.mpr (g _ ea).2.le,not_lt.mpr h.1.le,h.2]
  · rw [wind_chart hf c.hab (Or.inr (Or.inl fun x hx => (g x hx).2)),
      wind_chart hf c.hab (Or.inl fun x hx => (g x hx).1)]
    rcases c.straddle with h|h
    · simp [cut,tag,(g _ ea).1,not_lt.mpr (g _ ea).2.le,← c.level,not_lt.mpr h.1.le,h.2]
    · simp [cut,tag,(g _ ea).1,not_lt.mpr (g _ ea).2.le,← c.level,not_lt.mpr h.1.le,h.2]

theorem Cut.inside_wind (c : Cut f s) (hf : Continuous f) (ha : 0 ≤ a) (hb : b ≤ 1)
    (h₁ : a ≤ c.a) (h₂ : c.b ≤ b) :
    wind f (s true) a b + wind f (s false) a b = 1 := by
  have split (v : Bool) : wind f (s v) a b =
      wind f (s v) a c.a + wind f (s v) c.a c.b + wind f (s v) c.b b := by
    rw [wind_add hf ((c.clear v).sub ha c.hb) h₁ c.hab,
      wind_add hf ((c.clear v).sub ha hb) (le_trans h₁ c.hab) h₂]
  rw [split true,split false,c.outside_wind hf ha (le_trans c.hab c.hb) h₁ (Or.inl le_rfl),
    c.outside_wind hf (le_trans c.ha c.hab) hb h₂ (Or.inr le_rfl)]
  exact (show ∀ x y z w : F, y + w = 1 → (x+y+z)+(x+w+z) = 1 by decide) _ _ _ _ (c.cross hf)

end Knot.Winding
