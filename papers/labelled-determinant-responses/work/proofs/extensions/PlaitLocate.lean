module

public import PlaitRows
@[expose] public section
noncomputable section
namespace Extremal
open Set Real

def On (r : Row) (x y t : ℝ) :=
  (t = x ∧ y = r.B) ∨ (t = 7-x ∧ y = 3) ∨
  (t = 8+x ∧ y = r.D) ∨ (t = 15-x ∧ y = r.A)

def Cap (k y t : ℝ) := t-k ∈ Icc (0:ℝ) 1 ∧ wave 1 (t-k) = y

theorem wave_inj {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (h : wave 1 x = wave 1 y) : x = y := by
  have bound (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : π*z ∈ Icc (0:ℝ) π :=
    ⟨mul_nonneg pi_pos.le hz.1, mul_le_of_le_one_right pi_pos.le hz.2⟩
  simp only [wave,Nat.cast_one,one_mul] at h
  exact mul_left_cancel₀ pi_ne_zero (strictAntiOn_cos.injOn (bound x hx) (bound y hy) h)

theorem cap_unique {k y s t : ℝ} (hs : Cap k y s) (ht : Cap k y t) : s = t :=
  by linarith [wave_inj hs.1 ht.1 (hs.2.trans ht.2.symm)]

def spot (q : ℕ) (x y t : ℝ) :=
  if x < 0 then
    if 0 < y then Cap 7 (y-2) t else Cap 15 (y+2) t
  else if 3 < x then
    if 0 < y then Cap 3 (2-y) t else Cap 11 (if Even q then y+2 else -(y+2)) t
  else On (strips q x) x y t

theorem visible (q : ℕ) (t : ℝ) (ht : 0 ≤ t) (hu : t < 16) :
    spot q (f q (t/16)).1 (f q (t/16)).2 t := by
  unfold f
  have high (z : ℝ) : wave 1 z ≤ 1 := cos_le_one _
  have low (z : ℝ) : -1 ≤ wave 1 z := neg_one_le_cos _
  rcases le_or_gt t 3 with h|h
  · rw [(rows q t ⟨ht,h⟩).1]
    simp [spot,not_lt.mpr ht,not_lt.mpr h,On]
  rcases lt_or_ge t 4 with b|b
  · rw [at_cell q 3 (by decide) t (t-3) (by norm_num) (by linarith) (by linarith)]
    simp only [cell,arc,ite_false,Bool.false_eq_true]
    have h3 : 3 < 3+1*(t-3)+(-1)*(t-3)^2 := by nlinarith
    have hy : 0 < 2+(-1)*wave 1 (t-3) := by linarith [high (t-3)]
    rw [spot,ite_eq_right (by linarith),ite_eq_left h3,ite_eq_left hy]
    exact ⟨⟨by linarith, by linarith⟩,by ring⟩
  rcases le_or_gt t 7 with c|c
  · have hx : 7-t ∈ Icc (0:ℝ) 3 := ⟨by linarith,by linarith⟩
    have eq := (rows q (7-t) hx).2.1
    rw [show (7:ℝ)-(7-t)=t by ring] at eq
    rw [eq]
    rw [spot,ite_eq_right (not_lt.mpr hx.1),ite_eq_right (not_lt.mpr hx.2)]
    exact Or.inr (Or.inl ⟨by ring,rfl⟩)
  rcases lt_or_ge t 8 with d|d
  · rw [at_cell q 7 (by decide) t (t-7) (by norm_num) (by linarith) (by linarith)]
    simp only [cell,arc,ite_false,Bool.false_eq_true]
    have hx : 0+(-1)*(t-7)+1*(t-7)^2 < 0 := by nlinarith
    have hy : 0 < 2+1*wave 1 (t-7) := by linarith [low (t-7)]
    rw [spot,ite_eq_left hx,ite_eq_left hy]
    exact ⟨⟨by linarith,by linarith⟩,by ring⟩
  rcases le_or_gt t 11 with e|e
  · have hx : t-8 ∈ Icc (0:ℝ) 3 := ⟨by linarith,by linarith⟩
    have eq := (rows q (t-8) hx).2.2.1
    rw [show (8:ℝ)+(t-8)=t by ring] at eq
    rw [eq]
    rw [spot,ite_eq_right (not_lt.mpr hx.1),ite_eq_right (not_lt.mpr hx.2)]
    exact Or.inr (Or.inr (Or.inl ⟨by ring,rfl⟩))
  rcases lt_or_ge t 12 with h12|h12
  · rw [at_cell q 11 (by decide) t (t-11) (by norm_num) (by linarith) (by linarith)]
    simp only [cell,arc,ite_false,Bool.false_eq_true]
    have h3 : 3 < 3+1*(t-11)+(-1)*(t-11)^2 := by nlinarith
    have hy : ¬ 0 < -2+(if Even q then 1 else -1)*wave 1 (t-11) := by
      split <;> linarith [high (t-11),low (t-11)]
    rw [spot,ite_eq_right (by linarith),ite_eq_left h3,ite_eq_right hy]
    exact ⟨⟨by linarith,by linarith⟩,by split <;> ring⟩
  rcases le_or_gt t 15 with g|g
  · have hx : 15-t ∈ Icc (0:ℝ) 3 := ⟨by linarith,by linarith⟩
    have eq := (rows q (15-t) hx).2.2.2
    rw [show (15:ℝ)-(15-t)=t by ring] at eq
    rw [eq]
    rw [spot,ite_eq_right (not_lt.mpr hx.1),ite_eq_right (not_lt.mpr hx.2)]
    exact Or.inr (Or.inr (Or.inr ⟨by ring,rfl⟩))
  rw [at_cell q 15 (by decide) t (t-15) (by norm_num) (by linarith) (by linarith)]
  simp only [cell,arc,ite_false,Bool.false_eq_true]
  have hx : 0+(-1)*(t-15)+1*(t-15)^2 < 0 := by nlinarith
  have hy : ¬ 0 < -2+1*wave 1 (t-15) := by linarith [high (t-15)]
  rw [spot,ite_eq_left hx,ite_eq_right hy]
  exact ⟨⟨by linarith,by linarith⟩,by ring⟩

theorem shared {q : ℕ} {x y s t : ℝ} (hs : spot q x y s) (ht : spot q x y t) (ne : s ≠ t) :
    x ∈ Icc (0:ℝ) 3 ∧ On (strips q x) x y s ∧ On (strips q x) x y t := by
  unfold spot at hs ht
  by_cases h : x < 0
  · rw [ite_eq_left h] at hs ht
    by_cases e : 0 < y <;> simp only [e,ite_false,ite_true] at hs ht <;>
      exact False.elim (ne (cap_unique hs ht))
  rw [ite_eq_right h] at hs ht
  by_cases a : 3 < x
  · rw [ite_eq_left a] at hs ht
    by_cases e : 0 < y <;> simp only [e,ite_false,ite_true] at hs ht <;>
      exact False.elim (ne (cap_unique hs ht))
  rw [ite_eq_right a] at hs ht
  exact ⟨⟨le_of_not_gt h,le_of_not_gt a⟩,hs,ht⟩
end Extremal
end
