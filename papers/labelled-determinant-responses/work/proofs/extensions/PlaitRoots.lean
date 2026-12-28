module
public import PlaitLocate
public import PlaitTimes
@[expose] public section
noncomputable section
namespace Extremal
open Set Real

theorem wave_bounds (q : ℕ) (x : ℝ) : -1 ≤ wave q x ∧ wave q x ≤ 1 :=
  ⟨neg_one_le_cos _,cos_le_one _⟩

theorem wave_one {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) (hx : wave 1 x = 0) : x = 1/2 := by
  apply wave_inj h (by norm_num)
  rw [hx]
  norm_num [wave,show π*(1/2) = π/2 by ring]

theorem roots {q : ℕ} (hq : 0 < q) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) (hx : wave q x = 0) :
    ∃ i : Fin q, root i = x := by
  obtain ⟨k,hk⟩ := cos_eq_zero_iff.mp hx
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have e : (q:ℝ)*x = (k:ℝ)+1/2 := by
    apply mul_right_cancel₀ pi_ne_zero
    linarith
  have lo : 0 ≤ k := by
    by_contra hn
    have hm : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_nonneg hq'.le h.1]
  have cast : (k.toNat:ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg lo
  have hi : k.toNat < q := by
    exact_mod_cast (show (k.toNat:ℝ) < q by linarith [mul_le_of_le_one_right hq'.le h.2])
  refine ⟨⟨k.toNat,hi⟩,?_⟩
  unfold root
  apply (div_eq_iff hq'.ne').2
  dsimp only
  linarith

theorem root_jet {q : ℕ} (hq : 0 < q) (i : Fin q) :
    root i ∈ Icc (0:ℝ) 1 ∧ wave q (root i) = 0 ∧
    slope q (root i) = -(q*π)*(if Even i.val then 1 else -1) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hi : (i.val : ℝ)+1 ≤ q := by exact_mod_cast i.isLt
  have e : (q:ℝ)*π*root i = π/2 + i.val*π := by
    unfold root
    field_simp
    ring
  refine ⟨⟨by unfold root; positivity, (div_le_one hq').2 (by linarith)⟩,?_⟩
  simp [wave,slope,e,cos_add_nat_mul_pi,sin_add_nat_mul_pi,neg_one_pow_eq_ite]

theorem crossing_options {r : Row} {x y s t : ℝ} (hx : x ∈ Icc (0:ℝ) 3)
    (hs : On r x y s) (ht : On r x y t) (hlt : s < t)
    (hb : r.B < 3) (hd : r.D < 3) (ha : r.A < 3) :
    (s = x ∧ t = 8+x ∧ r.B = r.D) ∨ (s = x ∧ t = 15-x ∧ r.B = r.A) ∨
    (s = 8+x ∧ t = 15-x ∧ r.D = r.A) := by
  obtain ⟨l,u⟩ := hx
  rcases hs with (⟨i,h⟩|⟨i,h⟩|⟨i,h⟩|⟨i,h⟩) <;>
    rcases ht with (⟨j,k⟩|⟨j,k⟩|⟨j,k⟩|⟨j,k⟩) <;>
    first | exact Or.inl ⟨i,j,h.symm.trans k⟩
          | exact Or.inr (Or.inl ⟨i,j,h.symm.trans k⟩)
          | exact Or.inr (Or.inr ⟨i,j,h.symm.trans k⟩)
          | linarith

theorem ordinary_only {q : ℕ} {x y s t : ℝ} (hx : x ∈ Icc (0:ℝ) 3)
    (hs : On (ordinary q x) x y s) (ht : On (ordinary q x) x y t) (hlt : s < t) :
    s = 8+x ∧ t = 15-x ∧ wave q x = 0 := by
  obtain ⟨l,u⟩ := wave_bounds q x
  have h := crossing_options hx hs ht hlt (by norm_num [ordinary])
    (by simp only [ordinary]; linarith) (by simp only [ordinary]; linarith)
  simp only [ordinary] at h
  rcases h with ⟨i,j,e⟩ | ⟨i,j,e⟩ | ⟨i,j,e⟩
  · linarith
  · linarith
  · exact ⟨i,j,by linarith⟩

end Extremal
end
