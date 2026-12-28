module

public import Plait
@[expose] public section
noncomputable section
namespace Extremal
open Set Topology

def sector (m : ℤ) (j : ℕ) := Icc ((m:ℝ)+j/16) ((m:ℝ)+(j+1)/16)

theorem local_jet (q : ℕ) (m : ℤ) {j : ℕ} (hj : j < 16) (t : ℝ) (ht : t ∈ sector m j) :
    eval q t = cell q j (16*(t-m)-j) := by
  have u : 16*(t-m)-j ∈ Icc (0:ℝ) 1 := by
    obtain ⟨a,b⟩ := ht
    constructor <;> linarith
  have h := chart q hj u
  rw [show ((j:ℝ)+(16*(t-m)-j))/16 = t-m by ring] at h
  simpa only [eval,sub_eq_add_neg,← Int.cast_neg, Int.fract_add_intCast] using h

def speed (q : ℕ) (t : ℝ) : XY := (16:ℝ) • (eval q t).2

theorem sector_diff (q : ℕ) (m : ℤ) {j : ℕ} (hj : j < 16) (t : ℝ) (ht : t ∈ sector m j) :
    HasDerivWithinAt (f q) (speed q t) (sector m j) t ∧
    ContinuousWithinAt (speed q) (sector m j) t := by
  let u (s : ℝ) := 16*(s-m)-j
  have hu : HasDerivAt u 16 t := by
    simpa [u] using ((((hasDerivAt_id' t).sub_const (m:ℝ)).const_mul 16).sub_const (j:ℝ))
  obtain ⟨d,c⟩ := cell_diff q hj (u t)
  have h (s : ℝ) (hs : s ∈ sector m j) : eval q s = cell q j (u s) := local_jet q m hj s hs
  constructor
  · unfold speed
    rw [h t ht]
    exact (d.scomp t hu).hasDerivWithinAt.congr
      (fun s hs => congrArg Prod.fst (h s hs)) (congrArg Prod.fst (h t ht))
  · have hc : Continuous (fun s => (16:ℝ) • (cell q j (u s)).2) :=
      (continuous_const (y := (16:ℝ))).smul (c.comp (show Continuous u by unfold u; fun_prop))
    exact hc.continuousWithinAt.congr (fun s hs => by simp [speed,h s hs]) (by simp [speed,h t ht])

theorem sector_cover (t : ℝ) :
    ∃ (m : ℤ) (j : ℕ) (n : ℤ) (k : ℕ), j < 16 ∧ k < 16 ∧
      t ∈ sector m j ∧ t ∈ sector n k ∧ sector m j ∪ sector n k ∈ 𝓝 t := by
  let m : ℤ := ⌊t⌋
  let j : ℕ := ⌊16 * Int.fract t⌋₊
  have e : (m:ℝ) + Int.fract t = t := Int.floor_add_fract t
  have a : (j:ℝ) ≤ 16 * Int.fract t := Nat.floor_le (mul_nonneg (by norm_num) (Int.fract_nonneg t))
  have b : 16 * Int.fract t < j + 1 := Nat.lt_floor_add_one _
  have hj : j < 16 := by exact_mod_cast (show (j:ℝ)<16 by linarith [Int.fract_lt_one t])
  have cover : ∃ (n : ℤ) (k : ℕ), k < 16 ∧ (n:ℝ)+k/16 < t ∧ t ≤ (n:ℝ)+(k+1)/16 := by
    rcases a.eq_or_lt with h|h
    · by_cases hz : j = 0
      · refine ⟨m-1,15,by decide,?_⟩
        rw [hz] at h
        push_cast at h ⊢
        constructor <;> linarith
      · have step : ((j-1:ℕ):ℝ) = j-1 := Nat.cast_sub (by omega) |>.trans (by simp)
        exact ⟨m,j-1,by omega,by linarith,by linarith⟩
    · exact ⟨m,j,hj,by linarith,by linarith⟩
  obtain ⟨n,k,hk,low,up⟩ := cover
  refine ⟨m,j,n,k,hj,hk,⟨by linarith,by linarith⟩,⟨low.le,up⟩,?_⟩
  apply Filter.mem_of_superset (Ioo_mem_nhds low (show t < (m:ℝ)+(j+1)/16 by linarith))
  rintro s ⟨u,v⟩
  rcases le_total t s with h|h
  · exact Or.inl ⟨by linarith,v.le⟩
  · exact Or.inr ⟨u.le,h.trans up⟩

theorem derivative (q : ℕ) (t : ℝ) :
    HasDerivAt (f q) (speed q t) t ∧ ContinuousAt (speed q) t := by
  obtain ⟨m,j,n,k,hj,hk,h,g,u⟩ := sector_cover t
  obtain ⟨d,c⟩ := sector_diff q m hj t h
  obtain ⟨e,b⟩ := sector_diff q n hk t g
  exact ⟨(d.union e).hasDerivAt u,(c.union b).continuousAt u⟩

theorem smooth (q : ℕ) : ContDiff ℝ 1 (f q) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (derivative q t).1.differentiableAt,?_⟩
  rw [show deriv (f q) = speed q from funext fun t => (derivative q t).1.deriv]
  exact continuous_iff_continuousAt.mpr fun t => (derivative q t).2

theorem immersion (q : ℕ) (t : ℝ) : deriv (f q) t ≠ 0 := by
  obtain ⟨m,j,_,_,hj,_,h,_⟩ := sector_cover t
  rw [(derivative q t).1.deriv,speed,local_jet q m hj t h]
  exact smul_ne_zero (by norm_num) (regular q hj _)

end Extremal
end

