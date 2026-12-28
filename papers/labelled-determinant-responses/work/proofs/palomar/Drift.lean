module
public import Knot.Protocol

@[expose] public section

/-! The binary response on the radical, without an idempotent completion. -/
noncomputable section
namespace Knot.Drift
open Knot.Count Knot.Response Module Knot.Cut Knot.Readings
variable {ι : Type} [Fintype ι] {A : ι → ι → F} {D : (ι → F) → ℕ}

/-- Graph-only test. On a presented graph every cut is even. -/
def delta (A : ι → ι → F) : ℕ := by
  exact @ite ℕ (∃ v : ι → F, Cut.Kernel A v ∧ Cut.cut A v ≠ 0)
    (Classical.propDecidable _) 1 0

theorem delta_le_one (A : ι → ι → F) : delta A ≤ 1 := by
  unfold delta
  split <;> decide

theorem kernel_iff (v : ι → F) : Kernel A v ↔ v ∈ (adj A).ker := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

def bit (D : (ι → F) → ℕ) (x : ι → F) : F := red (Bracket.code (D x))

variable [DecidableEq ι]

/-- Generalize Readings.realize_slope by taking evenness from the row identity. -/
theorem slope (hd : Presented A D) : Slope A (bit D) := by
  intro x i
  have hr := Pairs.row (valid_of_presented hd x) i
  simp only [Pairs.coeff, coeff_lift, mask_empty, add_zero, mask_singleton,
    Finset.sum_add_distrib] at hr
  have h : (∑ j, twice (A i j * x i)) = 0 := by
    rw [← map_sum, ← Finset.sum_mul, OffRoot.even hd i, zero_mul, map_zero]
  change twice (red ((Bracket.code ∘ D) (x + Pi.single i 1)) -
    red ((Bracket.code ∘ D) x)) = _
  rw [← map_sub, double_red, ← hr, h, add_zero, map_sum]

theorem integrate (hd : Presented A D) (v : ι → F) :
    twice (bit D v - bit D 0) = cut A v :=
  cut_of_slope A _ (Universal.symmetric hd) (Universal.loopless hd)
    (OffRoot.even hd) (slope hd) v

/-- A radical shift has the same binary effect in every context. -/
theorem translate (hd : Presented A D) (x v : ι → F) (hv : Kernel A v) :
    bit D (x + v) - bit D x = bit D v - bit D 0 := by
  have h := polar A (Universal.symmetric hd) (OffRoot.even hd) x v
  simp only [hv _, mul_zero, Finset.sum_const_zero, map_zero] at h
  apply twice_inj
  rw [← sub_sub_sub_cancel_right (bit D (x + v)) (bit D x) (bit D 0),
    map_sub, integrate hd, integrate hd, integrate hd]
  exact sub_eq_zero.mp h

theorem low_iff (hd : Presented A D) (u v : ι → F) :
    low D u = low D v ↔ Cut.Kernel A (u - v) ∧ Cut.cut A (u - v) = 0 := by
  have changeBase (t : ι → F) : v + t + (u - v) = u + t := by
    rw [add_right_comm, add_sub_cancel]
  constructor
  · intro e
    have eq (t : ι → F) : bit D (u + t) = bit D (v + t) := by
      let s := Finset.univ.filter (fun i => t i = 1)
      have em : mask s = t := by
        funext i
        simp only [mask, s, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (show ∀ a : F, (if a = 1 then 1 else 0) = a by decide) _
      rw [← em]
      exact congrFun e s
    have e0 : bit D u = bit D v := by simpa using eq 0
    have hk : Kernel A (u - v) := by
      intro i
      have d := slope hd u i
      rw [e0, eq (Pi.single i 1), slope hd v i] at d
      have s := twice_inj (add_left_cancel d)
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, s, sub_self]
    refine ⟨hk, ?_⟩
    rw [← integrate hd, ← translate hd v _ hk, add_sub_cancel, e0, sub_self, map_zero]
  · rintro ⟨hk, hc⟩
    funext s
    have h := translate hd (v + mask s) _ hk
    rw [changeBase] at h
    apply sub_eq_zero.mp
    change bit D (u + mask s) - bit D (v + mask s) = 0
    apply twice_inj
    rw [h, integrate hd, hc, map_zero]

/-- Restrict the based binary response to the radical. -/
def form (hd : Presented A D) : (adj A).ker →ₗ[F] F where
  toFun v := bit D v - bit D 0
  map_add' u v := by
    change bit D (u.val + v.val) - bit D 0 = _
    rw [← sub_add_sub_cancel _ (bit D u.val), translate hd _ _ ((kernel_iff _).mpr v.property)]
    exact add_comm _ _
  map_smul' c v := by
    rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) c with rfl | rfl <;> simp

theorem form_zero (hd : Presented A D) (u : (adj A).ker) :
    form hd u = 0 ↔ cut A u.val = 0 := by
  rw [← integrate hd, ← twice_inj.eq_iff (a := form hd u), map_zero]
  rfl

/-- The periods, viewed in the whole space of sign vectors. -/
def P (hd : Presented A D) : Submodule F (ι → F) :=
  (form hd).ker.map (adj A).ker.subtype

theorem mem_period (hd : Presented A D) (u : ι → F) :
    u ∈ P hd ↔ Kernel A u ∧ cut A u = 0 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(kernel_iff _).mpr w.property, (form_zero hd w).mp (LinearMap.mem_ker.mp hw)⟩
  · rintro ⟨hk,hc⟩
    exact ⟨⟨u, (kernel_iff _).mp hk⟩, LinearMap.mem_ker.mpr ((form_zero hd _).mpr hc), rfl⟩

theorem low_iff_period (hd : Presented A D) (u v : ι → F) :
    low D u = low D v ↔ u - v ∈ P hd :=
  (low_iff hd u v).trans (mem_period hd _).symm

theorem period_le (hd : Presented A D) : P hd ≤ (adj A).ker :=
  fun v hv => (kernel_iff _).mp ((mem_period hd v).mp hv).1

theorem rank_form (hd : Presented A D) : finrank F (form hd).range = delta A := by
  unfold delta
  split
  · next h =>
      obtain ⟨u,hk,hn⟩ := h
      let w : (adj A).ker := ⟨u, (kernel_iff _).mp hk⟩
      have n : form hd w ≠ 0 := mt (form_zero hd w).mp hn
      have top : (form hd).range = ⊤ := by
        apply LinearMap.range_eq_top.mpr
        intro c
        by_cases h : c = 0
        · exact ⟨0, (map_zero _).trans h.symm⟩
        exact ⟨w, (show ∀ a b : F, a ≠ 0 → b ≠ 0 → a = b by decide) _ _ n h⟩
      rw [top]
      simp
  · next h =>
      have bot : (form hd).range = ⊥ := by
        apply LinearMap.range_eq_bot.mpr
        apply LinearMap.ext
        intro u
        exact (form_zero hd u).mpr (by
          by_contra hn
          exact h ⟨u, (kernel_iff _).mpr u.property, hn⟩)
      rw [bot]
      simp

theorem finrank_relation (hd : Presented A D) :
    finrank F (P hd) + delta A = finrank F (adj A).ker := by
  rw [P, Submodule.finrank_map_subtype_eq, ← rank_form hd, add_comm]
  exact (form hd).finrank_range_add_finrank_ker

theorem delta_of_completion (hd : Presented A D) {p : ι → F} (hp : Completion A p) :
    delta A = 0 := by
  unfold delta
  exact ite_eq_right (by
    rintro ⟨v,hv,hn⟩
    exact hn (kernel_cut A p v (Universal.symmetric hd) (Universal.loopless hd) hp hv))

end Knot.Drift
end
