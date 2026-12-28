module
public import Drift

@[expose] public section
/-! A direct version of the vanishing criterion in Tau Ceti's
QuadraticMap.gaussSum_eq_zero_iff (QuadraticForm/Arf/Basic.lean).
The proof works with the actual quaternary cut and binary response. -/
noncomputable section
namespace Knot.Balance
open Count Response
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : ι → ι → F} {D : (ι → F) → ℕ}

def parity (z : F) : ℤ := if z = 0 then 1 else -1

def G (D : (ι → F) → ℕ) : ℤ := ∑ x, parity (Drift.bit D x)

theorem cancel (f : (ι → F) → ℤ) (v : ι → F) (h : ∀ x, f (x+v) = -f x) :
    ∑ x, f x = 0 := by
  have e : (∑ x, -f x) = ∑ x, f x :=
    Fintype.sum_equiv (Equiv.addRight v) _ _ (fun x => (h x).symm)
  rw [Finset.sum_neg_distrib] at e
  omega

theorem polar (hd : Presented A D) (x v : ι → F) :
    Drift.bit D (x+v) - Drift.bit D x - (Drift.bit D v - Drift.bit D 0) =
      ∑ i, x i * adj A v i := by
  apply Cut.twice_inj
  rw [← sub_sub_sub_cancel_right (Drift.bit D (x + v)) (Drift.bit D x) (Drift.bit D 0),
    map_sub, map_sub, Drift.integrate hd, Drift.integrate hd, Drift.integrate hd]
  exact Cut.polar A (Universal.symmetric hd) (OffRoot.even hd) x v

/-- An off-kernel translation has zero autocorrelation. -/
theorem orthogonal (hd : Presented A D) (v : ι → F) (hv : ¬ Cut.Kernel A v) :
    ∑ x, parity (Drift.bit D x) * parity (Drift.bit D (x+v)) = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hv
  apply cancel _ (Pi.single i 1)
  intro x
  have nonzero : adj A v i ≠ 0 := hi
  have ne : Drift.bit D (x + Pi.single i 1 + v) - Drift.bit D (x + Pi.single i 1) ≠
      Drift.bit D (x+v) - Drift.bit D x := by
    intro eq
    have a := polar hd (x + Pi.single i 1) v
    rw [eq, polar hd] at a
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] at a
    have b : (∑ j, (Pi.single i (1:F) : ι → F) j * adj A v j) = adj A v i := by
      simp [Pi.single_apply, ite_mul]
    rw [b] at a
    exact nonzero (add_left_cancel (a.symm.trans (add_zero _).symm))
  exact (show ∀ a b c d : F, b-a ≠ d-c →
      parity a * parity b = -(parity c * parity d) by decide) _ _ _ _ ne

theorem square (D : (ι → F) → ℕ) :
    G D ^ 2 = ∑ v, ∑ x, parity (Drift.bit D x) * parity (Drift.bit D (x+v)) := by
  rw [G, sq, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)).symm

/-- The graph defect is one exactly when the two binary readings occur
equally often among all starting vectors. No completion is assumed. -/
theorem delta_iff (hd : Presented A D) : Drift.delta A = 1 ↔ G D = 0 := by
  unfold Drift.delta
  split
  · next h =>
      obtain ⟨v,hv,hc⟩ := h
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      apply cancel _ v
      intro x
      have ne : Drift.bit D (x+v) - Drift.bit D x ≠ 0 := by
        rw [Drift.translate hd x v hv]
        intro z
        exact hc (by rw [← Drift.integrate hd, z, map_zero])
      exact (show ∀ a b : F, b-a ≠ 0 → parity b = -parity a by decide) _ _ ne
  · next h =>
      have inner (v : ι → F) (hv : Cut.Kernel A v) :
          (∑ x, parity (Drift.bit D x) * parity (Drift.bit D (x+v))) =
            (Fintype.card (ι → F) : ℤ) := by
        have hc : Cut.cut A v = 0 := by
          by_contra hn
          exact h ⟨v,hv,hn⟩
        have b (x : ι → F) : Drift.bit D (x+v) = Drift.bit D x := by
          apply sub_eq_zero.mp
          apply Cut.twice_inj
          rw [Drift.translate hd x v hv, Drift.integrate hd, hc, map_zero]
        simp only [b, show ∀ a : F, parity a * parity a = 1 by decide]
        simp
      have pos : 0 < G D ^ 2 := by
        rw [square]
        apply Finset.sum_pos'
        · intro v _
          by_cases hv : Cut.Kernel A v
          · rw [inner v hv]
            exact Int.natCast_nonneg _
          · rw [orthogonal hd v hv]
        · refine ⟨0, Finset.mem_univ _, ?_⟩
          rw [inner 0 (by intro i; simp)]
          exact_mod_cast Fintype.card_pos
      constructor
      · intro z
        contradiction
      · intro z
        simp [z] at pos

end Knot.Balance
