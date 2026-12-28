module

public import Knot.Phase
public import Knot.States
public import Knot.Arithmetic

@[expose] public section


/-! The all-size arithmetic witnesses evaluate the very same squared graph bracket
as the reconstruction theorem. Nothing about their magnitudes is postulated. -/
namespace Knot.Evaluation
open Knot.Bracket Knot.Phase Knot.Count

variable (ι : Type) [Fintype ι] [DecidableEq ι]

theorem range_ok (d : Sites ι → Bool) :
    regular (Response.graph (Family.A ι)) d ↔ d ∈ Set.range (states ι) := by
  refine (States.regular_iff ι d).trans ?_
  have comm (i j : Sites ι) : two i j = two j i := by
    funext k; simp [two, or_comm]
  constructor
  · rintro (⟨rfl,h⟩|⟨i,j,h,rfl⟩)
    · exact ⟨none, by simp [states,h]⟩
    change two i j ∈ Set.range (states ι)
    have spec (h : (Fintype.card ι : F) = 1) :
        two (none : Sites ι) (some none) ∈ Set.range (states ι) :=
      ⟨none, by simp [states,h]⟩
    rcases i with (_|(_|i)) <;> rcases j with (_|(_|j)) <;> simp [Family.A] at h
    · exact spec h
    · exact ⟨some (.inl j),rfl⟩
    · rw [comm]; exact spec h
    · exact ⟨some (.inr j),rfl⟩
    · exact ⟨some (.inl i),comm _ _⟩
    · exact ⟨some (.inr i),comm _ _⟩
  · rintro ⟨(_|(i|i)),rfl⟩
    · rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) (Fintype.card ι : F) with h|h
      · exact .inl ⟨by simp [states,h],h⟩
      · exact .inr ⟨none, some none, h, by simp only [states,h,one_ne_zero,ite_false]; rfl⟩
    · exact .inr ⟨none,some (some i),rfl,rfl⟩
    · exact .inr ⟨some none,some (some i),rfl,rfl⟩

theorem weight_two {V : Type} [Fintype V] [DecidableEq V] (x : V → F) (i j : V) (h : i ≠ j) :
    realPhase (phase (Response.sign x) (two i j)) =
      -(Witness.sign (x i) * Witness.sign (x j)) := by
  rw [phase_two _ _ _ h]
  exact (show ∀ a b : F, realPhase (delta false true (decide (a = 1)) +
    delta false true (decide (b = 1))) = -(Witness.sign a * Witness.sign b) by decide) _ _

theorem weight_sum (x : Sites ι → F) :
    (∑ k : Idx ι, realPhase (phase (Response.sign x) (states ι k))) = Witness.L ι x := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  have left (k : ι) : realPhase (phase (Response.sign x) (states ι (some (.inl k)))) =
      -(Witness.sign (x none) * Witness.sign (x (some (some k)))) :=
    weight_two x _ _ (by simp)
  have right (k : ι) : realPhase (phase (Response.sign x) (states ι (some (.inr k)))) =
      -(Witness.sign (x (some none)) * Witness.sign (x (some (some k)))) :=
    weight_two x _ _ (by simp)
  simp only [left, right, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have base : realPhase (phase (Response.sign x) (states ι none)) =
      1 - Witness.delta ι * (1 + Witness.sign (x none) * Witness.sign (x (some none))) := by
    rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) (Fintype.card ι : F) with h|h
    · simp [states,h,phase_all,Witness.delta,realPhase]
    · simp only [states,h,one_ne_zero,ite_false]
      rw [weight_two x _ _ (by simp)]
      have ho : Witness.delta ι = 1 := by unfold Witness.delta; rw [h]; decide
      rw [ho]; ring
  rw [base]
  unfold Witness.L Witness.Z
  ring

theorem square (x : Sites ι → F) : ((Witness.D ι x : ℕ) : ℤ)^2 =
    squared (Response.graph (Family.A ι)) (Response.sign x) := by
  rw [sum_formula _ _ (states ι) (state_inj ι) (range_ok ι) (states_even ι _),weight_sum]
  unfold Witness.D
  rw [Int.natCast_natAbs, sq_abs]

theorem switched_sign {V : Type} [DecidableEq V] (x : V → F) (s : Finset V) :
    switched (Response.sign x) s = Response.sign (x + Readings.mask s) := by
  funext i
  by_cases h : i ∈ s
  · simp only [switched, Response.sign, h, decide_true, Pi.add_apply, Readings.mask,ite_true]
    exact (show ∀ a : F, (decide (a = 1) ^^ true) = decide (a + 1 = 1) by decide) _
  · simp [switched, Response.sign, h, Readings.mask]

theorem presented : Response.Presented (Family.A ι) (Witness.D ι) := by
  intro x
  refine ⟨Witness.valid ι x, ?_⟩
  intro s
  rw [switched_sign]
  exact square ι _
end Knot.Evaluation
