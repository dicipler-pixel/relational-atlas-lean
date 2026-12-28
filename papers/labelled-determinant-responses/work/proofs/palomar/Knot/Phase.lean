module

public import Knot.Response
public import Knot.Family
public import Mathlib.Data.Fintype.Sum

@[expose] public section


/-! Real weights of the relevant graph-bracket states, relative to the all-one state. -/
namespace Knot.Phase
open Knot.Bracket Count

variable {V : Type} [Fintype V] [DecidableEq V]
def two (i j k : V) : Bool := !decide (k = i ∨ k = j)
def phase (x d : V → Bool) : ZMod 4 := ∑ i, delta (d i) true (x i)

omit [DecidableEq V] in
theorem phase_all (x : V → Bool) : phase x (fun _ => true) = 0 := by
  simp [phase, delta]

theorem phase_two (x : V → Bool) (i j : V) (hne : i ≠ j) :
    phase x (two i j) = delta false true (x i) + delta false true (x j) := by
  have split (k : V) : delta (two i j k) true (x k) =
      (if k = i then delta false true (x k) else 0) +
      (if k = j then delta false true (x k) else 0) := by
    by_cases h : k = i
    · subst k; simp [two,hne]
    by_cases e : k = j
    · subst k; simp [two, Ne.symm hne]
    simp [two,h,e,delta]
  unfold phase
  simp only [split, Finset.sum_add_distrib]
  simp

omit [DecidableEq V] in
theorem rel (x s t : V → Bool) :
    (∑ i, delta (s i) (t i) (x i)) = phase x s - phase x t := by
  unfold phase
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ =>
    (show ∀ a b c : Bool, delta a b c = delta a true c - delta b true c by decide) _ _ _)

theorem phase_rule : ∀ a b : ZMod 4, (a = 0 ∨ a = 2) → (b = 0 ∨ b = 2) →
    realPhase (a - b) = realPhase a * realPhase b := by decide

/-- Evaluate the integer double sum via a complete, injective state list. -/
theorem sum_formula {I : Type} [Fintype I] (A : V → V → Bool) (x : V → Bool)
    (e : I → V → Bool) (inj : Function.Injective e)
    (ok : ∀ s, regular A s ↔ s ∈ Set.range e)
    (even : ∀ i, phase x (e i) = 0 ∨ phase x (e i) = 2) :
    squared A x = (∑ i, realPhase (phase x (e i))) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type
    (fun p : I × I => realPhase (phase x (e p.1)) * realPhase (phase x (e p.2)))]
  symm
  let h := fun p : I × I => (e p.1,e p.2)
  apply Fintype.sum_of_injective h
  · intro a b hab
    exact Prod.ext (inj (congrArg Prod.fst hab)) (inj (congrArg Prod.snd hab))
  · rintro ⟨s,t⟩ hn
    unfold contribution
    apply ite_eq_right
    intro hst
    obtain ⟨i,rfl⟩ := (ok s).mp hst.1
    obtain ⟨j,rfl⟩ := (ok t).mp hst.2
    exact hn ⟨(i,j),rfl⟩
  · rintro ⟨i,j⟩
    have hi := (ok _).mpr (show e i ∈ Set.range e from ⟨i,rfl⟩)
    have hj := (ok _).mpr (show e j ∈ Set.range e from ⟨j,rfl⟩)
    change _ = contribution A x (e i,e j)
    simp only [contribution,hi,hj,and_self, ite_true,rel]
    exact (phase_rule _ _ (even i) (even j)).symm

abbrev Sites (ι : Type) := Option (Option ι)
abbrev Idx (ι : Type) := Option (ι ⊕ ι)
variable (ι : Type) [Fintype ι] [DecidableEq ι]

def states : Idx ι → Sites ι → Bool
  | none => if (Fintype.card ι : F) = 0 then fun _ => true else two none (some none)
  | some (.inl k) => two none (some (some k))
  | some (.inr k) => two (some none) (some (some k))

theorem state_inj : Function.Injective (states ι) := by
  rintro (_|(i|i)) (_|(j|j)) e
  · rfl
  · have p := congrFun e (some (some j))
    simp only [states] at p
    split at p <;> simp [two] at p
  · have p := congrFun e (some (some j))
    simp only [states] at p
    split at p <;> simp [two] at p
  · have p := congrFun e (some (some i))
    simp only [states] at p
    split at p <;> simp [two] at p
  · have p := congrFun e (some (some i))
    simpa [states,two] using p
  · have p := congrFun e none
    simp [states,two] at p
  · have p := congrFun e (some (some i))
    simp only [states] at p
    split at p <;> simp [two] at p
  · have p := congrFun e none
    simp [states,two] at p
  · have p := congrFun e (some (some i))
    simpa [states,two] using p

theorem states_even (x : Sites ι → Bool) (k : Idx ι) :
    phase x (states ι k) = 0 ∨ phase x (states ι k) = 2 := by
  have aux (i j : Sites ι) (h : i ≠ j) :
      phase x (two i j) = 0 ∨ phase x (two i j) = 2 := by
    rw [phase_two x i j h]
    exact (show ∀ a b : Bool, delta false true a + delta false true b = 0 ∨
      delta false true a + delta false true b = 2 by decide) _ _
  rcases k with (_|(k|k))
  · simp only [states]; split
    · exact Or.inl (phase_all x)
    · exact aux _ _ (by simp)
  · exact aux _ _ (by simp)
  · exact aux _ _ (by simp)
end Knot.Phase
