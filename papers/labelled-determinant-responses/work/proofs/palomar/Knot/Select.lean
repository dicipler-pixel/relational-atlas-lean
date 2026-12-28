module

public import Knot.Count

@[expose] public section


/-! Select a minimal family of the original binary coordinates. -/
noncomputable section
namespace Knot.Select
open Knot.Count Module Finset

variable {V : Type} [AddCommGroup V] [Module F V]
    {J : Type} [Fintype J]

/-- A separating family admits a separating subfamily of size equal to the
dimension of its domain. The retained tests are actual original coordinates. -/
theorem choose (f : J → V →ₗ[F] F) (h : ∀ v, (∀ j, f j v = 0) → v = 0) :
    ∃ g : Fin (finrank F V) → J, ∀ v, (∀ i, f (g i) v = 0) → v = 0 := by
  classical
  let good : Finset J → Prop := fun s => ∀ v, (∀ j ∈ s, f j v = 0) → v = 0
  have hex : ∃ n : ℕ, ∃ s : Finset J, s.card = n ∧ good s :=
    ⟨univ.card, univ, rfl, fun v hv => h v (fun j => hv j (mem_univ j))⟩
  obtain ⟨s,sc,sep⟩ := Nat.find_spec hex
  let T : V →ₗ[F] (s → F) :=
    { toFun := fun v i => f i.val v
      map_add' := fun u v => by funext i; simp
      map_smul' := fun c v => by funext i; simp }
  have inj : Function.Injective T := by
    intro x y e
    apply sub_eq_zero.mp
    exact sep _ (fun j hj => by rw [map_sub]; exact sub_eq_zero.mpr (congrFun e ⟨j,hj⟩))
  have unit (i : s) : ∃ v : V, ∀ j : s, f j.val v = if j = i then 1 else 0 := by
    have bad : ¬ good (s.erase i.val) := by
      intro hg
      have small := Nat.find_min' hex (show ∃ t : Finset J, t.card = (s.erase i.val).card ∧ good t
        from ⟨s.erase i.val, rfl, hg⟩)
      rw [← sc] at small
      exact (not_lt_of_ge small) (card_lt_card (erase_ssubset i.property))
    unfold good at bad
    push Not at bad
    obtain ⟨v,hv,ne⟩ := bad
    refine ⟨v, fun j => ?_⟩
    by_cases e : j = i
    · subst j
      simp only [↓reduceIte]
      rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) (f i.val v) with z | z
      · apply False.elim
        apply ne
        apply sep
        intro k hk
        by_cases ki : k = i.val
        · rw [ki]; exact z
        exact hv k (mem_erase.mpr ⟨ki,hk⟩)
      exact z
    simp only [e, ↓reduceIte]
    exact hv _ (mem_erase.mpr ⟨fun hji => e (Subtype.ext hji), j.property⟩)
  have surj : Function.Surjective T := by
    intro y
    let u := fun i => Classical.choose (unit i)
    have hu (i j : s) : f j.val (u i) = if j = i then 1 else 0 := Classical.choose_spec (unit i) j
    refine ⟨∑ i : s, y i • u i, ?_⟩
    funext j
    change f j.val (∑ i : s, y i • u i) = y j
    simp [map_sum, hu, mul_ite]
  have size : Fintype.card s = finrank F V := by
    rw [(LinearEquiv.ofBijective T ⟨inj,surj⟩).finrank_eq, finrank_pi]
  let e := (Fintype.equivFinOfCardEq size).symm
  refine ⟨fun i => (e i).val, ?_⟩
  intro x hx
  apply sep x
  intro j hj
  obtain ⟨i, hi⟩ := e.surjective ⟨j,hj⟩
  have a : f (e i).val x = 0 := hx i
  rw [hi] at a
  exact a

end Knot.Select
