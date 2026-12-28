module
public import AttackStems
public import AttackThree

@[expose] public section
noncomputable section
namespace Knot.Stem.Three
open Knot.Wir Knot.Alex FundamentalGroup

def moved (i : I) : I := if i = B then A else i

theorem still_generates : Generates (fun i => g (moved i)) := by
  intro H h
  apply PresentedGroup.generated_by
  intro i
  change g i ∈ H
  by_cases e : i = B
  · subst i
    have a : g A ∈ H := h A
    have c : g C ∈ H := h C
    have t := crossing D v A A
    unfold left right at t
    rw [upper_eq,incoming_eq] at t
    split at t
    · change g C * g B = g A * g C at t
      rw [show g B = (g C)⁻¹ * (g A * g C) by rw [← t,inv_mul_cancel_left]]
      exact H.mul_mem (H.inv_mem c) (H.mul_mem a c)
    · change g C * g A = g B * g C at t
      rw [show g B = (g C * g A) * (g C)⁻¹ by rw [t,mul_inv_cancel_right]]
      exact H.mul_mem (H.mul_mem c a) (H.inv_mem c)
  simpa only [moved,ite_eq_right e] using h i

theorem noncomm_CA : g C * g A ≠ g A * g C := by
  intro h
  have e := congrArg test h
  rw [map_mul,map_mul,eval,eval] at e
  exact (show (color C * color A) (0 : Fin 3) ≠ (color A * color C) (0 : Fin 3)
    by decide +kernel) (congrArg (fun w : S => w 0) e)

theorem breaks : ¬ Relations D v A (fun i => g (moved i)) := by
  intro h
  have t := h A
  unfold left right at t
  rw [upper_eq,incoming_eq] at t
  split at t <;> exact noncomm_CA t

theorem dichotomy :
    (Generates (fun i => g (moved i)) ∧ ¬ Relations D v A (fun i => g (moved i))) ∧
    (Relations D v A (fun _ => g A) ∧ ¬ Generates (fun _ : I => g A)) ∧
    ∀ (j : I → I) (i : I), ∃ u : W, u⁻¹ * g i * u = g (j i) :=
  ⟨⟨still_generates,breaks⟩,⟨constant _ _ _ _,constant_misses _ ⟨_,noncomm⟩⟩,
    fun j i => all_conj D v A g (crossing _ _ _) i (j i)⟩

variable {Y : Type} [TopologicalSpace Y] {x : Y} {z : I → Y}

/-- Conditional on *any* successful marking, the very same local loops admit
two bad families of stems, failing opposite halves of the presentation claim. -/
theorem bad_stems (p : ∀ i, Path x (z i)) (m : ∀ i, Path (z i) (z i))
    (φ : W ≃* FundamentalGroup Y x) (mark : ∀ i, based (p i) (m i) = φ (g i)) :
    (∃ q : ∀ i, Path x (z i), Generates (fun i => based (q i) (m i)) ∧
      ¬ Relations D v A (fun i => based (q i) (m i))) ∧
    (∃ q : ∀ i, Path x (z i), Relations D v A (fun i => based (q i) (m i)) ∧
      ¬ Generates (fun i => based (q i) (m i))) := by
  have law : Relations D v A (fun i => based (p i) (m i)) := by
    intro i
    simp only [mark,← map_mul,crossing]
  constructor
  · have exists_q (i : I) : ∃ w : Path x (z i), based w (m i) = φ (g (moved i)) := by
      obtain ⟨u,hu⟩ := all_conj D v A _ law i (moved i)
      obtain ⟨a,ha⟩ := Path.Homotopic.Quotient.mk_surjective u.toPath
      have e : fromPath (.mk a) = u := congrArg fromPath ha
      exact ⟨a.trans (p i),by rw [prepend,e,hu,mark]⟩
    choose q hq using exists_q
    refine ⟨q,?_⟩
    rw [show (fun i => based (q i) (m i)) = (fun i => φ (g (moved i))) from funext hq]
    constructor
    · intro H h b
      obtain ⟨a,rfl⟩ := φ.surjective b
      exact still_generates (H.comap φ.toMonoidHom) h a
    · intro h
      apply breaks
      intro i
      apply φ.injective
      rw [map_mul,map_mul]
      exact h i
  · apply collapse D v A p m law
    refine ⟨φ (g B),?_⟩
    rw [mark,← map_mul,← map_mul]
    exact fun h => noncomm (φ.injective h)

end Knot.Stem.Three
