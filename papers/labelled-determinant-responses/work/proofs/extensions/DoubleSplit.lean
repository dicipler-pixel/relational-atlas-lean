module
public import DoubleCut
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace Octahedron.Double
open Knot.Bracket Knot.Response

theorem LL : ∀ i j, joined (L i) (L j) = mat i j := by decide +kernel
theorem RR : ∀ i j, joined (R i) (R j) = mat i j := by decide +kernel
theorem LR : ∀ i j, joined (L i) (R j) = 0 := by decide +kernel
theorem RL : ∀ i j, joined (R i) (L j) = 0 := by decide +kernel
theorem apart : ∀ i j, L i ≠ R j := by decide +kernel

abbrev Full := Fin 12 → Bool
abbrev Half := Fin 6 → Bool

theorem splitKernel (d : Full) (v : Fin 12 → ZMod 2) :
    inKernel (graph joined) d v ↔
    inKernel (graph mat) (d ∘ L) (v ∘ L) ∧ inKernel (graph mat) (d ∘ R) (v ∘ R) := by
  unfold inKernel
  rw [Fin.forall_fin_add (m:=6) (n:=6)]
  simp only [show (Fin.castAdd 6 : Fin 6 → Fin 12) = L from rfl,
      show (Fin.natAdd 6 : Fin 6 → Fin 12) = R from rfl]
  simp only [Fin.sum_univ_add (a:=6) (b:=6),show (Fin.castAdd 6 : Fin 6 → Fin 12) = L from rfl,
      show (Fin.natAdd 6 : Fin 6 → Fin 12) = R from rfl,graph,LL,RR,LR,RL,Function.comp_apply]
  simp [bit]

theorem splitRegular (d : Full) : regular (graph joined) d ↔
    regular (graph mat) (d ∘ L) ∧ regular (graph mat) (d ∘ R) := by
  constructor
  · intro h
    have both (u v : Fin 6 → ZMod 2) (l : inKernel (graph mat) (d ∘ L) u)
        (r : inKernel (graph mat) (d ∘ R) v) :
        (∀ i, u i = 0) ∧ ∀ i, v i = 0 := by
      let w := Fin.appendEquiv 6 6 (u,v)
      have e : (w ∘ L,w ∘ R) = (u,v) := (Fin.appendEquiv 6 6).symm_apply_apply _
      obtain ⟨eu,ev⟩ := Prod.mk.inj e
      have a := h w ((splitKernel d w).mpr (by rw [eu,ev]; exact ⟨l,r⟩))
      rw [← eu,← ev]
      exact ⟨fun i => a _, fun i => a _⟩
    exact ⟨fun v hv => (both v 0 hv (by simp [inKernel])).1,
      fun v hv => (both 0 v (by simp [inKernel]) hv).2⟩
  · rintro ⟨l,r⟩ v hv
    obtain ⟨h,k⟩ := (splitKernel d v).mp hv
    exact (Fin.forall_fin_add (m:=6) (n:=6) _).mpr ⟨l _ h,r _ k⟩

end Octahedron.Double
