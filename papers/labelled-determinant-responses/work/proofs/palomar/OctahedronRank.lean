module
public import Drift
public import Octahedron

@[expose] public section
noncomputable section
namespace Octahedron
open Knot Knot.Count Module

/-- The uncorrected exponent in the six-vertex response is exactly three. -/
theorem uncorrected : rho mat = 2 ∧ blocks mat = 1 ∧ cost mat = 3 := by
  have lo : 2 ≤ rho mat := Count.two_le (u := 0) (v := 2)
    (by decide) (by decide) (by decide) (by decide)
  have hi : rho mat ≤ 2 := by
    have inj : Function.Injective (project mat 0 2) := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      rintro ⟨_,x,rfl⟩ h
      have z := LinearMap.mem_ker.mp h
      have u : adj mat x 0 = 0 := congrArg Prod.fst z
      have v : adj mat x 2 = 0 := congrArg Prod.snd z
      apply Subtype.ext
      funext i
      change adj mat x i = 0
      rw [← vec_self x] at u v ⊢
      exact (show ∀ a b c d e f : F,
        adj mat (vec a b c d e f) 0 = 0 → adj mat (vec a b c d e f) 2 = 0 →
          ∀ j, adj mat (vec a b c d e f) j = 0 by decide +kernel)
        _ _ _ _ _ _ u v i
    simpa [rho, finrank_prod] using LinearMap.finrank_le_finrank_of_injective inj
  have b : blocks mat ≤ 1 := by
    let f : (edges mat).ker →ₗ[F] F :=
      { toFun := fun w => w.val 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have inj : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      rintro ⟨x,hx⟩ h
      have start : x 0 = 0 := LinearMap.mem_ker.mp h
      have edge (i j : Fin 6) (e : mat i j = 1) : x i = x j := by
        have z : mat i j * (x i - x j) = 0 :=
          congrFun (congrFun (LinearMap.mem_ker.mp hx) i) j
        rwa [e, one_mul, sub_eq_zero] at z
      apply Subtype.ext
      funext i
      change x i = 0
      rcases (show ∀ k, mat k 0 = 1 ∨ mat k 2 = 1 by decide) i with a|a
      · exact (edge _ _ a).trans start
      · exact (edge _ _ a).trans ((edge 2 0 (by decide)).trans start)
    simpa [blocks] using LinearMap.finrank_le_finrank_of_injective inj
  have eqr := le_antisymm hi lo
  have eqb := le_antisymm b (one_le mat 0)
  exact ⟨eqr,eqb,by simp [cost,eqr,eqb]⟩

/-- Choosing one site in each part is radical but has a nonzero quaternary cut. -/
theorem nonzero_cut :
    ∃ v : Fin 6 → F, Cut.Kernel mat v ∧ Cut.cut mat v ≠ 0 :=
  ⟨vec 1 0 1 0 1 0, by unfold Cut.Kernel; decide +kernel, by decide +kernel⟩

theorem cost_eq : cost mat = 3 := uncorrected.2.2

theorem delta_one : Drift.delta mat = 1 := by
  unfold Drift.delta
  exact ite_eq_left nonzero_cut

theorem witness_test : Cut.cut mat (vec 1 0 1 0 1 0) = 2 := by decide +kernel

end Octahedron
