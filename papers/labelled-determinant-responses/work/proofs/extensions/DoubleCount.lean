module
public import DoublePresentation
public import OctahedronRank
public import Corrected

@[expose] public section
noncomputable section
namespace Octahedron.Double
open Knot.Count Module

theorem dimension (P : Submodule F (Fin 12 → F)) (Q : Submodule F (Fin 6 → F))
    (h : ∀ x, x ∈ P ↔ x ∘ L ∈ Q ∧ x ∘ R ∈ Q) :
    finrank F P = finrank F Q + finrank F Q := by
  let f : P →ₗ[F] Q × Q :=
    { toFun := fun x => (⟨_,((h x.val).mp x.property).1⟩,⟨_,((h x.val).mp x.property).2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      apply Subtype.ext
      apply (Fin.appendEquiv 6 6).symm.injective
      exact Prod.ext (congrArg (fun t => t.1.val) e) (congrArg (fun t => t.2.val) e)
    · rintro ⟨a,b⟩
      let u := Fin.appendEquiv 6 6 (a.val,b.val)
      have eq : (u ∘ L,u ∘ R) = (a.val,b.val) := (Fin.appendEquiv 6 6).symm_apply_apply _
      obtain ⟨eu,ev⟩ := Prod.mk.inj eq
      have hu : u ∈ P := (h u).mpr (by rw [eu,ev]; exact ⟨a.property,b.property⟩)
      exact ⟨⟨u,hu⟩,Prod.ext (Subtype.ext eu) (Subtype.ext ev)⟩
  simpa only [finrank_prod] using (LinearEquiv.ofBijective f bij).finrank_eq

theorem joined_cost : rho joined = 4 ∧ blocks joined = 2 ∧ cost joined = 6 := by
  have da := dimension (adj joined).ker (adj mat).ker (by
    intro x
    simp only [← Knot.Drift.kernel_iff, Knot.Cut.Kernel]
    rw [Fin.forall_fin_add (m:=6) (n:=6)]
    simp only [Fin.sum_univ_add (a:=6) (b:=6),
      show (Fin.castAdd 6 : Fin 6 → Fin 12) = L from rfl,
      show (Fin.natAdd 6 : Fin 6 → Fin 12) = R from rfl]
    simp [LL,LR,RL,RR])
  have de := dimension (edges joined).ker (edges mat).ker (by
    intro x
    have rule {n : ℕ} (A : Fin n → Fin n → F) (y : Fin n → F) :
        y ∈ (edges A).ker ↔ ∀ i j, A i j * (y i - y j) = 0 := by
      simp only [LinearMap.mem_ker,funext_iff]
      rfl
    simp only [rule]
    simp only [Fin.forall_fin_add (m:=6) (n:=6),show (Fin.castAdd 6 : Fin 6 → Fin 12) = L from rfl,
      show (Fin.natAdd 6 : Fin 6 → Fin 12) = R from rfl]
    simp [LL,LR,RL,RR])
  have tot {n : ℕ} (A : Fin n → Fin n → F) :
      rho A + finrank F (adj A).ker = n := by
    have t : rho A + finrank F (adj A).ker = Fintype.card (Fin n) := by
      rw [← finrank_pi F]
      exact (adj A).finrank_range_add_finrank_ker
    simpa using t
  have b : blocks joined = 2 := by
    change blocks joined = blocks mat + blocks mat at de
    rw [de,uncorrected.2.1]
  have r : rho joined = 4 := by
    have k := tot mat
    rw [uncorrected.1] at k
    have m := tot joined
    omega
  exact ⟨r,b,by simp [cost,r,b]⟩
open Knot Knot.Response

/-- The joined observation loses one component baseline bit. -/
theorem thirty_two_tables :
    (∀ x, Nat.card (Universal.compatible (low response x)) = 32) ∧
    (∀ r x, Nat.card (Protocol.fits r (low response x)) = 32) ∧
    (∀ r x l, Nonempty (↥(Protocol.fits r (low response x)) ↪ (Fin l → F)) ↔ 5 ≤ l) ∧
    ∀ r, ∃ g : Fin 5 → Protocol.Edge joined r, ∀ x,
      Set.InjOn (fun (t : Finset (Fin 12) → ℕ) l =>
        OffRoot.extra t (g l).val.1 (g l).val.2) (Protocol.fits r (low response x)) := by
  have k : cost joined - Drift.delta joined = 5 := by rw [joined_cost.2.2,delta_pair]
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    rw [Corrected.count presented,k]
    rfl
  · intro r x
    rw [Corrected.short_count presented,k]
    rfl
  · intro r x l
    rw [Corrected.minimum presented,k]
  · intro r
    have h := Corrected.optimal_selection presented r
    rw [k] at h
    exact h
end Octahedron.Double
end

#print axioms Octahedron.Double.joined_cost
#print axioms Octahedron.Double.thirty_two_tables

