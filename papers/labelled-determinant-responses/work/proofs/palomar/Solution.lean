module
public import Knot.Protocol
public import OctahedronCount

/-!
# Exact finite fibre and extremal response

The original targets include three proofs in Knot.Bracket and Knot.Protocol.
The next two combine the transported cardinality, component quotient
and rank results at exactly the short-record interface. The additional
targets are supplied by the imports of OctahedronCount.
-/
@[expose] public section
noncomputable section
namespace Knot.Protocol
open Count Response
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : ι → ι → F} {D : (ι → F) → ℕ} {p : ι → F}

/-- Exact number and exponent for a short low-bit fibre across presentations. -/
theorem short_fibre (hp : Cut.Completion A p) (hd : Presented A D) (r : ι) (x : ι → F) :
    Nat.card (fits r (low D x)) = 2 ^ cost A ∧
    cost A = Fintype.card ι - rho A - Nat.card (Components.Component A) ∧
    cost A ≤ Fintype.card ι - 3 := by
  rw [fits_eq hd]
  exact ⟨Universal.count hp hd x, Components.cost_eq A,
    bound A (Universal.symmetric hd) (Universal.loopless hd)⟩

/-- The two-hub family attains the bound uniformly at every root and starting vector. -/
theorem exact_sharpness (m : ℕ) :
    Fintype.card (Site m) = m+3 ∧
    Presented (Family.A (Fin (m+1))) (magnitude m) ∧
    Cut.Completion (Family.A (Fin (m+1))) (Family.p (Fin (m+1))) ∧
    rho (Family.A (Fin (m+1))) = 2 ∧
    Nat.card (Components.Component (Family.A (Fin (m+1)))) = 1 ∧
    cost (Family.A (Fin (m+1))) = m ∧
    ∀ (r : Site m) (x : Site m → F),
      Nat.card (fits r (low (magnitude m) x)) = 2 ^ m := by
  have hc := (sharp m 0).1
  refine ⟨hc, family_presented m, Family.hp _, Sharp.rank_two _ 0, ?_, ?_,
    sharp_short m⟩
  · rw [← Components.blocks_eq]
    exact Sharp.block_one _ 0
  · rw [Sharp.equality _ 0]
    change Fintype.card (Site m) - 3 = m
    rw [hc, Nat.add_sub_cancel]

end Knot.Protocol
