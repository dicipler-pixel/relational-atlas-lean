module
public import DoubleSplit

@[expose] public section
namespace Octahedron.Double
open Knot.Bracket Knot.Response Knot.Readings

def pairEq : (Full × Full) ≃ ((Half × Half) × (Half × Half)) :=
  (Equiv.prodCongr (Fin.appendEquiv 6 6).symm (Fin.appendEquiv 6 6).symm).trans
    (Equiv.prodProdProdComm Half Half Half Half)

def imag (x : Half) (p : Half × Half) : ℤ :=
  if regular (graph mat) p.1 ∧ regular (graph mat) p.2 then
    realPhase ((∑ i, delta (p.1 i) (p.2 i) (x i)) + 1) else 0

theorem imag_swap (x : Half) (p : Half × Half) : imag x p.swap = -imag x p := by
  have d : ∀ a b c : Bool, delta b a c = -delta a b c := by decide
  have rev : ∀ u : ZMod 4, realPhase (-u+1) = -realPhase (u+1) := by decide
  unfold imag
  simp only [Prod.fst_swap,Prod.snd_swap]
  simp only [and_comm]
  split
  · have e : ∀ i, delta (p.2 i) (p.1 i) (x i) = -delta (p.1 i) (p.2 i) (x i) :=
      fun _ => d _ _ _
    simp only [e,Finset.sum_neg_distrib,rev]
  · simp

theorem imag_zero (x : Half) : ∑ p, imag x p = 0 := by
  have h : ∑ p, imag x p = ∑ p, -imag x p :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun p => (neg_eq_iff_eq_neg.mp (imag_swap x p).symm))
  rw [Finset.sum_neg_distrib] at h
  omega

theorem mult_rule (u v : ZMod 4) :
    realPhase (u+v) = realPhase u * realPhase v - realPhase (u+1) * realPhase (v+1) :=
  (show ∀ a b : ZMod 4, realPhase (a+b) = realPhase a * realPhase b -
    realPhase (a+1) * realPhase (b+1) by decide) _ _

theorem contribution_split (x : Full) (p : Full × Full) :
    contribution (graph joined) x p =
    contribution (graph mat) (x ∘ L) (pairEq p).1 * contribution (graph mat) (x ∘ R) (pairEq p).2 -
      imag (x ∘ L) (pairEq p).1 * imag (x ∘ R) (pairEq p).2 := by
  have e : pairEq p = ((p.1 ∘ L,p.2 ∘ L),(p.1 ∘ R,p.2 ∘ R)) := rfl
  rw [e]
  have rel (a b c d : Prop) : (a ∧ b) ∧ (c ∧ d) ↔ (a ∧ c) ∧ (b ∧ d) :=
    ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩, fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩
  simp only [contribution,imag,splitRegular,Fin.sum_univ_add (a:=6) (b:=6),show (Fin.castAdd 6 : Fin 6 → Fin 12) = L from rfl,
      show (Fin.natAdd 6 : Fin 6 → Fin 12) = R from rfl,Function.comp_apply]
  simp only [rel (regular (graph mat) (p.1 ∘ L)) (regular (graph mat) (p.1 ∘ R))
    (regular (graph mat) (p.2 ∘ L)) (regular (graph mat) (p.2 ∘ R))]
  by_cases left : regular (graph mat) (p.1 ∘ L) ∧ regular (graph mat) (p.2 ∘ L) <;>
    by_cases right : regular (graph mat) (p.1 ∘ R) ∧ regular (graph mat) (p.2 ∘ R) <;>
    simp [left,right]
  exact mult_rule _ _

theorem mult (x : Full) : squared (graph joined) x =
    squared (graph mat) (x ∘ L) * squared (graph mat) (x ∘ R) := by
  let g (p : (Half × Half) × (Half × Half)) :=
    contribution (graph mat) (x ∘ L) p.1 * contribution (graph mat) (x ∘ R) p.2 -
    imag (x ∘ L) p.1 * imag (x ∘ R) p.2
  unfold squared
  rw [Fintype.sum_equiv pairEq _ g (contribution_split x),Fintype.sum_prod_type]
  unfold g
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul_sum,imag_zero,mul_zero,sub_zero]

theorem bracket (x : Fin 12 → ZMod 2) (s : Finset (Fin 12)) :
    (full response x s : ℤ)^2 = squared (graph joined) (switched (sign x) s) := by
  have e : switched (sign x) s = sign (x + Knot.Readings.mask s) := by
    funext i
    by_cases h : i ∈ s
    · simp only [switched,sign,h,decide_true,Bool.xor_true,Pi.add_apply,Knot.Readings.mask,ite_true]
      exact (show ∀ a : ZMod 2, (!decide (a = 1)) = decide (a + 1 = 1) by decide) _
    · simp [switched,sign,Knot.Readings.mask,h]
  rw [e,mult]
  unfold full response
  rw [Nat.cast_mul,mul_pow,phase,phase]
  rfl
end Octahedron.Double
