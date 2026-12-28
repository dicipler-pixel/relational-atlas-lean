module

public import Knot.Index
public import Knot.WirMatrix

@[expose] public section


/-! Determinants over ℤ[X] from all finite cyclic test rings at units.
The missing powers of X are precisely the expected ambiguity. -/
noncomputable section
namespace Knot.Cyclic
open Matrix Index Polynomial
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def vanishes (A : Matrix ι ι ℤ) {R : Type} [CommRing R] (x : ι → R) :=
  (A.map (fun z : ℤ => (z : R))) *ᵥ x = 0

theorem transport (A : Matrix ι ι ℤ) {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : ι → R) (i : ι) :
    f ((A.map (fun z : ℤ => (z : R)) *ᵥ x) i) =
      (A.map (fun z : ℤ => (z : S)) *ᵥ (f ∘ x)) i := by
  rw [RingHom.map_mulVec]
  simp [Matrix.map_map,Function.comp_def]

theorem split_count (A : Matrix ι ι ℤ) (m n : ℕ) (h : m.Coprime n) :
    count A (m*n) = count A m * count A n := by
  let e := ZMod.chineseRemainder h
  let f := (RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom
  let g := (RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom
  let q := (Equiv.arrowCongr (Equiv.refl ι) e.toEquiv).trans
      (Equiv.arrowProdEquivProdArrow ι (fun _ => ZMod m) (fun _ => ZMod n))
  unfold count
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine Equiv.trans ?_ (Equiv.subtypeProdEquivProd
    (p := vanishes A (R:=ZMod m)) (q := vanishes A (R:=ZMod n)))
  refine Equiv.subtypeEquiv q ?_
  intro x
  change _ ↔ (A.map (fun z : ℤ => (z : ZMod m)) *ᵥ (f ∘ x)) = 0 ∧
    (A.map (fun z : ℤ => (z : ZMod n)) *ᵥ (g ∘ x)) = 0
  simp only [funext_iff,← transport,Pi.zero_apply]
  constructor
  · intro hx
    simp [hx]
  · rintro ⟨a,b⟩ i
    apply e.injective
    rw [map_zero]
    exact Prod.ext (a i) (b i)

variable [DecidableEq ι] (A : Matrix ι ι ℤ)
omit [DecidableEq ι] in
theorem divides_power (m : ℕ) [NeZero m] : count A m ∣ m ^ Nat.card ι := by
  have e := AddSubgroup.card_dvd_of_injective (modMap A m).ker.subtype
    (modMap A m).ker.subtype_injective
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := ZMod m),ZMod.card] at e
  exact e

theorem coprime_part (m u p : ℕ) [NeZero m] [NeZero u] (h : m.Coprime u)
    (d : p ∣ m) (e : A.det.natAbs = u * p) : count A m = p := by
  have div : A.det ∣ ((m*u:ℕ):ℤ) := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,e,mul_comm m]
    exact Nat.mul_dvd_mul_left u d
  have k := count_eq A (m*u) div
  rw [split_count _ _ _ h,e] at k
  apply Nat.dvd_antisymm
  · have c := Nat.Coprime.of_dvd_left (divides_power A m) (h.pow_left _)
    exact c.dvd_of_dvd_mul_left (k ▸ dvd_mul_right _ (count A u) : count A m ∣ u * p)
  · have c := (Nat.Coprime.of_dvd_left d h).pow_right (Nat.card ι)
    exact (Nat.Coprime.of_dvd_right (divides_power A u) c).dvd_of_dvd_mul_right
      (by rw [k]; exact dvd_mul_left _ _)
end Knot.Cyclic
