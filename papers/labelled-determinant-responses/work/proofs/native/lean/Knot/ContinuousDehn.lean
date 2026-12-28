module

public import Knot.DehnColor
public import Knot.Index

@[expose] public section


/-! Stress-test extension. Over any commutative ring, including infinite
ones and rings with zero divisors, a balanced arc record has a unique
splitting into the two pinned face potentials. The integral change of
coordinates has determinant +1 or -1. -/
noncomputable section
namespace Knot.Dehn
open Plane Matrix
open scoped Plane
variable {ι : Type} [Fintype ι] (g : Drawing ι)

abbrev Slots := Row g.visits (choice g) ⊕ Row g.visits (dual (choice g))

def order : Slots g ≃ ι := Fintype.equivOfCardEq (by
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_sum,sizes])

variable (R : Type) [CommRing R]

def pack (x : ι → R) : Both g.visits (choice g) R :=
  (fun i => x (order g (.inl i)),fun j => x (order g (.inr j)))

omit [CommRing R] in
theorem pack_inj : Function.Injective (pack g R) := by
  intro x y h
  funext i
  obtain ⟨j,rfl⟩ := (order g).surjective i
  cases j with
  | inl a => exact congrFun (congrArg Prod.fst h) a
  | inr b => exact congrFun (congrArg Prod.snd h) b

def change : (ι → R) →ₗ[R] (ι → R) where
  toFun x := record g.visits (addArcs g.visits (choice g) (pack g R x))
  map_add' x y := by
    funext i
    simp only [record,addArcs,arc,value,pack,Pi.add_apply]
    split_ifs <;> abel
  map_smul' a x := by
    funext i
    simp only [record,addArcs,arc,value,pack,Pi.add_apply,Pi.smul_apply,RingHom.id_apply,
      smul_eq_mul,mul_add]
    split_ifs <;> simp

theorem change_inj : Function.Injective (change g R) := by
  intro x y e
  exact pack_inj g R (add_inj _ _ (unique _ (balanced _ _ _) (balanced _ _ _) e))

variable [DecidableEq ι]
def integral := LinearMap.toMatrix' (change g ℤ)

theorem change_eq :
    (Int.castRingHom R).mapMatrix (integral g) = LinearMap.toMatrix' (change g R) := by
  ext i j
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,integral,LinearMap.toMatrix'_apply,
    LinearMap.toMatrix'_apply]
  change (Int.castRingHom R) (record g.visits (addArcs _ _ (pack g ℤ _)) i) =
    record g.visits (addArcs _ _ (pack g R _)) i
  simp only [record,addArcs,arc,value,pack,Pi.add_apply,Pi.single_apply,map_add,
    apply_dite (Int.castRingHom R),apply_ite (Int.castRingHom R),map_one,map_zero]

theorem unimodular : (integral g).det.natAbs = 1 := by
  by_contra h
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd h
  let _ : Fact p.Prime := ⟨hp⟩
  have u : IsUnit ((Int.castRingHom (ZMod p)).mapMatrix (integral g)) := by
    rw [change_eq,← Matrix.mulVec_injective_iff_isUnit]
    intro x y e
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at e
    exact change_inj g _ e
  rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det,isUnit_iff_ne_zero] at u
  apply u
  rw [Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs,
    Int.natAbs_natCast]
  exact hdiv

theorem change_onto : Function.Surjective (change g R) := by
  classical
  have h : Function.Surjective ((Int.castRingHom R).mapMatrix (integral g)).mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,← RingHom.map_det]
    exact IsUnit.map _ (Int.isUnit_iff_natAbs_eq.mpr (unimodular g))
  rw [change_eq] at h
  intro y
  obtain ⟨x,hx⟩ := h y
  rw [LinearMap.toMatrix'_mulVec] at hx
  exact ⟨x,hx⟩

theorem arbitrary_lift {z : ℕ → R} (hz : Balanced g.visits z) :
    ∃! t : Both g.visits (choice g) R, addArcs g.visits (choice g) t = z := by
  obtain ⟨x,hx⟩ := change_onto g R (record g.visits z)
  have h := unique _ (balanced g.visits (choice g) (pack g R x)) hz hx
  exact ⟨_,h,fun _ e => add_inj _ _ (e.trans h.symm)⟩
end Knot.Dehn
