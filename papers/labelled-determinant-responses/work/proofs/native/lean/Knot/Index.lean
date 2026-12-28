module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section


/-!
# Integer determinants from modular colorings

For a square integer matrix A, at every positive modulus divisible
by its nonzero determinant the kernel size is exactly |det A|.
Use the adjugate to pull the mod-m image back to the integral image.
A prime larger than one determinant detects singular competitors.
-/
noncomputable section
namespace Knot.Index
open Matrix Function

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ)

def count (m : ℕ) := Nat.card {x : ι → ZMod m // (A.map (fun z : ℤ => (z : ZMod m))) *ᵥ x = 0}

def red (m : ℕ) : (ι → ℤ) →+ (ι → ZMod m) where
  toFun v i := (v i : ZMod m)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

omit [Fintype ι] [DecidableEq ι] in
theorem red_surj (m : ℕ) : Surjective (red (ι := ι) m) := by
  intro v
  choose x hx using fun i => ZMod.intCast_surjective (v i)
  exact ⟨x,funext hx⟩

def modMap (m : ℕ) := (A.map (fun z : ℤ => (z : ZMod m))).mulVecLin.toAddMonoidHom

omit [DecidableEq ι] in
theorem red_mul (m : ℕ) (v : ι → ℤ) : red m (A *ᵥ v) = modMap A m (red m v) :=
  funext ((Int.castRingHom (ZMod m)).map_mulVec A v)

/-- At a multiple of the determinant, no new integral vector enters
the pullback of the reduced image. -/
theorem pullback (m : ℕ) (hm : A.det ∣ (m : ℤ)) :
    (modMap A m).range.comap (red m) = A.mulVecLin.range.toAddSubgroup := by
  ext v
  change (∃ y, modMap A m y = red m v) ↔ (∃ x, A *ᵥ x = v)
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x,rfl⟩ := red_surj m y
    rw [← red_mul] at hy
    have hv : ∀ i, A.det ∣ (v - A *ᵥ x) i := by
      intro i
      apply hm.trans
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      change red m (v - A *ᵥ x) i = 0
      rw [map_sub,hy,sub_self]
      rfl
    choose z hz using hv
    have he : v - A *ᵥ x = A.det • z := funext hz
    refine ⟨A.adjugate *ᵥ z + x, ?_⟩
    rw [mulVec_add,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,← he,sub_add_cancel]
  · rintro ⟨x,rfl⟩
    exact ⟨red m x,(red_mul A m x).symm⟩

theorem integral_index (ha : A.det ≠ 0) :
    A.mulVecLin.range.toAddSubgroup.index = A.det.natAbs := by
  let e := LinearEquiv.ofInjective A.toLin' (mulVec_injective_of_det_ne_zero ha)
  rw [← LinearMap.det_toLin' A]
  exact (Submodule.natAbs_det_equiv A.toLin'.range e).symm

theorem count_eq (m : ℕ) [NeZero m] (hm : A.det ∣ (m : ℤ)) :
    count A m = A.det.natAbs := by
  have ha : A.det ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast NeZero.ne m) hm
  change Nat.card (modMap A m).ker = _
  rw [← AddSubgroup.index_range,← AddSubgroup.index_comap_of_surjective _ (red_surj m),
    pullback A m hm,integral_index A ha]

theorem prime_test (p : ℕ) [Fact p.Prime] :
    count A p = 1 ↔ ¬ (p : ℤ) ∣ A.det := by
  change Nat.card (modMap A p).ker = 1 ↔ _
  rw [AddSubgroup.card_eq_one,AddMonoidHom.ker_eq_bot_iff]
  change Injective ((Int.castRingHom (ZMod p)).mapMatrix A).mulVec ↔ _
  rw [mulVec_injective_iff_isUnit,isUnit_iff_isUnit_det,← RingHom.map_det,isUnit_iff_ne_zero,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

theorem nonsingular (h : ∀ m : ℕ, [NeZero m] → count A m = count B m) (ha : A.det ≠ 0) :
    B.det ≠ 0 := by
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (A.det.natAbs + 1)
  let : Fact p.Prime := ⟨hq⟩
  have ha' : ¬ (p : ℤ) ∣ A.det := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ha) hp
  have hb := (prime_test A p).mpr ha'
  rw [h p,prime_test] at hb
  exact fun hz => hb (hz ▸ dvd_zero _)

/-- The matrices need not have the same size. The singular case is included. -/
theorem det_eq (h : ∀ m : ℕ, [NeZero m] →
    Nat.card {x : ι → ZMod m // (A.map (fun z : ℤ => (z : ZMod m))) *ᵥ x = 0} =
    Nat.card {x : κ → ZMod m // (B.map (fun z : ℤ => (z : ZMod m))) *ᵥ x = 0}) :
    A.det.natAbs = B.det.natAbs := by
  change ∀ m : ℕ, [NeZero m] → count A m = count B m at h
  by_cases ha : A.det = 0
  · have hb : B.det = 0 := by
      by_contra hb
      exact nonsingular B A (fun m _ => (h m).symm) hb ha
    rw [ha,hb]
  have hb := nonsingular A B h ha
  let m := (A.det * B.det).natAbs
  have hm : (A.det * B.det) ∣ (m : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  let : NeZero m := ⟨Int.natAbs_ne_zero.mpr (mul_ne_zero ha hb)⟩
  rw [← count_eq A m ((dvd_mul_right _ _).trans hm),
      ← count_eq B m ((dvd_mul_left _ _).trans hm), h m]

end Knot.Index
