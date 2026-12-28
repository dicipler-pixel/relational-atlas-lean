module

public import Knot.Count
public import Knot.Cut
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section


/-!
# Weighted binary bases modulo four

No total-unimodularity hypothesis is needed. An arbitrary lift of a binary
matrix to Z/4 has every square minor's square equal to the binary indicator
of invertibility. Grouping the determinant expansion by the selected set
of columns then gives the weighted basis polynomial modulo four.
-/
noncomputable section
namespace Knot.Binet
open Matrix Equiv Finset Function
open Knot.Cut

variable {r ι : Type} [Fintype r] [DecidableEq r] [Fintype ι] [DecidableEq ι]

abbrev Part (s : ι → Bool) := {i // s i = true}

def isBase (C : Matrix r ι Bit) (s : ι → Bool) : Prop :=
  Bijective (fun x : r → Bit => fun i : Part s => (Cᵀ *ᵥ x) i.val)

instance baseDecidable (C : Matrix r ι Bit) (s : ι → Bool) : Decidable (isBase C s) :=
  Classical.propDecidable _

theorem card_of_base {C : Matrix r ι Bit} {s : ι → Bool} (h : isBase C s) :
    Fintype.card r = Fintype.card (Part s) := by
  have e := Fintype.card_congr (Equiv.ofBijective _ h)
  simp only [Fintype.card_fun,Bit,ZMod.card] at e
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) e

variable {R : Type} [CommRing R]

def term (B : Matrix r ι R) (w : ι → R) (f : r → ι) :=
  (B.submatrix id f).det * (∏ i, w (f i)) * ∏ i, B i (f i)

/-- Expand the Gram determinant, temporarily allowing repeated column indices. -/
theorem expand (B : Matrix r ι R) (w : ι → R) :
    (B * diagonal w * Bᵀ).det = ∑ f : r → ι, term B w f := by
  have entry (i j : r) :
      (B * diagonal w * Bᵀ) i j = ∑ k, B i k * w k * B j k := by
    rw [Matrix.mul_apply]
    simp only [mul_diagonal,transpose_apply]
  simp only [det_apply', entry, prod_univ_sum,
    mul_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  simp only [term, det_apply', submatrix_apply, id_eq, prod_mul_distrib, sum_mul, mul_assoc]

def support (f : r → ι) (i : ι) := decide (∃ j, f j = i)

omit [DecidableEq r] [Fintype ι] in
theorem support_iff {f : r → ι} {i : ι} :
    support f i = true ↔ ∃ j, f j = i := by simp [support]

omit [Fintype ι] [DecidableEq ι] in
theorem term_zero (B : Matrix r ι R) (w : ι → R) (f : r → ι) (h : ¬ Injective f) :
    term B w f = 0 := by
  obtain ⟨i,j,eq,ne⟩ := Function.not_injective_iff.mp h
  have e : (B.submatrix id f).det = 0 :=
    det_zero_of_column_eq ne (fun k => by simp [eq])
  simp [term,e]

def into {s : ι → Bool} (f : {f : r → ι // support f = s}) : r → Part s :=
  fun i => ⟨f.val i, (congrFun f.property (f.val i)).symm.trans (support_iff.mpr ⟨i,rfl⟩)⟩

omit [DecidableEq r] [Fintype ι] in
theorem into_surj {s : ι → Bool} (f : {f : r → ι // support f = s}) : Surjective (into f) := by
  rintro ⟨i,hi⟩
  rw [← f.property] at hi
  obtain ⟨j,hj⟩ := support_iff.mp hi
  exact ⟨j,Subtype.ext hj⟩

omit [DecidableEq r] [Fintype ι] in
theorem into_inj {s : ι → Bool} (f : {f : r → ι // support f = s})
    (h : Injective f.val) : Injective (into f) :=
  fun _ _ eq => h (congrArg Subtype.val eq)

theorem zero_fiber (B : Matrix r ι R) (w : ι → R) (s : ι → Bool)
    (h : Fintype.card r ≠ Fintype.card (Part s)) :
    (∑ f : {f : r → ι // support f = s}, term B w f.val) = 0 := by
  apply sum_eq_zero
  intro f _
  apply term_zero
  intro inj
  exact h (Fintype.card_congr (Equiv.ofBijective _ ⟨into_inj f inj,into_surj f⟩))

def bundle (s : ι → Bool) (e : r ≃ Part s) (σ : Perm r) :
    {f : r → ι // support f = s} := by
  refine ⟨fun i => (e (σ i)).val,?_⟩
  funext i
  rw [Bool.eq_iff_iff,support_iff]
  constructor
  · rintro ⟨j,rfl⟩
    exact (e (σ j)).property
  · intro hi
    exact ⟨σ.symm (e.symm ⟨i,hi⟩),by simp⟩

omit [DecidableEq r] [Fintype ι] in
theorem bundle_inj (s : ι → Bool) (e : r ≃ Part s) : Injective (bundle s e) := by
  intro σ τ h
  ext i
  exact e.injective (Subtype.ext (congrFun (congrArg Subtype.val h) i))

omit [DecidableEq r] [Fintype ι] in
theorem bundle_exhaust (s : ι → Bool) (e : r ≃ Part s)
    (f : {f : r → ι // support f = s}) (inj : Injective f.val) : f ∈ Set.range (bundle s e) := by
  let g := Equiv.ofBijective _ ⟨into_inj f inj,into_surj f⟩
  refine ⟨g.trans e.symm,Subtype.ext ?_⟩
  funext i
  change (e (e.symm (g i))).val = _
  rw [e.apply_symm_apply]
  rfl

omit [DecidableEq r] in
theorem bundle_prod (s : ι → Bool) (e : r ≃ Part s) (w : ι → R) (σ : Perm r) :
    (∏ i, w ((bundle s e σ).val i)) = ∏ i, if s i then w i else 1 := by
  have pr : (∏ i, if s i then w i else 1) = ∏ i : Part s, w i.val := by
    simpa using Fintype.prod_dite (p := fun i => s i = true)
      (fun i _ => w i) (fun _ _ => (1 : R))
  rw [pr]
  exact Equiv.prod_comp (σ.trans e) (fun i => w i.val)

theorem fiber (B : Matrix r ι R) (w : ι → R) (s : ι → Bool) (e : r ≃ Part s) :
    (∑ f : {f : r → ι // support f = s}, term B w f.val) =
      (B.submatrix id (fun i => (e i).val)).det ^ 2 * ∏ i, if s i then w i else 1 := by
  let M := B.submatrix id (fun i => (e i).val)
  let W := ∏ i, if s i then w i else 1
  change _ = M.det ^ 2 * W
  rw [sq, mul_right_comm]
  have eq : M.det * W * M.det = M.det * W * Mᵀ.det := by rw [det_transpose]
  rw [eq,det_apply' Mᵀ,Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective (bundle s e) (bundle_inj s e)
  · intro f h
    exact term_zero B w f.val (mt (bundle_exhaust s e f) h)
  · intro σ
    have eqM : B.submatrix id (bundle s e σ).val = M.submatrix id σ := rfl
    rw [term,eqM,Matrix.det_permute',bundle_prod]
    change M.det * W * (_ * (∏ i, M i (σ i))) =
      (_ * M.det) * W * (∏ i, M i (σ i))
    ring

theorem base_iff (B : Matrix r ι Four) (s : ι → Bool) (e : r ≃ Part s) :
    isBase (B.map red) s ↔ red (B.submatrix id (fun i => (e i).val)).det ≠ 0 := by
  let U := (B.map red).submatrix id (fun i => (e i).val)
  let g := fun x : r → Bit => fun i : Part s => ((B.map red)ᵀ *ᵥ x) i.val
  have inj : Injective g ↔ Injective Uᵀ.mulVec := by
    constructor
    · intro a x y h
      apply a
      funext i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact congrFun h j
    · intro a x y h
      apply a
      exact funext fun i => congrFun h (e i)
  have c : Fintype.card (r → Bit) = Fintype.card (Part s → Bit) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_congr e]
  change Bijective g ↔ _
  rw [Fintype.bijective_iff_injective_and_card, and_iff_left c, inj, mulVec_injective_iff_isUnit,
    isUnit_iff_isUnit_det, det_transpose, isUnit_iff_ne_zero, RingHom.map_det]
  rfl

/-- The identity works for arbitrary weights, including zero. In particular,
setting selected weights to zero computes the basis sum avoiding those sites. -/
theorem weighted (B : Matrix r ι Four) (w : ι → Four) :
    (B * diagonal w * Bᵀ).det =
    ∑ s : ι → Bool, if isBase (B.map red) s then (∏ i, if s i then w i else 1) else 0 := by
  rw [expand, ← Fintype.sum_fiberwise (support (r := r) (ι := ι))]
  apply sum_congr rfl
  intro s _
  by_cases hc : Fintype.card r = Fintype.card (Part s)
  · let e := Fintype.equivOfCardEq hc
    have test : ∀ a : Four, a ^ 2 = if red a ≠ 0 then 1 else 0 := by decide
    rw [fiber B w s e, test]
    by_cases hb : isBase (B.map red) s
    · rw [ite_eq_left hb, ite_eq_left ((base_iff B s e).mp hb), one_mul]
    · rw [ite_eq_right hb, ite_eq_right (mt (base_iff B s e).mpr hb), zero_mul]
  · rw [zero_fiber B w s hc, ite_eq_right (mt card_of_base hc)]

end Knot.Binet
