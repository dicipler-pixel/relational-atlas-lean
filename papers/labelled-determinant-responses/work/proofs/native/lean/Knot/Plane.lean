module

public import Knot.PlaneBase

@[expose] public section


/-! From the checkerboard Euler equation to a binary projection, and from
regular smoothings to coordinate bases of the checkerboard color space. -/
noncomputable section
namespace Knot.Plane
open Count Module

variable {ι : Type} [Fintype ι] {A : ι → ι → F} {p : ι → F}

theorem opposite (A : ι → ι → F) (p v : ι → F) :
    op A (1+p) v = op A p v + v := by
  funext i
  simp only [op_apply, Pi.add_apply, Pi.one_apply]
  ring

theorem fixed (A : ι → ι → F) (p v : ι → F) :
    v ∈ (op A (1+p)).ker ↔ op A p v = v := by
  rw [LinearMap.mem_ker, opposite]
  have neg : -v = v := by
    funext i; exact ZMod.neg_eq_self_mod_two _
  rw [eq_neg_iff_add_eq_zero.symm, neg]

theorem range_eq (he : Euler A p) :
    (op A p).range = (op A (1+p)).ker := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact fun v hv => ⟨v,(fixed A p v).mp hv⟩
  have h := (op A p).finrank_range_add_finrank_ker
  rw [finrank_pi] at h
  unfold Euler at he
  omega

theorem projection (he : Euler A p) (v : ι → F) :
    op A p (op A p v) = op A p v :=
  (fixed A p _).mp ((range_eq he) ▸ (show op A p v ∈ (op A p).range from ⟨v,rfl⟩))

theorem completion (he : Euler A p) : Cut.Completion A p := by
  classical
  intro i j
  have h := congrFun (projection he (Pi.single j 1)) i
  have sing (k : ι) : op A p (Pi.single j 1) k = A k j + if k = j then p k else 0 := by
    simp [op_apply, Pi.single_apply, mul_ite]
  rw [op_apply] at h
  simp only [sing, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  have aux : ∀ a b c d e : F, a + b + (c + e) = d + e → a = d + b + c := by decide
  have eq : (if i = j then p i * p i else 0) = if i = j then p i else 0 := by
    split
    · exact (show ∀ a : F, a * a = a by decide) _
    · simp
  rw [eq] at h
  exact aux _ _ _ _ _ h

/-- Coordinate restriction on an arbitrary subspace. -/
def project (K : Submodule F (ι → F)) (t : ι → Prop) : K →ₗ[F] (Subtype t → F) where
  toFun v i := v.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def selected (p : ι → F) (d : ι → Bool) (i : ι) : Prop := p i ≠ Bracket.bit (d i)

instance selected_dec (p : ι → F) (d : ι → Bool) : DecidablePred (selected p d) :=
  fun i => inferInstanceAs (Decidable (p i ≠ Bracket.bit (d i)))

private theorem inj (p : ι → F) {d : ι → Bool} (hd : Bracket.regular (Response.graph A) d)
    (t : ι → Prop) (ht : ∀ i, ¬t i → p i = Bracket.bit (d i)) :
    Function.Injective (project (op A p).ker t) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  apply Subtype.ext
  apply funext
  apply hd v.val
  rw [inKernel, LinearMap.mem_ker]
  have k := LinearMap.mem_ker.mp v.property
  funext i
  have e := congrFun k i
  rw [op_apply] at e ⊢
  change _ + Bracket.bit (d i) * v.val i = 0
  by_cases h : t i
  · have z : v.val i = 0 := congrFun hv ⟨i,h⟩
    simp only [z,mul_zero] at e ⊢
    exact e
  · rw [← ht i h]
    exact e

theorem regular_card (he : Euler A p) {d : ι → Bool} (hd : Bracket.regular (Response.graph A) d) :
    finrank F (op A p).ker = Fintype.card (Subtype (selected p d)) := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (inj p hd (selected p d) (fun _ hi => not_not.mp hi))
  have h' := LinearMap.finrank_le_finrank_of_injective
    (inj (1+p) hd (fun i => ¬selected p d i) (by
      intro i hi
      exact (show ∀ a b : F, a ≠ b → 1 + a = b by decide) _ _ (not_not.mp hi)))
  rw [finrank_pi] at h h'
  have hc : Fintype.card (Subtype (fun i => ¬selected p d i)) =
      Fintype.card ι - Fintype.card (Subtype (selected p d)) := Fintype.card_subtype_compl _
  rw [hc] at h'
  have bound := Fintype.card_le_of_injective (Subtype.val : Subtype (selected p d) → ι)
    Subtype.val_injective
  unfold Euler at he
  omega

theorem selfAdjoint (hs : ∀ i j, A i j = A j i) (p x y : ι → F) :
    (∑ i, op A p x i * y i) = ∑ i, op A p y i * x i := by
  simp only [op_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs i j]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem regular_iff (hs : ∀ i j, A i j = A j i) (he : Euler A p) (d : ι → Bool) :
    Bracket.regular (Response.graph A) d ↔
      Function.Bijective (project (op A p).ker (selected p d)) := by
  constructor
  · intro hd
    have h := inj p hd (selected p d) (fun _ hi => not_not.mp hi)
    refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
    rw [finrank_pi, regular_card he hd]
  · intro h v hv
    classical
    rw [inKernel, LinearMap.mem_ker] at hv
    have vals (i : ι) : op A p v i = if selected p d i then v i else 0 := by
      have e := congrFun hv i
      exact (show ∀ a b c e : F, a + b * c = 0 → a + e * c = if e ≠ b then c else 0
        by decide) _ _ _ _ e
    have zero : op A p v = 0 := by
      funext i
      obtain ⟨w,hw⟩ := h.2 (fun j => if j.val = i then 1 else 0)
      have ortho := selfAdjoint hs p v w.val
      rw [LinearMap.mem_ker.mp w.property] at ortho
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at ortho
      have term (j : ι) : op A p v j * w.val j = if j = i then op A p v j else 0 := by
        by_cases hj : selected p d j
        · have hwj : w.val j = if j = i then 1 else 0 := congrFun hw ⟨j,hj⟩
          simp [hwj,mul_ite]
        · simp [vals,hj]
      simpa only [term, Pi.zero_apply, Finset.sum_ite_eq', Finset.mem_univ,ite_true] using ortho
    let w : (op A p).ker := ⟨v,LinearMap.mem_ker.mpr zero⟩
    have zw : w = 0 := by
      apply h.1
      rw [map_zero]
      funext i
      have t := vals i.val
      rw [zero, ite_eq_left i.property] at t
      exact t.symm
    exact fun i => congrFun (congrArg Subtype.val zw) i

end Knot.Plane

namespace Knot.Trees

open Count
/-- A checkerboard coordinate basis. -/
def isTree {ι : Type} [Fintype ι] (A : ι → ι → F) (p : ι → F) (s : ι → Bool) : Prop :=
  Function.Bijective (Plane.project (Plane.op A p).ker (fun i => s i = true))

end Knot.Trees
