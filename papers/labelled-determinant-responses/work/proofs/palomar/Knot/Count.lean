module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

@[expose] public section


/-! For two nested indistinguishability relations arising from linear maps,
count the distinct fine readings over any attainable coarse reading. -/
noncomputable section
namespace Knot.Count
open Module LinearMap
abbrev F := ZMod 2
variable {ι : Type} [Fintype ι]

/-- Interlacement map over the binary field. -/
def adj (A : ι → ι → F) : (ι → F) →ₗ[F] (ι → F) where
  toFun x i := ∑ j, A i j * x j
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by funext i; simp [Finset.mul_sum, mul_left_comm]

/-- Sign-difference map. Its kernel consists of the functions constant along edges. -/
def edges (A : ι → ι → F) : (ι → F) →ₗ[F] (ι → ι → F) where
  toFun x i j := A i j * (x i - x j)
  map_add' x y := by funext i j; simp; ring
  map_smul' c x := by funext i j; simp; ring

def rho (A : ι → ι → F) := finrank F (adj A).range
def blocks (A : ι → ι → F) := finrank F (edges A).ker
def cost (A : ι → ι → F) := Fintype.card ι - rho A - blocks A

/-- All distinct fine readings attainable at the coarse reading of x. -/
def compatible {U V W : Type} (fine : U → V) (coarse : U → W) (x : U) : Set V :=
  {d | ∃ y, coarse y = coarse x ∧ fine y = d}

theorem size (X : Type) [AddCommGroup X] [Module F X] [Module.Finite F X] :
    Nat.card X = 2 ^ finrank F X := by
  rw [Nat.card_congr (Module.finBasis F X).equivFun.toEquiv, Nat.card_fun]
  simp [Nat.card_eq_fintype_card, F, ZMod.card]

theorem card_range_congr {U V W : Type} (f : U → V) (g : U → W)
    (h : ∀ a b, f a = f b ↔ g a = g b) :
    Nat.card (Set.range f) = Nat.card (Set.range g) := by
  let s : Set.range f → U := fun y => Classical.choose y.property
  have hs (y : Set.range f) : f (s y) = y.val := Classical.choose_spec y.property
  let e : Set.range f → Set.range g := fun y => ⟨g (s y), s y, rfl⟩
  apply Nat.card_congr (Equiv.ofBijective e ?_)
  constructor
  · intro a b he
    apply Subtype.ext
    rw [← hs a, ← hs b]
    exact (h _ _).mpr (congrArg Subtype.val he)
  · rintro ⟨_, u, rfl⟩
    refine ⟨⟨f u, u, rfl⟩, Subtype.ext ?_⟩
    exact (h _ u).mp (hs ⟨f u, u, rfl⟩)

variable {V W : Type}

theorem exact_count (A : ι → ι → F) (fine : (ι → F) → V) (coarse : (ι → F) → W)
    (hf : ∀ x y, fine x = fine y ↔ edges A x = edges A y)
    (hc : ∀ x y, coarse x = coarse y ↔ adj A x = adj A y)
    (refines : ∀ x y, fine x = fine y → coarse x = coarse y) (x : ι → F) :
    Nat.card (compatible fine coarse x) = 2 ^ cost A := by
  let M := adj A
  let E := edges A
  let K := M.ker
  let T := E.comp K.subtype
  have hk : E.ker ≤ K := by
    intro u hu
    apply LinearMap.mem_ker.mpr
    exact ((hc u 0).mp (refines u 0 ((hf u 0).mpr
      ((LinearMap.mem_ker.mp hu).trans (map_zero E).symm)))).trans (map_zero M)
  let f : K → V := fun u => fine (u.val + x)
  have hr : compatible fine coarse x = Set.range f := by
    ext d
    constructor
    · rintro ⟨y, h, rfl⟩
      exact ⟨⟨y - x, LinearMap.sub_mem_ker_iff.mpr ((hc _ _).mp h)⟩, by simp [f]⟩
    · rintro ⟨u, rfl⟩
      refine ⟨u.val + x, (hc _ _).mpr ?_, rfl⟩
      exact (map_add M u.val x).trans (by rw [LinearMap.mem_ker.mp u.property,zero_add])
  have hfg (a b : K) : f a = f b ↔ T a = T b := by
    change fine (a.val+x) = fine (b.val+x) ↔ E a.val = E b.val
    rw [hf, map_add, map_add, add_left_inj]
  have eqk : finrank F T.ker = finrank F E.ker := by
    rw [← Submodule.finrank_map_subtype_eq K T.ker]
    unfold T
    rw [LinearMap.ker_comp, Submodule.map_comap_subtype, inf_eq_right.mpr hk]
  have hdim : finrank F T.range = cost A := by
    have hm : rho A + finrank F K = Fintype.card ι := by
      rw [← finrank_pi F]; exact M.finrank_range_add_finrank_ker
    have ht : finrank F T.range + blocks A = finrank F K := by
      rw [← show finrank F T.ker = blocks A from eqk]
      exact T.finrank_range_add_finrank_ker
    unfold cost
    omega
  rw [hr, card_range_congr f T hfg]
  change Nat.card T.range = _
  rw [size, hdim]

def project (A : ι → ι → F) (u v : ι) : (adj A).range →ₗ[F] F × F where
  toFun y := (y.val u,y.val v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem two_le {A : ι → ι → F} {u v : ι} (hu : A u u = 0) (hv : A v v = 0)
    (huv : A u v = 1) (hvu : A v u = 1) : 2 ≤ rho A := by
  classical
  have ev (i j : ι) (a : F) : adj A (Pi.single i a) j = A j i * a := by
    simp [adj, Pi.single_apply, mul_ite]
  have onto : Function.Surjective (project A u v) := by
    rintro ⟨a,b⟩
    let x : ι → F := Pi.single u b + Pi.single v a
    refine ⟨⟨adj A x, x, rfl⟩, ?_⟩
    change (adj A x u,adj A x v) = (a,b)
    simp [x, map_add, ev, hu,hv,huv,hvu]
  have r := LinearMap.finrank_le_finrank_of_surjective onto
  simpa [finrank_prod, rho] using r

theorem one_le (A : ι → ι → F) (u : ι) : 1 ≤ blocks A := by
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨fun _ => 1, LinearMap.mem_ker.mpr ?_⟩, ?_⟩
  · funext i j
    change A i j * (1 - 1) = 0
    simp
  · intro h
    have e : (1 : F) = 0 := congrFun (congrArg Subtype.val h) u
    exact one_ne_zero e

theorem bound (A : ι → ι → F) (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) :
    cost A ≤ Fintype.card ι - 3 := by
  by_cases hex : ∃ i j, A i j = 1
  · obtain ⟨i,j,h⟩ := hex
    have h₁ := two_le (hz i) (hz j) h ((hs j i).trans h)
    have h₂ := one_le A i
    unfold cost
    omega
  · have h0 : ∀ i j, A i j = 0 := by
      intro i j
      have hn : A i j ≠ 1 := fun h => hex ⟨i,j,h⟩
      exact (show ∀ z : ZMod 2, z ≠ 1 → z = 0 by decide) _ hn
    have hk : (edges A).ker = ⊤ := by
      apply top_unique
      intro x _
      apply LinearMap.mem_ker.mpr
      funext i j
      change A i j * (x i - x j) = 0
      rw [h0, zero_mul]
    have hb : blocks A = Fintype.card ι := by unfold blocks; rw [hk]; simp
    unfold cost
    omega
end Knot.Count
