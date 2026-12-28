module
public import WAtlas

@[expose] public section
noncomputable section
namespace Knot.Wall
open Set Filter Topology

/-- The comparison is required only for pairs of test points in one
small neighborhood. The common point itself may lie on several cuts. -/
structure Sample (X B G : Type) [TopologicalSpace X] [Group G] where
  test : X → Prop
  dense : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ z ∈ U, test z
  patch : B → Set X
  opens : ∀ i, IsOpen (patch i)
  covers : ∀ x, ∃ i, x ∈ patch i
  raw : B → X → G
  compare : ∀ i j x, x ∈ patch i → x ∈ patch j → ∃ U ∈ 𝓝 x,
    ∀ y ∈ U, ∀ z ∈ U, test y → test z →
      raw i z * (raw i y)⁻¹ = raw j z * (raw j y)⁻¹

namespace Sample
variable {X B G : Type} [TopologicalSpace X] [Group G] (S : Sample X B G)

def Germ (i j : B) (x : X) (g : G) : Prop :=
  ∀ᶠ y in 𝓝 x, S.test y → (S.raw i y)⁻¹ * S.raw j y = g

theorem unique {i j : B} {x : X} {g h : G} (p : S.Germ i j x g) (q : S.Germ i j x h) :
    g = h := by
  obtain ⟨y,⟨a,b⟩,t⟩ := S.dense x _ (p.and q)
  exact (a t).symm.trans (b t)

theorem germ (i j : B) (x : X) (u : x ∈ S.patch i) (v : x ∈ S.patch j) :
    ∃ g, S.Germ i j x g := by
  obtain ⟨U,m,h⟩ := S.compare i j x u v
  obtain ⟨z,e,t⟩ := S.dense x _ m
  refine ⟨(S.raw i z)⁻¹ * S.raw j z,?_⟩
  unfold Germ
  filter_upwards [m] with y f w
  have b := h z e y f t w
  rw [← mul_right_inj (S.raw i y),mul_inv_cancel_left,← mul_assoc,b,mul_assoc,
    inv_mul_cancel,mul_one]

def ref (x : X) := (S.covers x).choose

open Classical in
def extend (i : B) (x : X) :=
  if S.test x then S.raw i x else
  if u : x ∈ S.patch i then
    (S.germ (S.ref x) i x (S.covers x).choose_spec u).choose else 1

theorem on_test (i : B) {x : X} (h : S.test x) : S.extend i x = S.raw i x := by
  simp [extend,h]

theorem ratio (i j : B) (x : X) (u : x ∈ S.patch i) (v : x ∈ S.patch j) :
    S.Germ i j x ((S.extend i x)⁻¹ * S.extend j x) := by
  by_cases p : S.test x
  · obtain ⟨g,h⟩ := S.germ i j x u v
    rw [S.on_test i p,S.on_test j p,show (S.raw i x)⁻¹ * S.raw j x = g from h.self_of_nhds p]
    exact h
  · have a : S.Germ (S.ref x) i x (S.extend i x) := by
      simp only [extend,ite_eq_right p,dite_eq_left u]
      exact (S.germ (S.ref x) i x (S.covers x).choose_spec u).choose_spec
    have b : S.Germ (S.ref x) j x (S.extend j x) := by
      simp only [extend,ite_eq_right p,dite_eq_left v]
      exact (S.germ (S.ref x) j x (S.covers x).choose_spec v).choose_spec
    unfold Germ at *
    filter_upwards [a,b] with y e f h
    rw [← e h,← f h,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

def atlas : Atlas X B G where
  patch := S.patch
  opens := S.opens
  covers := S.covers
  value := S.extend
  glue i j x u v := by
    have h := S.ratio i j x u v
    unfold Germ at h
    filter_upwards [(S.opens i).mem_nhds u,(S.opens j).mem_nhds v,eventually_eventually_nhds.mpr h]
      with y a b e
    have w := S.unique (S.ratio i j y a b) e
    rw [← mul_right_inj (S.extend i y)⁻¹,← mul_assoc,← mul_assoc,inv_mul_cancel,
      one_mul,w,mul_assoc,mul_inv_cancel,mul_one]

end Sample
end Knot.Wall
