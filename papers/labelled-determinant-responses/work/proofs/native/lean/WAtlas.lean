module
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace Knot.Wall
open Set Topology Filter

/-- Values are allowed to jump across a cut. On an overlap only the
increments must agree in a neighborhood of each common point. -/
structure Atlas (X B G : Type) [TopologicalSpace X] [Group G] where
  patch : B → Set X
  value : B → X → G
  opens : ∀ i, IsOpen (patch i)
  covers : ∀ x, ∃ i, x ∈ patch i
  glue : ∀ i j x, x ∈ patch i → x ∈ patch j →
    ∀ᶠ y in 𝓝 x, value i y * (value i x)⁻¹ = value j y * (value j x)⁻¹

namespace Atlas
variable {X B G : Type} [TopologicalSpace X] [Group G] (A : Atlas X B G)

structure Total (A : Atlas X B G) where
  base : X
  label : G

def inc (i : B) (x y : X) := A.value i y * (A.value i x)⁻¹

def Spread (S : Set (Total A)) : Prop :=
  ∀ a ∈ S, ∀ i, a.base ∈ A.patch i →
    ∀ᶠ y in 𝓝 a.base, (⟨y,A.inc i a.base y * a.label⟩ : Total A) ∈ S

instance top : TopologicalSpace (Total A) where
  IsOpen := A.Spread
  isOpen_univ _ _ _ _ := Eventually.of_forall (fun _ => mem_univ _)
  isOpen_inter _ _ hs ht a ha i hi := (hs a ha.1 i hi).and (ht a ha.2 i hi)
  isOpen_sUnion _ h a ha i hi := by
    obtain ⟨U,o,u⟩ := mem_sUnion.mp ha
    exact (h U o a u i hi).mono fun _ hx => mem_sUnion.mpr ⟨U,o,hx⟩

/-- Right multiplication by the inverse commutes with left transport. -/
instance act : MulAction G (Total A) where
  smul g a := ⟨a.base,a.label*g⁻¹⟩
  one_smul a := by change Total.mk a.base (a.label*1⁻¹) = a; simp
  mul_smul g h a := by
    change Total.mk a.base (a.label*(g*h)⁻¹) = Total.mk a.base ((a.label*h⁻¹)*g⁻¹)
    rw [mul_inv_rev,mul_assoc]

def down (a : Total A) := a.base

theorem continuous_down : Continuous A.down := by
  refine continuous_def.mpr fun S o => ?_
  change A.Spread _
  intro a ha _ _
  exact o.mem_nhds ha

theorem open_down : IsOpenMap A.down := by
  intro S h
  change A.Spread S at h
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨i,hi⟩ := A.covers a.base
  exact (h a ha i hi).mono fun _ u => ⟨_,u,rfl⟩

theorem translate (g : G) : Continuous (g • · : Total A → Total A) := by
  refine continuous_def.mpr fun U h => ?_
  change A.Spread U at h
  change A.Spread _
  intro a ha i hi
  apply (h (g • a) ha i hi).mono
  intro y k
  change (⟨y,A.inc i a.base y * a.label * g⁻¹⟩ : Total A) ∈ U
  rw [mul_assoc]
  exact k

def slice (i : B) (g : G) : Set (Total A) :=
  {a | a.base ∈ A.patch i ∧ a.label = A.value i a.base * g}

theorem open_slice (i : B) (g : G) : IsOpen (A.slice i g) := by
  change A.Spread _
  rintro a ⟨u,e⟩ j v
  filter_upwards [(A.opens i).mem_nhds u, A.glue j i a.base v u] with y z k
  refine ⟨z,?_⟩
  change A.inc j a.base y * a.label = A.value i y * g
  rw [inc,k,e,mul_assoc,inv_mul_cancel_left]

theorem quotient : IsQuotientCoveringMap A.down G := by
  have s : Function.Surjective A.down := fun x => ⟨⟨x,1⟩,rfl⟩
  refine { toIsQuotientMap := A.open_down.isQuotientMap A.continuous_down s
           continuous_const_smul := A.translate
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · rintro ⟨x,g⟩ ⟨y,h⟩
    constructor
    · intro e
      change x = y at e
      subst y
      exact ⟨g⁻¹*h,show Total.mk x (h * (g⁻¹*h)⁻¹) = (⟨x,g⟩ : Total A) by simp⟩
    · rintro ⟨m,e⟩
      exact (congrArg Total.base e).symm
  · intro a
    obtain ⟨i,hi⟩ := A.covers a.base
    let g := (A.value i a.base)⁻¹ * a.label
    have u : a ∈ A.slice i g := ⟨hi,by simp [g]⟩
    refine ⟨_,(A.open_slice i g).mem_nhds u,?_⟩
    rintro n ⟨_,⟨b,⟨_,e⟩,rfl⟩,_,k⟩
    change b.label * n⁻¹ = A.value i b.base * g at k
    rw [← e] at k
    exact inv_eq_one.mp (mul_left_cancel (k.trans (mul_one _).symm))

end Atlas
end Knot.Wall
