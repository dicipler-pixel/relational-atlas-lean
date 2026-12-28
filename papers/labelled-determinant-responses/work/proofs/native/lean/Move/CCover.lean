module

public import Move.CComplement
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section


/-! For a connected infinite cyclic covering of the complement, the
fundamental group upstairs maps isomorphically to the commutator subgroup
downstairs whenever the latter group abelianizes to the integers. No
prior identification of the cover's monodromy is assumed. -/
noncomputable section
namespace Knot.Alex.Cover
open FundamentalGroup
variable {G : Type} [Group G]

theorem kernel (e : Abelianization G ≃* Multiplicative ℤ)
    (d : G →* Multiplicative ℤ) (h : Function.Surjective d) :
    d.ker = commutator G := by
  let a := (Abelianization.lift d).comp e.symm.toMonoidHom
  let n := a (Multiplicative.ofAdd 1)
  have gen (x : Multiplicative ℤ) : a x = n ^ x.toAdd := by
    unfold n
    rw [← map_zpow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp
  have eval (x : G) : d x = n ^ (e (Abelianization.of x)).toAdd := by
    rw [← gen]
    simp [a]
  obtain ⟨z,hz⟩ := h (Multiplicative.ofAdd 1)
  rw [eval] at hz
  have hn : n.toAdd ≠ 0 := by
    have w := congrArg Multiplicative.toAdd hz
    simp at w
    exact right_ne_zero_of_mul_eq_one w
  apply le_antisymm _ (Abelianization.commutator_subset_ker _)
  intro g hg
  rw [MonoidHom.mem_ker,eval] at hg
  have k := congrArg Multiplicative.toAdd hg
  simp [hn] at k
  rw [← Abelianization.ker_of,MonoidHom.mem_ker]
  exact k

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
  [AddAction ℤ E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ) (a : E)

def down (hp : IsAddQuotientCoveringMap p ℤ) (a : E) :
    FundamentalGroup E a →* FundamentalGroup X (p a) :=
  mapOfEq ⟨p,hp.continuous⟩ (x:=a) rfl

theorem down_path (u : FundamentalGroup E a) :
    (down hp a u).toPath = u.toPath.map ⟨p,hp.continuous⟩ := by
  rw [down,mapOfEq_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

theorem down_injective : Function.Injective (down hp a) := by
  intro u v h
  have k := congrArg FundamentalGroup.toPath h
  rw [down_path,down_path] at k
  exact congrArg (fun z : Path.Homotopic.Quotient a a => fromPath z)
    (hp.isCoveringMap.injective_path_homotopic_map a a k)

def number (hp : IsAddQuotientCoveringMap p ℤ) (a : E) :
    FundamentalGroup X (p a) →* Multiplicative ℤ :=
  MulOpposite.opMulEquiv.symm.toMonoidHom.comp
    (hp.fundamentalGroupToMulOpposite (x:=p a) ⟨a,rfl⟩)

theorem downstairs : (number hp a).ker = (down hp a).range := by
  let b : p ⁻¹' {p a} := ⟨a,rfl⟩
  have eq : (number hp a).ker = (hp.fundamentalGroupToMulOpposite b).ker := by
    apply Subgroup.ext
    intro u
    simp only [MonoidHom.mem_ker,number,MonoidHom.comp_apply,b]
    exact map_eq_one_iff _ MulOpposite.opMulEquiv.symm.injective
  rw [eq,hp.ker_fundamentalGroupToMulOpposite b,hp.ker_monodromyPerm b]
  rfl

variable [PathConnectedSpace E]
variable (e : Abelianization (FundamentalGroup X (p a)) ≃* Multiplicative ℤ)

theorem onto : Function.Surjective (number hp a) :=
  MulOpposite.opMulEquiv.symm.surjective.comp
    (hp.fundamentalGroupToMulOpposite_surjective (x:=p a) ⟨a,rfl⟩)

def loops (e : Abelianization (FundamentalGroup X (p a)) ≃* Multiplicative ℤ) :
    FundamentalGroup E a ≃* commutator (FundamentalGroup X (p a)) :=
  (MonoidHom.ofInjective (down_injective hp a)).trans
    (MulEquiv.subgroupCongr ((downstairs hp a).symm.trans (kernel e _ (onto hp a))))

def module (e : Abelianization (FundamentalGroup X (p a)) ≃* Multiplicative ℤ) :
    Abelianization (FundamentalGroup E a) ≃* Derived (FundamentalGroup X (p a)) :=
  MulEquiv.abelianizationCongr (loops hp a e)

theorem loops_apply (u : FundamentalGroup E a) : (loops hp a e u).val = down hp a u := rfl

end Knot.Alex.Cover
