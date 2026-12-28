import Mathlib.GroupTheory.PresentedGroup

/-! PASS2 builder: reconstruct a based presentation from exact free-word data.
This is independent of, and does not import, the geometric knot project. -/
namespace M12Pass2

noncomputable section
open Set

variable {ι G : Type*} [Group G]

/-- The universal map determined by generators whose free-word kernel is exactly
the normal closure of `R`. Only the kernel equality is needed to define it. -/
def presentationHom (R : Set (FreeGroup ι)) (m : ι → G)
    (hk : (FreeGroup.lift m).ker = Subgroup.normalClosure R) :
    PresentedGroup R →* G :=
  PresentedGroup.toGroup (f := m) (by
    intro r hr
    rw [← MonoidHom.mem_ker, hk]
    exact Subgroup.subset_normalClosure hr)

@[simp] theorem presentationHom_mk (R : Set (FreeGroup ι)) (m : ι → G)
    (hk : (FreeGroup.lift m).ker = Subgroup.normalClosure R) (w : FreeGroup ι) :
    presentationHom R m hk (PresentedGroup.mk R w) = FreeGroup.lift m w := rfl

@[simp] theorem presentationHom_of (R : Set (FreeGroup ι)) (m : ι → G)
    (hk : (FreeGroup.lift m).ker = Subgroup.normalClosure R) (i : ι) :
    presentationHom R m hk (PresentedGroup.of i) = m i :=
  PresentedGroup.toGroup.of _

/-- Surjectivity and exactness of the free-word map give a group equivalence.
The two directions are proved independently: onto by quotient induction and
one-to-one by turning a word difference into an element of the normal closure. -/
def presentationEquiv (R : Set (FreeGroup ι)) (m : ι → G)
    (hs : Function.Surjective (FreeGroup.lift m))
    (hk : (FreeGroup.lift m).ker = Subgroup.normalClosure R) :
    PresentedGroup R ≃* G := by
  let f := presentationHom R m hk
  have eval (w : FreeGroup ι) : f (PresentedGroup.mk R w) = FreeGroup.lift m w := rfl
  have fs : Function.Surjective f := by
    intro y
    obtain ⟨w, hw⟩ := hs y
    exact ⟨PresentedGroup.mk R w, (eval w).trans hw⟩
  have fi : Function.Injective f := by
    intro a b hab
    induction a using PresentedGroup.induction_on with
    | H w =>
      induction b using PresentedGroup.induction_on with
      | H v =>
        rw [eval, eval] at hab
        apply eq_of_mul_inv_eq_one
        rw [← map_inv, ← map_mul, PresentedGroup.mk_eq_one_iff]
        rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel]
  exact MulEquiv.ofBijective f ⟨fi, fs⟩

@[simp] theorem presentationEquiv_mk (R : Set (FreeGroup ι)) (m : ι → G)
    (hs : Function.Surjective (FreeGroup.lift m))
    (hk : (FreeGroup.lift m).ker = Subgroup.normalClosure R) (w : FreeGroup ι) :
    presentationEquiv R m hs hk (PresentedGroup.mk R w) = FreeGroup.lift m w := rfl

@[simp] theorem presentationEquiv_of (R : Set (FreeGroup ι)) (m : ι → G)
    (hs : Function.Surjective (FreeGroup.lift m))
    (hk : (FreeGroup.lift m).ker = Subgroup.normalClosure R) (i : ι) :
    presentationEquiv R m hs hk (PresentedGroup.of i) = m i := by
  change presentationEquiv R m hs hk (PresentedGroup.mk R (FreeGroup.of i)) = m i
  rw [presentationEquiv_mk, FreeGroup.lift_apply_of]

#print axioms presentationHom
#print axioms presentationEquiv
#print axioms presentationEquiv_of

end
end M12Pass2
