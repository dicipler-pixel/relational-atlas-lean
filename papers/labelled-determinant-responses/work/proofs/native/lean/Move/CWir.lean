module

public import Move.CAffine

@[expose] public section

/-! The full Wirtinger presentation, with every crossing relation.
Use an isomorphism into a target group, so that no topological premise
about the Alexander invariant enters the group-theoretic argument. -/
noncomputable section
namespace Knot.Alex
open Wir
variable {ι : Type} [Fintype ι] (g : Drawing ι) (v : ι → Bool) (r : ι)

def left (i : ι) := if g.turn i ^^ v i then incoming g.visits v r i else i
def top (i : ι) := upper g.visits v r i
def right (i : ι) := if g.turn i ^^ v i then i else incoming g.visits v r i

abbrev Wirtinger := PresentedGroup (Set.range (relator g v r))

def gen (i : ι) : Wirtinger g v r := PresentedGroup.of i

theorem crossing (i : ι) :
    gen g v r (top g v r i) * gen g v r (left g v r i) =
    gen g v r (right g v r i) * gen g v r (top g v r i) := by
  have e := PresentedGroup.one_of_mem (show relator g v r i ∈ Set.range (relator g v r) from ⟨i,rfl⟩)
  simp only [relator,conjugation,map_mul,map_inv,one_mul,mul_inv_eq_iff_eq_mul] at e
  exact e

variable {G : Type} [Group G]
def lift (x : ι → G) (h : ∀ i, x (top g v r i) * x (left g v r i) =
    x (right g v r i) * x (top g v r i)) : Wirtinger g v r →* G :=
  PresentedGroup.toGroup (f:=x) (by
    rintro _ ⟨i,rfl⟩
    simp only [relator,conjugation,map_mul,map_inv,FreeGroup.lift_apply_of,one_mul,
      mul_inv_eq_iff_eq_mul]
    exact h i)

theorem lift_apply (x : ι → G) (h) (i : ι) : lift g v r x h (gen g v r i) = x i :=
  PresentedGroup.toGroup.of _

variable (p : Wirtinger g v r ≃* G)

def meridian (i : ι) := p (gen g v r i)

theorem generators (L : Subgroup G) (h : ∀ i, meridian g v r p i ∈ L) (a : G) : a ∈ L := by
  obtain ⟨z,rfl⟩ := p.surjective a
  exact PresentedGroup.generated_by _ (L.comap p.toMonoidHom) h z

def degree : G →* Multiplicative ℤ :=
  (lift g v r (fun _ => Multiplicative.ofAdd (1:ℤ)) (fun _ => rfl)).comp p.symm.toMonoidHom

theorem degree_one (i : ι) : degree g v r p (meridian g v r p i) = Multiplicative.ofAdd 1 := by
  unfold meridian degree
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply,lift_apply]

theorem degree_onto (c : ι) : Function.Surjective (degree g v r p) := by
  intro n
  refine ⟨meridian g v r p c ^ n.toAdd,?_⟩
  rw [map_zpow,degree_one]
  apply Multiplicative.toAdd.injective
  simp

theorem deck_independent (c j : ι) :
    deck (degree g v r p) (meridian g v r p c) =
    deck (degree g v r p) (meridian g v r p j) :=
  deck_eq _ _ _ ((degree_one _ _ _ _ c).trans (degree_one _ _ _ _ j).symm)

variable {M : Type} [AddCommGroup M] (s : M ≃+ M)

def affine (x : M) : Equiv.Perm M where
  toFun z := x + s z
  invFun z := s.symm (z - x)
  left_inv z := by simp
  right_inv z := by simp

def Law (x : ι → M) := ∀ i,
  x (top g v r i) + s (x (left g v r i)) = x (right g v r i) + s (x (top g v r i))

def act (x : ι → M) (h : Law g v r s x) : G →* Equiv.Perm M :=
  (lift g v r (fun i => affine s (x i)) (by
    intro i
    apply Equiv.Perm.ext
    intro z
    change x (top g v r i) + s (x (left g v r i) + s z) =
      x (right g v r i) + s (x (top g v r i) + s z)
    rw [map_add,map_add,← add_assoc,h i,add_assoc])).comp p.symm.toMonoidHom

theorem act_meridian (x : ι → M) (h : Law g v r s x) (i : ι) (z : M) :
    act g v r p s x h (meridian g v r p i) z = x i + s z := by
  unfold act meridian
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply,lift_apply]
  rfl

theorem act_correct (x : ι → M) (h : Law g v r s x) :
    ∀ a, a ∈ correct (degree g v r p) s (act g v r p s x h) := by
  apply generators g v r p
  intro i z y
  rw [act_meridian,act_meridian,linearPart,degree_one,map_add,← add_assoc]
  change _ = _ + ((s.toEquiv : Equiv.Perm M) ^ (1:ℤ)) y
  rw [zpow_one]
  rfl

end Knot.Alex
