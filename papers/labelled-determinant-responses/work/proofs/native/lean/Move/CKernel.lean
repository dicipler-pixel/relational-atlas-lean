module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.PresentedGroup
public import Knot.WirDerivative

@[expose] public section


/-! A group with a chosen surjection to the integers and a meridian.
The Alexander module is the abelianization of the kernel with the
automorphism induced by conjugation. We test it against arbitrary
abelian groups equipped with a distinguished automorphism. -/
noncomputable section
namespace Knot.Alex
variable {G : Type} [Group G] {M : Type} [AddCommGroup M]
variable (d : G →* Multiplicative ℤ) (m : G) (s : M ≃+ M)

abbrev ModuleGroup := Abelianization d.ker

def deck : ModuleGroup d ≃* ModuleGroup d :=
  MulEquiv.abelianizationCongr (MulAut.conjNormal (H:=d.ker) m)

def Character := {f : ModuleGroup d →* Multiplicative M //
  ∀ x, (f (deck d m x)).toAdd = s (f x).toAdd}

theorem deck_apply (x : d.ker) :
    deck d m (Abelianization.of x) = Abelianization.of (MulAut.conjNormal m x) := rfl

/-- The action on the module is independent of which meridian is lifted. -/
theorem deck_eq (n : G) (h : d m = d n) : deck d m = deck d n := by
  let a : d.ker := ⟨m*n⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]⟩
  suffices (deck d m).toMonoidHom = (deck d n).toMonoidHom from
    DFunLike.ext _ _ (fun x => congrArg (fun f : ModuleGroup d →* ModuleGroup d => f x) this)
  apply Abelianization.hom_ext
  apply MonoidHom.ext
  intro x
  change deck d m (Abelianization.of x) = deck d n (Abelianization.of x)
  have e : MulAut.conjNormal m x = a * MulAut.conjNormal n x * a⁻¹ := by
    apply Subtype.ext
    simp only [MulAut.conjNormal_apply,Subgroup.coe_mul,Subgroup.coe_inv,a,mul_inv_rev]
    simp [mul_assoc]
  rw [deck_apply,e,map_mul,map_mul,map_inv,mul_comm (Abelianization.of a),mul_assoc,
    mul_inv_cancel,mul_one,deck_apply]

variable {d m s}
variable (hm : d m = Multiplicative.ofAdd 1)
include hm

def reduced (hm : d m = Multiplicative.ofAdd 1) (g : G) : d.ker :=
  ⟨g * (m ^ (d g).toAdd)⁻¹, by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,hm,mul_inv_eq_one]
    apply Multiplicative.toAdd.injective
    simp⟩

theorem reduced_degree (g : G) (hg : d g = Multiplicative.ofAdd 1) :
    ((reduced hm g : d.ker) : G) = g*m⁻¹ := by simp [reduced,hg]

theorem reduced_ker (x : d.ker) : reduced hm x.val = x := by
  have h := MonoidHom.mem_ker.mp x.property
  apply Subtype.ext
  simp [reduced,h]

theorem reduced_mul (g h : G) (hg : d g = Multiplicative.ofAdd 1) :
    reduced hm (g*h) = reduced hm g * MulAut.conjNormal m (reduced hm h) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul,reduced_degree hm g hg,MulAut.conjNormal_apply]
  have e : (d (g*h)).toAdd = 1 + (d h).toAdd := by simp [hg]
  simp only [reduced,e,zpow_add,zpow_one,mul_inv_rev]
  simp [mul_assoc]

def coordinate (hm : d m = Multiplicative.ofAdd 1) (f : Character d m s) (g : G) : M :=
  (f.val (Abelianization.of (reduced hm g))).toAdd

theorem coordinate_one (f : Character d m s) : coordinate hm f 1 = 0 := by
  have e : reduced hm 1 = 1 := Subtype.ext (by simp [reduced])
  simp [coordinate,e]

theorem coordinate_meridian (f : Character d m s) : coordinate hm f m = 0 := by
  have e : reduced hm m = 1 := Subtype.ext (by rw [reduced_degree hm m hm,mul_inv_cancel]; rfl)
  simp [coordinate,e]

theorem coordinate_mul (f : Character d m s) (g h : G)
    (hg : d g = Multiplicative.ofAdd 1) :
    coordinate hm f (g*h) = coordinate hm f g + s (coordinate hm f h) := by
  unfold coordinate
  rw [reduced_mul hm g h hg,map_mul,map_mul,← deck_apply,← f.property]
  rfl

theorem coordinate_ext (f b : Character d m s)
    (h : ∀ g : G, coordinate hm f g = coordinate hm b g) : f = b := by
  apply Subtype.ext
  apply Abelianization.hom_ext
  apply MonoidHom.ext
  intro x
  apply Multiplicative.toAdd.injective
  have e := h x.val
  unfold coordinate at e
  rw [reduced_ker] at e
  exact e

end Knot.Alex
