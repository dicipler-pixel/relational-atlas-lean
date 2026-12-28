module

public import Move.CKernel

@[expose] public section

/-! Affine permutation representations and the action of the meridian.
The exponent determines the linear part. Restriction to the degree-zero
subgroup acts by translations, hence factors through the abelianization. -/
noncomputable section
namespace Knot.Alex

variable {G : Type} [Group G] {M : Type} [AddCommGroup M]
variable (d : G →* Multiplicative ℤ) (s : M ≃+ M)
  (a : G →* Equiv.Perm M)

def linearPart (g : G) : Equiv.Perm M := (s.toEquiv : Equiv.Perm M) ^ (d g).toAdd

theorem linear_mul (g h : G) : linearPart d s (g*h) = linearPart d s g * linearPart d s h := by
  simp [linearPart,zpow_add]

theorem linear_inv (g : G) : linearPart d s g⁻¹ = (linearPart d s g)⁻¹ := by
  simp [linearPart,zpow_neg]

def correct : Subgroup G where
  carrier := {g | ∀ z x, a g (z+x) = a g z + linearPart d s g x}
  one_mem' := by intro z x; simp [linearPart]
  mul_mem' := by
    intro g h hg hh z x
    change ∀ z x, a g (z+x) = a g z + linearPart d s g x at hg
    change ∀ z x, a h (z+x) = a h z + linearPart d s h x at hh
    rw [map_mul,linear_mul,Equiv.Perm.mul_apply,hh,hg]
    rfl
  inv_mem' := by
    intro g hg z x
    change ∀ z x, a g (z+x) = a g z + linearPart d s g x at hg
    rw [map_inv,linear_inv]
    apply (a g).injective
    rw [hg]
    simp

def intertwines (u : G → M) : Subgroup G where
  carrier := {g | ∀ z, u (g*z) = a g (u z)}
  one_mem' := by intro z; simp
  mul_mem' := by
    intro g h hg hh z
    change ∀ z, u (g*z) = a g (u z) at hg
    change ∀ z, u (h*z) = a h (u z) at hh
    rw [mul_assoc,hg,hh,map_mul]; rfl
  inv_mem' := by
    intro g hg z
    change ∀ z, u (g*z) = a g (u z) at hg
    rw [map_inv]
    apply (a g).injective
    rw [← hg]
    simp

variable {d s a}
variable (ha : ∀ g, g ∈ correct d s a)
include ha

theorem translate (g : d.ker) (z : M) : a g.val z = a g.val 0 + z := by
  have h : ∀ z x, a g.val (z+x) = a g.val z + linearPart d s g.val x := ha g.val
  simpa [linearPart,MonoidHom.mem_ker.mp g.property] using h 0 z

def restrictHom (ha : ∀ g, g ∈ correct d s a) : d.ker →* Multiplicative M where
  toFun x := Multiplicative.ofAdd (a x.val 0)
  map_one' := by simp
  map_mul' := by
    intro x y
    apply Multiplicative.toAdd.injective
    change a (x.val*y.val) 0 = a x.val 0 + a y.val 0
    rw [map_mul,Equiv.Perm.mul_apply,translate ha x]

variable {m : G} (hs : ∀ z, a m z = s z)
include hs

omit ha in
theorem fixes_inv : a m⁻¹ 0 = 0 := by
  apply (a m).injective
  have e : a m (a m⁻¹ 0) = 0 := by rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel];simp
  rw [e,hs,map_zero]

def induce (ha : ∀ g, g ∈ correct d s a) (hs : ∀ z, a m z = s z) :
    Character d m s :=
  ⟨Abelianization.lift (restrictHom ha),by
   intro x
   induction x using QuotientGroup.induction_on with
   | _ x =>
     change (Abelianization.lift (restrictHom ha) (deck d m (Abelianization.of x))).toAdd = _
     rw [deck_apply,Abelianization.lift_apply_of]
     change a (↑(MulAut.conjNormal (H:=d.ker) m x)) 0 = s (a x.val 0)
     rw [MulAut.conjNormal_apply,map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
       fixes_inv hs,hs]⟩

theorem coordinate_induce (hm : d m = Multiplicative.ofAdd 1) (g : G)
    (hg : d g = Multiplicative.ofAdd 1) :
    coordinate hm (induce ha hs) g = a g 0 := by
  change a (↑(reduced hm g)) 0 = _
  rw [reduced_degree hm g hg,map_mul,Equiv.Perm.mul_apply,fixes_inv hs]

end Knot.Alex
