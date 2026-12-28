module

public import Move.CDerived

@[expose] public section


/-! The derived module and its shift are intrinsic to the marked group.
No presentation occurs in this module. -/
noncomputable section
namespace Knot.Alex
variable {G H : Type} [Group G] [Group H] (e : G ≃* H)

def restrictDerived : commutator G ≃* commutator H :=
  (e.subgroupMap (commutator G)).trans (MulEquiv.subgroupCongr (by
    rw [commutator,commutator,Subgroup.map_commutator,Subgroup.map_top,
      MonoidHom.range_eq_top.mpr e.surjective]))

theorem restrict_apply (x : commutator G) :
    (restrictDerived e x).val = e x.val := rfl

def induced : Derived G ≃* Derived H :=
  MulEquiv.abelianizationCongr (restrictDerived e)

theorem natural (m : G) (x : Derived G) :
    induced e (shift m x) = shift (e m) (induced e x) := by
  induction x using QuotientGroup.induction_on with
  | _ x =>
    change Abelianization.of (restrictDerived e (MulAut.conjNormal m x)) =
      Abelianization.of (MulAut.conjNormal (e m) (restrictDerived e x))
    apply congrArg
    apply Subtype.ext
    rw [restrict_apply,MulAut.conjNormal_apply,MulAut.conjNormal_apply,
      map_mul,map_mul,map_inv,restrict_apply]

theorem same_shift (m n : G) (h : Abelianization.of m = Abelianization.of n) :
    shift m = shift n := by
  let a : commutator G := ⟨m*n⁻¹, by rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,
    map_inv,h,mul_inv_cancel]⟩
  apply MulEquiv.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ x =>
    change Abelianization.of (MulAut.conjNormal (H:=commutator G) m x) =
      Abelianization.of (MulAut.conjNormal (H:=commutator G) n x)
    have k : MulAut.conjNormal m x = a * MulAut.conjNormal n x * a⁻¹ := by
      apply Subtype.ext
      simp only [MulAut.conjNormal_apply,Subgroup.coe_mul,Subgroup.coe_inv,a,mul_inv_rev]
      simp [mul_assoc]
    rw [k,map_mul,map_mul,map_inv,mul_comm (Abelianization.of a),mul_assoc,
      mul_inv_cancel,mul_one]

theorem inverse_shift (m : G) (x : Derived G) :
    shift m⁻¹ (shift m x) = x := by
  induction x using QuotientGroup.induction_on with
  | _ x =>
    change Abelianization.of (MulAut.conjNormal (H:=commutator G) m⁻¹ (MulAut.conjNormal m x)) =
      Abelianization.of x
    apply congrArg
    apply Subtype.ext
    simp

variable {M : Type} [AddCommGroup M] (s : M ≃+ M)

def transfer {m : G} {n : H} (h : Abelianization.of (e m) = Abelianization.of n) :
    Probe s m ≃ Probe s n where
  toFun f := ⟨f.val.comp (induced e).symm.toMonoidHom,by
    intro y
    obtain ⟨x,rfl⟩ := (induced e).surjective y
    simp only [← same_shift _ _ h,← natural,MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
    exact f.property x⟩
  invFun f := ⟨f.val.comp (induced e).toMonoidHom,by
    intro x
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,natural,same_shift _ _ h]
    exact f.property _⟩
  left_inv f := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    simp
  right_inv f := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    simp

def invert (m : G) : Probe s m⁻¹ ≃ Probe s.symm m :=
  Equiv.subtypeEquivRight fun f => by
    constructor
    · intro h x
      apply s.injective
      simpa only [inverse_shift,s.apply_symm_apply] using (h (shift m x)).symm
    · intro h x
      have k := h (shift m⁻¹ x)
      rw [show shift m (shift m⁻¹ x) = x by simpa using inverse_shift m⁻¹ x] at k
      rw [k,s.apply_symm_apply]

end Knot.Alex
