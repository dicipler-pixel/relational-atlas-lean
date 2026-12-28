module

public import Move.CDeck
public import Move.Intrinsic

@[expose] public section


/-! From a supplied connected infinite cyclic cover to the polynomial.
The observed counts involve only loops upstairs and the actual deck
translation. A Wirtinger presentation supplies the comparison with the
diagram. The direction of the generator is selected by monodromy. -/
noncomputable section
namespace Knot.Alex.Cover
open FundamentalGroup
variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
  [AddAction ℤ E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ) (a : E)
  (n : ℤ) (q : Path (n +ᵥ a) a)

def Tests (hp : IsAddQuotientCoveringMap p ℤ) (q : Path (n +ᵥ a) a)
    {M : Type} [AddCommGroup M] (s : M ≃+ M) :=
  {f : Abelianization (FundamentalGroup E a) →* Multiplicative M // ∀ z,
    (f (MulEquiv.abelianizationCongr (turn a n hp q) z)).toAdd = s (f z).toAdd}

def counts (hp : IsAddQuotientCoveringMap p ℤ) (q : Path (n +ᵥ a) a) : Cyclic.Profile :=
  fun _ T => Nat.card (Tests a n hp q (scale T))

variable [PathConnectedSpace E]
def probes (e : Abelianization (FundamentalGroup X (p a)) ≃* Multiplicative ℤ)
    {M : Type} [AddCommGroup M] (s : M ≃+ M) :
    Probe s (around a n hp q) ≃ Tests a n hp q s where
  toFun f := ⟨f.val.comp (module hp a e).toMonoidHom,by
    intro z
    rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,deck_compatibility]
    exact f.property _⟩
  invFun f := ⟨f.val.comp (module hp a e).symm.toMonoidHom,by
    intro z
    obtain ⟨x,rfl⟩ := (module hp a e).surjective z
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,← deck_compatibility,
      MulEquiv.symm_apply_apply]
    exact f.property x⟩
  left_inv f := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro z
    simp
  right_inv f := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro z
    simp

theorem same_counts (e : Abelianization (FundamentalGroup X (p a)) ≃* Multiplicative ℤ)
    (m : FundamentalGroup X (p a)) (h : number hp a m = Multiplicative.ofAdd (-n)) :
    counts a n hp q = profile m := by
  have d : Abelianization.of (around a n hp q) = Abelianization.of m := by
    have u : around a n hp q * m⁻¹ ∈ (number hp a).ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,circuit_number,h,mul_inv_cancel]
    rw [kernel e _ (onto hp a),← Abelianization.ker_of,MonoidHom.mem_ker,
      map_mul,map_inv,mul_inv_eq_one] at u
    exact u
  rw [← mapped (MulEquiv.refl _) _ m d]
  funext l T
  exact Nat.card_congr (probes hp a n q e (scale T)).symm

variable {ι : Type} [Fintype ι] (g : Drawing ι) (v : ι → Bool) (r c : ι)
  (w : Wirtinger g v r ≃* FundamentalGroup X (p a))

theorem direction :
    (number hp a (meridian g v r w c)).toAdd = 1 ∨
    (number hp a (meridian g v r w c)).toAdd = -1 := by
  obtain ⟨z,hz⟩ := onto hp a (Multiplicative.ofAdd 1)
  have h := congrArg (Abelianization.lift (number hp a)) (ab_pow g v r w c z)
  rw [ab,map_zpow,Abelianization.lift_apply_of,Abelianization.lift_apply_of,hz] at h
  have u := congrArg Multiplicative.toAdd h.symm
  simp only [toAdd_zpow,toAdd_ofAdd,zsmul_eq_mul,Int.cast_id] at u
  exact Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm _ _).trans u)

variable [DecidableEq ι]
include w in
theorem order :
    ∃ j : ℤ, (j = 1 ∨ j = -1) ∧
      ∀ b : Path (j +ᵥ a) a, Cyclic.Represents (counts a j hp b) (Wir.alexander g v r c) := by
  let m := meridian g v r w c
  refine ⟨-(number hp a m).toAdd,?_,?_⟩
  · have h : (number hp a m).toAdd = 1 ∨ (number hp a m).toAdd = -1 :=
      direction hp a g v r c w
    omega
  · intro b
    rw [same_counts hp a _ b (cyclic g v r w c) m (by simp)]
    exact from_group g v r c w

end Knot.Alex.Cover
