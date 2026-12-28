module

public import Move.CNatural

@[expose] public section

/-! An unmarked isomorphism of two one-component groups may change
the orientation of the infinite cyclic quotient. The choice is global:
it applies at once to every target and every unit. -/
noncomputable section
namespace Knot.Alex
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  (g : Drawing ι) (v : ι → Bool) (r c : ι)
  {G : Type} [Group G] (p : Wirtinger g v r ≃* G)
  (g' : Drawing κ) (v' : κ → Bool) (r' c' : κ)
  {H : Type} [Group H] (q : Wirtinger g' v' r' ≃* H)
  (e : G ≃* H)

theorem orientation :
    Abelianization.of (e (meridian g v r p c)) = Abelianization.of (meridian g' v' r' q c') ∨
    Abelianization.of (e (meridian g v r p c)) = Abelianization.of (meridian g' v' r' q c')⁻¹ := by
  let a := meridian g v r p c
  let b := meridian g' v' r' q c'
  obtain ⟨z,hz⟩ := e.surjective b
  have h := congrArg (Abelianization.lift ((degree g' v' r' q).comp e.toMonoidHom))
    (ab_pow g v r p c z)
  rw [map_zpow,ab,Abelianization.lift_apply_of,Abelianization.lift_apply_of,
    MonoidHom.comp_apply,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,hz] at h
  have u : (degree g v r p z).toAdd * (degree g' v' r' q (e a)).toAdd = 1 := by
    have w := congrArg Multiplicative.toAdd h.symm
    simpa [a,b,degree_one] using w
  have k := ab_pow g' v' r' q c' (e a)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm _ _ |>.trans u) with l|l
  · left
    rw [l,zpow_one] at k
    exact k
  · right
    rw [l,zpow_neg,zpow_one] at k
    exact k

include p q e in
theorem comparison :
    (∀ (R : Type) [CommRing R] (T : Rˣ), Nonempty
      (Solutions g v r c T ≃ Solutions g' v' r' c' T)) ∨
    (∀ (R : Type) [CommRing R] (T : Rˣ), Nonempty
      (Solutions g v r c T ≃ Solutions g' v' r' c' T⁻¹)) := by
  rcases orientation g v r c p g' v' r' c' q e with h|h
  · left
    intro R _ T
    exact ⟨((scalarPresent g v r p c T).symm.trans (transfer e (scale T) h)).trans
      (scalarPresent g' v' r' q c' T)⟩
  · right
    intro R _ T
    have j := ((scalarPresent g v r p c T).symm.trans (transfer e (scale T) h)).trans
      (invert (scale T) (meridian g' v' r' q c'))
    have k : (scale T).symm = scale T⁻¹ := by ext; rfl
    rw [k] at j
    exact ⟨j.trans (scalarPresent g' v' r' q c' T⁻¹)⟩

end Knot.Alex
