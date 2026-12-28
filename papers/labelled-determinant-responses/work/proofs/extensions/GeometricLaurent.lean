module
public import LaurentSquare
public import MarkedChoice

@[expose] public section
noncomputable section
namespace Knot.Geometry.ClassicalProjection
open Knot.Sheets Knot.Alex

/-- The square Laurent presentation and the finite profile refer to the
same constructed cover, using translation by −1 followed by any return path.
The upstairs module here is the abelianization of the upstairs fundamental group. -/
theorem geometric_laurent (C : ClassicalProjection) (k : C.KnotLift)
    (r c : C.Site) (x : C.Complement k) :
    let d := degree C.drawing (C.projection.above k) r (C.wirtinger k r x)
    let T := system (routes C k x) d
    let a := anchor (routes C k x) d
    PathConnectedSpace (Total T) ∧
    ∃ hp : IsAddQuotientCoveringMap (down T) ℤ,
      (∀ g : C.PiOne k x, Cover.number hp a g = d g) ∧
      Nonempty (Path ((-1 : ℤ) +ᵥ a) a) ∧
      ∀ q : Path ((-1 : ℤ) +ᵥ a) a,
        Cyclic.Represents (Cover.counts a (-1) hp q)
          (Wir.alexander C.drawing (C.projection.above k) r c) ∧
        let τ := MulEquiv.abelianizationCongr (Cover.turn a (-1) hp q)
        letI := deckModule (MulEquiv.toAdditive τ)
        ∃ S : (squareRelations C.drawing (C.projection.above k) r c).Solution
            (Additive (Abelianization (FundamentalGroup (Total T) a))),
          S.IsPresentation := by
  intro d T a
  obtain ⟨conn, hp, h, path, profile⟩ := C.geometric_order k r c x
  refine ⟨conn, hp, h, path, fun q => ⟨profile q, ?_⟩⟩
  let τ := MulEquiv.abelianizationCongr (Cover.turn a (-1) hp q)
  let _ := deckModule (MulEquiv.toAdditive τ)
  let m := meridian C.drawing (C.projection.above k) r (C.wirtinger k r x) c
  let _ := deckModule (MulEquiv.toAdditive (deck d m))
  let b : C.PiOne k x := Cover.around a (-1) hp q
  have hm : d m = d b := by
    rw [← h b, Cover.circuit_number, neg_neg]
    exact degree_one _ _ _ _ _
  have ker : (Cover.down hp a).range = d.ker := by
    rw [← Cover.downstairs hp a, show Cover.number hp a = d from MonoidHom.ext h]
    rfl
  let L : FundamentalGroup (Total T) a ≃* d.ker :=
    (MonoidHom.ofInjective (Cover.down_injective hp a)).trans (MulEquiv.subgroupCongr ker)
  let e := MulEquiv.abelianizationCongr L
  have intertwine (z : Abelianization (FundamentalGroup (Total T) a)) :
      e (τ z) = deck d m (e z) := by
    rw [deck_eq d m b hm]
    induction z using QuotientGroup.induction_on with
    | _ w =>
      change Abelianization.of (L (Cover.turn a (-1) hp q w)) =
        Abelianization.of (MulAut.conjNormal b (L w))
      apply congrArg
      apply Subtype.ext
      exact Cover.projected hp a (-1) q w
  let E : Additive (Abelianization (FundamentalGroup (Total T) a)) ≃ₗ[LaurentPolynomial ℤ]
      Additive (ModuleGroup d) :=
    { MulEquiv.toAdditive e with
      map_smul' := deck_linear (MulEquiv.toAdditive e).toAddMonoidHom (by
        intro y
        rw [deckModule_T, deckModule_T]
        exact congrArg Additive.ofMul (intertwine y.toMul)) }
  obtain ⟨S, hS, _⟩ := laurent_square C.drawing (C.projection.above k) r c (C.wirtinger k r x)
  exact ⟨_, hS.of_linearEquiv E.symm⟩

end Knot.Geometry.ClassicalProjection
