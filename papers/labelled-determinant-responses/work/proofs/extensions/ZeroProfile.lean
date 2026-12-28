module
public import BuiltOrder
public import GenZero

@[expose] public section
noncomputable section
namespace Knot.Geometry.ClassicalProjection
open Knot.Sheets Knot.Alex

/-- At zero sites, all three profiles are the constant one. The cover has
trivial fundamental group, so even the deck direction is immaterial. -/
theorem empty_cover_profile (C : ClassicalProjection) (k : C.KnotLift)
    [IsEmpty C.Site] (x : C.Complement k) :
    (∀ s : Finset C.Site, C.table k s = 1) ∧
    (Palette.profile C.drawing (C.projection.above k) = fun _ _ => 1) ∧
    Cyclic.Represents (Palette.profile C.drawing (C.projection.above k)) 1 ∧
    (∀ m : C.PiOne k x, Alex.profile m = (fun _ _ => 1) ∧ Alex.IsOrder m 1) ∧
    ∃ f : C.PiOne k x ≃* Multiplicative ℤ,
      let T := system (routes C k x) f.toMonoidHom
      let a := anchor (routes C k x) f.toMonoidHom
      PathConnectedSpace (Total T) ∧ Subsingleton (FundamentalGroup (Total T) a) ∧
      ∃ hp : IsAddQuotientCoveringMap (down T) ℤ,
        (∀ g : C.PiOne k x, Cover.number hp a g = f g) ∧
        ∀ n : ℤ, Nonempty (Path (n +ᵥ a) a) ∧
          ∀ q : Path (n +ᵥ a) a, Cover.counts a n hp q = (fun _ _ => 1) ∧
            Cyclic.Represents (Cover.counts a n hp q) 1 := by
  obtain ⟨e⟩ := C.empty_wirtinger k inferInstance x
  let f := e.symm
  have ab : Abelianization (C.PiOne k x) ≃* Multiplicative ℤ :=
    (MulEquiv.abelianizationCongr f).trans Abelianization.equivOfComm.symm
  have bot : commutator (C.PiOne k x) = ⊥ := le_bot_iff.mp <|
    (Abelianization.commutator_subset_ker f.toMonoidHom).trans
      (le_of_eq ((MonoidHom.ker_eq_bot_iff _).mpr f.injective))
  have sub : Subsingleton (commutator (C.PiOne k x)) := by rw [bot]; infer_instance
  have subd : Subsingleton (Derived (C.PiOne k x)) :=
    (QuotientGroup.mk'_surjective _).subsingleton
  have rep : Cyclic.Represents (fun _ _ => 1) 1 :=
    Cyclic.trivial_profile _ (fun _ _ _ => rfl)
  have palette : Palette.profile C.drawing (C.projection.above k) = fun _ _ => 1 := by
    funext n w
    exact Palette.empty_paint _ _ w
  have gr (m : C.PiOne k x) : Alex.profile m = fun _ _ => 1 := by
    funext n w
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨1, ?_⟩, ?_⟩
    · intro z
      exact (map_zero (scale w)).symm
    · intro y
      apply Subtype.ext
      apply MonoidHom.ext
      intro z
      rw [Subsingleton.elim z 1, map_one, map_one]
  refine ⟨fun s => (C.crossing_free k s).1, palette, by rw [palette]; exact rep,
    fun m => ⟨gr m, by rw [IsOrder, gr]; exact rep⟩, f, ?_⟩
  let T := system (routes C k x) f.toMonoidHom
  let a := anchor (routes C k x) f.toMonoidHom
  obtain ⟨conn, hp, h⟩ := build_from_degree C k f.toMonoidHom f.surjective
  let _ : PathConnectedSpace (Total T) := conn
  have _ : Subsingleton (commutator (FundamentalGroup (C.Complement k) (down T a))) := sub
  have upstairs : Subsingleton (FundamentalGroup (Total T) a) :=
    (Cover.loops hp a ab).symm.surjective.subsingleton
  refine ⟨conn, upstairs, hp, h, fun n => ⟨PathConnectedSpace.joined _ _, ?_⟩⟩
  intro q
  have hc : Cover.counts a n hp q = fun _ _ => 1 := by
    funext l w
    exact (Nat.card_congr (Cover.probes hp a n q ab (scale w)).symm).trans
      (congrFun (congrFun (gr (Cover.around a n hp q)) l) w)
  exact ⟨hc, by rw [hc]; exact rep⟩

end Knot.Geometry.ClassicalProjection
