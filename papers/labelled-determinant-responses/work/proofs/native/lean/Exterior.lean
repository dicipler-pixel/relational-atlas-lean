module
public import Escape
public import LocalBalls
public import SharpContrast
public import Knot.Classical

@[expose] public section
noncomputable section
namespace Knot.Sheets
open Set Topology Knot.Geometry Knot.Winding

variable (C : ClassicalProjection) (k : C.KnotLift)

abbrev missing : Set (Pt × ℝ) := (Set.range (C.projection.spaceCurve k))ᶜ

theorem open_missing : IsOpen (missing C k) :=
  (C.projection.spaceCurve_closedEmbedding k).isClosed_range.isOpen_compl

theorem projected_thin :
    IsNowhereDense (Prod.fst '' Set.range (C.projection.spaceCurve k)) := by
  have t := no_interior C.smooth.continuous (fun x => ⟨deriv C.f x,C.regular x,
    Projection.secant_of_strict (C.smooth.hasStrictDerivAt (x:=x) one_ne_zero)⟩)
  apply t.mono
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  obtain ⟨u,hu,rfl⟩ := AddCircle.eq_coe_Ico a
  refine ⟨u,Ico_subset_Icc_self hu,?_⟩
  rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self hu)]
  rfl

theorem complement_paths : PathConnectedSpace (missing C k) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  exact escape _ (isCompact_range (C.projection.spaceCurve_embedding k).continuous)
    (projected_thin C k)

theorem complement_local : LocalPaths (missing C k) := open_balls _ (open_missing C k)

theorem complement_lpc : LocallyPathConnectedSpace (missing C k) :=
  (open_missing C k).locallyPathConnectedSpace

/-- The same list of contrast tests works for all lifts giving this low record. -/
theorem physical_bits (r : C.Site) :
    Count.cost C.drawing.A ≤ Fintype.card C.Site - 3 ∧
    ∃ e : Fin (Count.cost C.drawing.A) → Protocol.Edge C.drawing.A r,
      Set.InjOn (Atlas.observe e) (C.answers k r) ∧
      ∀ l : ℕ, Nonempty (↥(C.answers k r) ↪ (Fin l → Count.F)) ↔ Count.cost C.drawing.A ≤ l := by
  obtain ⟨b,e,h⟩ := Atlas.optimal C.drawing r
  have u := h (C.projection.above k)
  rw [KnotRecord.fiber] at u
  rw [C.candidates k r]
  exact ⟨b,e,u⟩
end Knot.Sheets
