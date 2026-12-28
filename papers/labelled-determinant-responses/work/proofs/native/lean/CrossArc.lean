module
public import CrossRails

@[expose] public section
noncomputable section
open Set Metric Topology Filter FundamentalGroup
namespace Knot.Sheets.Lanes
open Knot.Geometry Knot.Winding
variable {C : ClassicalProjection} {k : C.KnotLift}

theorem slice_clear {q : Pt} {t : ℝ} {b : Bool} (h : q ∈ slice C.f (deriv C.f) b t) :
    Clear C.f q 0 1 := by simpa using h.2 1 ⟨zero_lt_one,le_rfl⟩

namespace Rails
variable (T : Rails C k)
theorem single (j : ℕ) (hj : j ≤ Fintype.card C.Site * 2) (b : Bool) :
    ∃ a : Q T.start T.finish, ∀ t ∈ C.projection.slot j, ∀ q : Pt,
      ∀ e : q ∈ slice C.f (deriv C.f) b t, a = .mk (T.pass (slice_clear e)) := by
  let s := Corridor.regular (I:=C.projection.slot j) C.smooth.continuous
    (C.smooth.continuous_deriv le_rfl) (fun _ h => C.projection.slot_solo j hj h)
    (fun t _ => C.regular t) (fun t _ => Projection.secant_of_strict
      (C.smooth.hasStrictDerivAt (x:=t) one_ne_zero)) b
  obtain ⟨u,hu⟩ := nonempty_Ioo.mpr (C.projection.slot_nonempty j hj)
  obtain ⟨r,hr⟩ := s.nonempty u hu
  exact ⟨.mk (T.pass (slice_clear (C:=C) (b:=b) (t:=u) hr)),fun _ ht _ e =>
    T.move _ _ (s.join isPreconnected_Ioo hu ht hr e)⟩

/-- A single vertical passage per side per slot. The final slot is used
for out-of-range indices, which never occur in the presentation. -/
def side (j : ℕ) (b : Bool) : Q T.start T.finish :=
  (T.single _ (min_le_right j _) b).choose

theorem side_eq {j : ℕ} (hj : j ≤ Fintype.card C.Site * 2) {b : Bool}
    {t : ℝ} (ht : t ∈ C.projection.slot j) {q : Pt}
    (e : q ∈ slice C.f (deriv C.f) b t) :
    T.side j b = .mk (T.pass (slice_clear e)) := by
  unfold side
  exact (T.single _ (min_le_right j _) b).choose_spec _ (by rwa [min_eq_left hj]) q e

theorem side_seam (b : Bool) :
    T.side (Fintype.card C.Site * 2) b = T.side 0 b := by
  let p := C.projection
  let n := Fintype.card C.Site * 2
  have ha : 0 < p.upper 0 := by simpa [Projection.lower] using p.slot_nonempty 0 (Nat.zero_le _)
  have hb : p.lower n < 1 := by
    simpa [Projection.upper,n,p] using p.slot_nonempty n le_rfl
  have e := seam_contact C.smooth.continuous (C.smooth.continuous_deriv le_rfl)
    C.period C.derivative_periodic C.seam (C.regular 0)
    (Projection.secant_of_strict (C.smooth.hasStrictDerivAt (x:=0) one_ne_zero)) b
  obtain ⟨t,ht,h⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ha)).and e).exists
  obtain ⟨u,hu,q,hq,kq⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hb)).and h).exists
  have hut : u ∈ p.slot n := by simpa [Projection.slot,Projection.upper,n,p] using hu
  have htt : t ∈ p.slot 0 := by simpa [Projection.slot,Projection.lower] using ht
  exact (T.side_eq le_rfl hut kq).trans (T.side_eq (Nat.zero_le _) htt hq).symm

def loop (j : ℕ) : FundamentalGroup (missing C k) T.start :=
  circuit (.refl T.start) (T.side j true) (T.side j false)

theorem loop_seam : T.loop (Fintype.card C.Site * 2) = T.loop 0 := by
  unfold loop; rw [side_seam,side_seam]

end Rails
end Knot.Sheets.Lanes
