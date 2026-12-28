module
public import WZero

@[expose] public section
noncomputable section
namespace Knot.Sheets.Lanes.Rails
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Lanes Knot.Sheets.Relay Knot.Stem.Trace Set Filter Topology Knot.Wall
variable {C : ClassicalProjection} {k : C.KnotLift}

theorem single_read (T : Rails C k) (empty : IsEmpty C.Site) :
    ∃ f : FundamentalGroup (missing C k) T.start →* Multiplicative ℤ,
      f (T.loop 0) = Multiplicative.ofAdd (1:ℤ) := by
  obtain ⟨S⟩ := sides C k
  let V := vertical C k
  let f : FundamentalGroup (missing C k) T.start →* Multiplicative ℤ :=
    (S.sky V empty).atlas.read (roof T.above_all 0)
  refine ⟨f,?_⟩
  let j : ℕ := 0
  have hj : j ≤ Fintype.card C.Site * 2 := Nat.zero_le _
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (C.projection.slot_nonempty j hj)
  have s := C.projection.slot_solo j hj ht
  have l := (T.height t (Rails.slot_time hj ht)).1
  obtain ⟨x,e,u⟩ := slot_single C k (slot_inside C hj ht) s _ l
  have m : S.hood x ∈ 𝓝 x := isOpen_interior.mem_nhds (S.own V empty x)
  obtain ⟨δ,hδ,sa⟩ := Knot.Stem.Trace.near C s
  have q : ∀ᶠ d in 𝓝[>] (0:ℝ), Safe C t d := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with d hd
    exact sa.self_of_nhds s d hd
  obtain ⟨d,⟨ad,⟨sd,fd⟩,μ⟩⟩ := (q.and ((Names.two_sides S t).and (Names.tiny e m))).exists
  let p : Domain C := ⟨(t,d),ad⟩
  obtain ⟨a,b,ab,ea,eb,ca,cb,h⟩ := bottom T.above_all p T.low l
  have read := (S.sky V empty).local_read T.above_all ca cb x _ (μ a b ab ea eb)
  rw [← h,T.element_loop T.above_all j hj p ht] at read
  change f (T.loop j)⁻¹ = S.field x b * (S.field x a)⁻¹ at read
  rw [map_inv,S.at_solo u,S.at_solo u,Side.single,Side.single,ea,eb] at read
  change (f (T.loop j))⁻¹ = hit Side.oneTurn (S.sign (t : Clock)
      (C.f t + d • normal C t)) *
      (hit Side.oneTurn (S.sign (t : Clock) (C.f t + (-d) • normal C t)))⁻¹ at read
  rw [sd,fd] at read
  simpa [hit,Side.oneTurn,j] using read
end Knot.Sheets.Lanes.Rails
