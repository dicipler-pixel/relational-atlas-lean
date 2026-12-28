module
public import WPair
public import GenSurjective
public import CrossSolo
public import AttackTiny

@[expose] public section
noncomputable section
namespace Knot.Wall.Names
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Lanes Knot.Sheets.Relay Knot.Stem.Trace Set Filter Topology
variable {C : ClassicalProjection} {k : C.KnotLift} {S : Side C k} {r : C.Site}
variable (N : Names C k S r) (V : Vertical C k)

theorem two_sides (S : Side C k) (t : ℝ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),
      S.sign (t : Clock) (C.f t + (-d) • normal C t) = false ∧
      S.sign (t : Clock) (C.f t + d • normal C t) = true := by
  have e := oriented C t
  have f : cross (deriv C.f t) (-normal C t) < 0 := by simpa [cross] using e
  filter_upwards [S.ray t _ f.ne,S.ray t _ e.ne'] with d a b
  rw [neg_smul,← smul_neg,a,b,decide_eq_true e,decide_eq_false (not_lt.mpr f.le)]
  exact ⟨rfl,rfl⟩

variable (T : Rails C k)
def decode (V : Vertical C k) (T : Rails C k) : FundamentalGroup (missing C k) T.start →* GroupOf C k r :=
  (N.sky V).atlas.read (roof T.above_all 0)

theorem read_loop (j : ℕ) (hj : j ≤ Fintype.card C.Site * 2) :
    N.decode V T (T.loop j) =
      symbol C k r (Wir.arc C.drawing.visits (C.projection.above k) r j) := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (C.projection.slot_nonempty j hj)
  have s := C.projection.slot_solo j hj ht
  have l := (T.height t (Rails.slot_time hj ht)).1
  obtain ⟨x,e,u⟩ := slot_single C k (slot_inside C hj ht) s _ l
  have m : N.hood x ∈ 𝓝 x := isOpen_interior.mem_nhds (N.own V x)
  obtain ⟨δ,hδ,sa⟩ := Knot.Stem.Trace.near C s
  have q : ∀ᶠ d in 𝓝[>] (0:ℝ), Safe C t d := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with d hd
    exact sa.self_of_nhds s d hd
  obtain ⟨d,⟨ad,⟨sd,fd⟩,μ⟩⟩ := (q.and ((two_sides S t).and (tiny e m))).exists
  let p : Domain C := ⟨(t,d),ad⟩
  obtain ⟨a,b,ab,ea,eb,ca,cb,h⟩ := bottom T.above_all p T.low l
  have read := (N.sky V).local_read T.above_all ca cb x _ (μ a b ab ea eb)
  rw [← h,T.element_loop T.above_all j hj p ht] at read
  change N.decode V T (T.loop j)⁻¹ = N.field x b * (N.field x a)⁻¹ at read
  rw [map_inv,N.at_solo V u,N.at_solo V u,single,single,ea,eb] at read
  change (N.decode V T (T.loop j))⁻¹ = hit (N.tag (t : Clock)) (S.sign (t : Clock)
      (C.f t + d • normal C t)) *
      (hit (N.tag (t : Clock)) (S.sign (t : Clock) (C.f t + (-d) • normal C t)))⁻¹ at read
  rw [sd,fd,N.slot j hj t ht] at read
  simpa [hit] using read

end Knot.Wall.Names
