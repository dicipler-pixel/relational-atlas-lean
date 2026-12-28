module
public import CrossNamesRank
public import WSpec

@[expose] public section
noncomputable section
open Set Metric Topology Filter
namespace Knot.Wall.Names
open Knot.Geometry Knot.Winding Knot.Sheets.Lanes Knot.Stem.Trace

theorem lift_clock {t : ℝ} {P : Clock → Prop} (h : ∀ᶠ u : ℝ in 𝓝 t, P (u : Clock)) :
    ∀ᶠ b in 𝓝 (t : Clock), P b := by
  have op : IsOpenMap (fun u : ℝ => (u : Clock)) := QuotientAddGroup.isOpenMap_coe
  exact mem_of_superset (op.image_mem_nhds h) (by rintro _ ⟨u,hu,rfl⟩; exact hu)

theorem spread {t : ℝ} {P : Clock → Prop} (z : P (t : Clock))
    (pos : ∀ᶠ h in 𝓝[>] (0:ℝ), P ((t+h : ℝ) : Clock))
    (neg : ∀ᶠ h in 𝓝[>] (0:ℝ), P ((t-h : ℝ) : Clock)) :
    ∀ᶠ b in 𝓝 (t : Clock), P b := by
  apply lift_clock
  have u : Tendsto (fun x => x-t) (𝓝 t) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℝ => x-t) by fun_prop).tendsto t
  have v : Tendsto (fun x => t-x) (𝓝 t) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℝ => t-x) by fun_prop).tendsto t
  filter_upwards [u.eventually (eventually_nhdsWithin_iff.mp pos),
    v.eventually (eventually_nhdsWithin_iff.mp neg)] with x a b
  rcases lt_trichotomy x t with e|e|e
  · simpa using b (sub_pos.mpr e)
  · exact e.symm ▸ z
  simpa using a (sub_pos.mpr e)

variable (C : ClassicalProjection) (k : C.KnotLift) (r : C.Site)

def atSlot (j : ℕ) : GroupOf C k r :=
  symbol C k r (Wir.arc C.drawing.visits (C.projection.above k) r j)

def token (x : Clock) : GroupOf C k r := atSlot C k r (rank C.projection x)

theorem on_slot {j : ℕ} (hj : j ≤ Fintype.card C.Site * 2)
    {t : ℝ} (h : t ∈ C.projection.slot j) :
    token C k r (t : Clock) = atSlot C k r j := by
  unfold token; rw [rank_slot hj h]

theorem close_slots : atSlot C k r (Fintype.card C.Site * 2) = atSlot C k r 0 := by
  exact congrArg (symbol C k r) (Wir.arc_close C.drawing.visits (C.projection.above k) r _
    C.projection.trace.bounded)

theorem zero_stable :
    ∀ᶠ b in 𝓝 ((0:ℝ) : Clock), token C k r b = token C k r ((0:ℝ) : Clock) := by
  let p := C.projection
  let n := Fintype.card C.Site * 2
  have ha : 0 < p.upper 0 := by simpa [Projection.lower] using p.slot_nonempty 0 (Nat.zero_le _)
  have hb : p.lower n < 1 := by
    simpa [Projection.upper,n,p] using p.slot_nonempty n le_rfl
  have zero : token C k r ((0:ℝ) : Clock) = atSlot C k r 0 := by
    unfold token; rw [rank_zero]
  refine spread ?_ ?_ ?_
  · rfl
  · filter_upwards [Ioo_mem_nhdsGT ha] with h hh
    rw [zero_add,zero]
    exact on_slot _ _ _ (Nat.zero_le _) (by simpa [Projection.slot,Projection.lower] using hh)
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb)] with h hh
  have j : (1-h) ∈ C.projection.slot n := by
    rw [Projection.slot,Projection.upper,ite_eq_right (lt_irrefl _)]
    exact ⟨by linarith [hh.2],by linarith [hh.1]⟩
  have eq : ((0-h : ℝ) : Clock) = ((1-h : ℝ) : Clock) := by
    rw [AddCircle.coe_sub,AddCircle.coe_sub,AddCircle.coe_zero,AddCircle.coe_period]
  rw [eq,zero,← close_slots C k r]
  exact on_slot C k r le_rfl j

variable (i : C.Site)
theorem across : atSlot C k r (Wir.over C.drawing.visits (C.projection.above k) i + 1) =
    atSlot C k r (Wir.over C.drawing.visits (C.projection.above k) i) :=
  congrArg (symbol C k r) (Wir.arc_step C.drawing.visits (C.projection.above k) r _
    (fun j => Wir.apart_over _ _ j i)).symm

theorem on_top : token C k r (U C k i) =
    symbol C k r (Alex.top C.drawing (C.projection.above k) r i) := by
  have pos := over_bound C k i
  have eq : C.projection.time (Wir.over C.drawing.visits (C.projection.above k) i) =
      over C k i := by rw [over_pos]; exact C.projection.lookup _
  unfold token U
  rw [← eq,rank_time pos,across]
  rfl

theorem top_stable : ∀ᶠ b in 𝓝 (U C k i), token C k r b = token C k r (U C k i) := by
  have pos := over_bound C k i
  change ∀ᶠ b in 𝓝 ((over C k i : ℝ) : Clock), token C k r b = token C k r (U C k i)
  rw [on_top]
  apply spread (on_top C k r i)
  · filter_upwards [over_slot C k i true] with h hh
    have e := on_slot C k r pos hh
    rw [across] at e
    simpa [atStep,dir,atSlot,Alex.top,Wir.upper] using e
  filter_upwards [over_slot C k i false] with h hh
  have e := on_slot C k r pos.le hh
  simpa [atStep,dir,sub_eq_add_neg,atSlot,Alex.top,Wir.upper] using e

end Knot.Wall.Names
