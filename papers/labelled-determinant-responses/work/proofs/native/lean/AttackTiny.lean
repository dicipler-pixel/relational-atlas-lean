module
public import WField
public import WBottom

@[expose] public section
noncomputable section
namespace Knot.Wall.Names
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Relay Knot.Stem.Trace
open Set Filter Topology Metric

variable {C : ClassicalProjection} {k : C.KnotLift}

/-- The entire short chord, including every intermediate point,
eventually fits in any chosen neighborhood in the complement. -/
theorem tiny {t : ℝ} {z : ℝ} {x : C.Complement k} (eq : x.val = (C.f t,z))
    {A : Set (C.Complement k)} (u : A ∈ 𝓝 x) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ (a b : C.Complement k) (e : Chord C k a b),
      a.val = (C.f t + (-d) • normal C t,z) → b.val = (C.f t + d • normal C t,z) →
      Inside A (chord C k e) := by
  have op : IsOpenEmbedding (Subtype.val : C.Complement k → Pt × ℝ) :=
    (open_missing C k).isOpenEmbedding_subtypeVal
  obtain ⟨ε,hε,m⟩ := Metric.mem_nhds_iff.mp (op.isOpenMap.image_mem_nhds u)
  have af : Continuous (fun d : ℝ => (C.f t + (-d) • normal C t,z)) := by fun_prop
  have bf : Continuous (fun d : ℝ => (C.f t + d • normal C t,z)) := by fun_prop
  have left : ∀ᶠ d in 𝓝[>] (0:ℝ), (C.f t + (-d) • normal C t,z) ∈ ball x.val ε :=
    af.continuousWithinAt.preimage_mem_nhdsWithin (by
      simpa only [neg_zero,zero_smul,add_zero,eq] using ball_mem_nhds x.val hε)
  have right : ∀ᶠ d in 𝓝[>] (0:ℝ), (C.f t + d • normal C t,z) ∈ ball x.val ε :=
    bf.continuousWithinAt.preimage_mem_nhdsWithin (by
      simpa only [zero_smul,add_zero,eq] using ball_mem_nhds x.val hε)
  filter_upwards [left,right] with d l r
  intro a b e ha hb s
  have q := (convex_ball x.val ε).segment_subset
    (show a.val ∈ ball x.val ε by rwa [ha]) (show b.val ∈ ball x.val ε by rwa [hb])
  rw [← Path.range_segment] at q
  obtain ⟨y,hy,w⟩ := m (q (mem_range_self s))
  exact (show y = chord C k e s from Subtype.ext w) ▸ hy

end Knot.Wall.Names
