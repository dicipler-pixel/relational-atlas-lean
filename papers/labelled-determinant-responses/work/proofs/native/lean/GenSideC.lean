module
public import GenSideB

@[expose] public section
noncomputable section
namespace Knot.Wall.Germ
open Knot.Geometry Knot.Winding Knot.Stem.Trace Knot.Sheets.Relay Set Filter Topology

variable (C : ClassicalProjection) (k : C.KnotLift)

theorem nearby_normal (a : Clock) :
    ∀ᶠ b in 𝓝 a, 0 < cross (vel C b) (nrm C a) :=
  continuousAt_const.eventually_lt
    (cross_cont.comp ((vel_cont C).prodMk continuous_const)).continuousAt (pos C a)

theorem near (a : Clock) (V : Set Clock) (hv : V ∈ 𝓝 a) :
    ∀ᶠ y in 𝓝 (foot C k a), (∀ᶠ z in 𝓝 y, side C k a z = side C k a y) ∨
      ∃ b ∈ V, foot C k b = y := by
  let U := interior (zone C k a) ∩ V ∩ {b | 0 < cross (vel C b) (nrm C a)}
  have hu : U ∈ 𝓝 a := inter_mem (inter_mem (interior_mem_nhds.mpr (zone_nh C k a)) hv)
    (nearby_normal C a)
  filter_upwards [covers C k _ _ (pos C a) U hu] with y hy
  obtain ⟨b,⟨⟨hz,hb⟩,p⟩,r,rfl⟩ := hy
  by_cases q : r = 0
  · exact Or.inr ⟨b,hb,by simp [q,offset]⟩
  left
  have l : {s : ℝ | decide (0 < s) = decide (0 < r)} ∈ 𝓝 r := by
    rcases lt_or_gt_of_ne q with j|j
    · filter_upwards [eventually_lt_nhds j] with s hs
      simp [hs.not_gt,j.not_gt]
    filter_upwards [eventually_gt_nhds j] with s hs
    simp [hs,j]
  filter_upwards [offset_open C k _ _ p r _ (mem_interior_iff_mem_nhds.mp hz) _ l] with z hz'
  obtain ⟨c,hc,d,hd,rfl⟩ := hz'
  rw [read C k a c hc,read C k a b (interior_subset hz)]
  exact hd

theorem agree (a : Clock) : ∀ᶠ b in 𝓝 a, ∀ᶠ z in 𝓝 (foot C k b),
    side C k a z = side C k b z := by
  obtain ⟨U,hu,V,hv,eq⟩ := compare C k a _ (pos C a)
  filter_upwards [interior_mem_nhds.mpr hu,interior_mem_nhds.mpr (zone_nh C k a),
    (nrm_cont C).continuousAt.preimage_mem_nhds hv,nearby_normal C a] with b hb hB hv' p
  have u := mem_interior_iff_mem_nhds.mp hb
  filter_upwards [covers C k _ _ p _ (inter_mem u (mem_interior_iff_mem_nhds.mp hB)),
     covers C k _ _ (pos C b) _ (inter_mem u (zone_nh C k b))] with z hz hz'
  obtain ⟨d,⟨dd,di⟩,r,rfl⟩ := hz
  obtain ⟨e,⟨ee,ei⟩,s,h⟩ := hz'
  rw [read C k a d di,← h,read C k b e ei]
  exact decide_eq_decide.mpr (eq _ hv' d dd e ee _ _ h.symm)

end Knot.Wall.Germ
