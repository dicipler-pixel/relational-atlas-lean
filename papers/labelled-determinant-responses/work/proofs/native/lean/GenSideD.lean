module
public import GenSideC

@[expose] public section
noncomputable section
namespace Knot.Wall.Germ
open Knot.Geometry Knot.Winding Knot.Stem.Trace Knot.Sheets.Relay Set Filter Topology

variable (C : ClassicalProjection) (k : C.KnotLift)

theorem cone (a : Clock) (v : Pt) (p : 0 < cross (vel C a) v) :
    ∃ U ∈ 𝓝 v, ∀ᶠ y in 𝓝 (foot C k a), ∀ w ∈ U, ∀ d : ℝ,
      offset C k w a d = y → side C k a y = decide (0 < d) := by
  obtain ⟨S,hs,U,hu,eq⟩ := compare C k a v p
  refine ⟨_,hu,?_⟩
  filter_upwards [covers C k _ _ (pos C a) _ (inter_mem hs (zone_nh C k a))] with y hy
  obtain ⟨b,⟨hb,hi⟩,r,rfl⟩ := hy
  intro w hw d e
  rw [read C k a b hi]
  exact decide_eq_decide.mpr (eq w hw b hb a (mem_of_mem_nhds hs) _ _ e.symm)

theorem sector (a : Clock) (v : Pt) (p : cross (vel C a) v ≠ 0) :
    ∃ U ∈ 𝓝 v, ∀ᶠ y in 𝓝 (foot C k a), ∀ w ∈ U, ∀ d : ℝ,
      offset C k w a d = y → side C k a y = decide (0 < d * cross (vel C a) v) := by
  rcases lt_or_gt_of_ne p with neg|pos'
  · have q : 0 < cross (vel C a) (-v) := by simpa [cross] using neg
    obtain ⟨U,hu,g⟩ := cone C k a _ q
    refine ⟨_,continuous_neg.continuousAt.preimage_mem_nhds hu,?_⟩
    filter_upwards [g] with y hy
    intro w hw d e
    have m : offset C k (-w) a (-d) = y := by simpa [offset] using e
    rw [hy _ hw _ m]
    apply decide_eq_decide.mpr
    rw [← mul_pos_iff_of_pos_right (neg_pos.mpr neg),neg_mul_neg]
  obtain ⟨U,hu,g⟩ := cone C k a v pos'
  refine ⟨_,hu,?_⟩
  filter_upwards [g] with y hy
  intro w hw d e
  rw [hy _ hw _ e]
  exact decide_eq_decide.mpr (mul_pos_iff_of_pos_right pos').symm

theorem ray (a : ℝ) (v : Pt) (p : cross (deriv C.f a) v ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), side C k (a : Clock) (C.f a + t • v) =
      decide (0 < cross (deriv C.f a) v) := by
  obtain ⟨U,hu,g⟩ := sector C k (a : Clock) v p
  have l : Tendsto (fun t : ℝ => C.f a + t • v) (𝓝[>] (0:ℝ)) (𝓝 (foot C k (a : Clock))) := by
    have f : Continuous (fun t : ℝ => C.f a + t • v) := by fun_prop
    simpa only [ContinuousWithinAt,zero_smul,add_zero,foot_coe] using f.continuousAt.continuousWithinAt
      (s:=Ioi (0:ℝ)) (x:=0)
  filter_upwards [l.eventually g,self_mem_nhdsWithin] with t ht m
  rw [ht v (mem_of_mem_nhds hu) t (by rw [offset,foot_coe])]
  exact decide_eq_decide.mpr (mul_pos_iff_of_pos_left m)

theorem transverse (a b : ℝ) (eq : C.f a = C.f b)
    (p : cross (deriv C.f a) (deriv C.f b) ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      side C k (a : Clock) (C.f (b+t)) = Knot.Sheets.Lanes.orient C a b ∧
      side C k (a : Clock) (C.f (b-t)) = !(Knot.Sheets.Lanes.orient C a b) := by
  obtain ⟨U,hu,g⟩ := sector C k (a : Clock) (deriv C.f b) p
  obtain ⟨S,hs,e,f⟩ := Projection.secant_of_strict
    (C.smooth.hasStrictDerivAt (x:=b) one_ne_zero)
  have u : U ∈ 𝓝 (S (b,b)) := by rw [e]; exact hu
  have l : ∀ᶠ s in 𝓝 b, S (b,s) ∈ U :=
    (hs.comp (show ContinuousAt (fun s : ℝ => (b,s)) b from
      (continuous_const.prodMk continuous_id).continuousAt)).preimage_mem_nhds u
  have j : Tendsto C.f (𝓝 b) (𝓝 (foot C k (a : Clock))) := by
    rw [foot_coe,eq]
    exact C.smooth.continuous.continuousAt
  have d : Tendsto (fun t => b+t) (𝓝[>] (0:ℝ)) (𝓝 b) := by
    simpa using tendsto_const_nhds (x:=b) |>.add
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  have h : Tendsto (fun t => b-t) (𝓝[>] (0:ℝ)) (𝓝 b) := by
    simpa using tendsto_const_nhds (x:=b) |>.sub
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  filter_upwards [d.eventually (l.and (j.eventually g)),h.eventually (l.and (j.eventually g)),
    self_mem_nhdsWithin] with t a' b' tp
  have et (s : ℝ) : offset C k (S (b,s)) (a : Clock) (s-b) = C.f s := by
    rw [offset,foot_coe,eq,← f b s,add_sub_cancel]
  rw [a'.2 _ a'.1 _ (et _),b'.2 _ b'.1 _ (et _)]
  rw [add_sub_cancel_left,sub_right_comm,sub_self,zero_sub,neg_mul,vel_coe]
  have pt : 0 < t := tp
  unfold Knot.Sheets.Lanes.orient Knot.Geometry.Crossing.turn
  rcases lt_or_gt_of_ne p with q|q
  · simp [q.not_gt,(mul_neg_of_pos_of_neg pt q).not_gt,mul_neg_of_pos_of_neg pt q]
  · simp [q,mul_pos pt q,(mul_pos pt q).not_gt]

end Knot.Wall.Germ
