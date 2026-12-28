module
public import GenLink

@[expose] public section
noncomputable section
namespace Knot.Sheets.Relay
open Set Metric Filter Topology unitInterval Knot.Geometry Knot.Winding Knot.Stem.Trace

variable {C : ClassicalProjection} {k : C.KnotLift} {h : ℝ}
variable (w : High C k h) (H : Subgroup (C.PiOne k (roof w 0)))

theorem by_bottom (bottomTest :
    ∀ (t : ℝ), t ∈ Ioo (0:ℝ) 1 → ∀ (r : ℝ), Safe C t r →
      ∀ z, z < k.height t → ∃ (x y : C.Complement k) (a : Chord C k x y),
        x.val = (C.f t + (-r) • normal C t,z) ∧ y.val = (C.f t + r • normal C t,z) ∧
        clear C k x ∧ clear C k y ∧ closed (stems w) (.mk (chord C k a)) ∈ H) :
    H = ⊤ := by
  apply by_solo w H
  intro t ht solo z ez hz
  obtain ⟨ε,pos,m⟩ := Metric.isOpen_iff.mp (open_missing C k) z.val z.property
  let V := ball z.val ε
  have o : z.val = (C.f t,z.val.2) := Prod.ext ez rfl
  have v : V ∈ 𝓝 (C.f t,z.val.2) := o ▸ (ball_mem_nhds _ pos : V ∈ 𝓝 z.val)
  obtain ⟨S,nh,p⟩ := patch C ht solo z.val.2 v
  let j := fun r : ℝ => ((t,r),z.val.2)
  have a : ∀ᶠ r in 𝓝[>] (0:ℝ), j r ∈ S :=
    ((show Continuous j by unfold j; fun_prop).continuousAt.continuousWithinAt nh)
  have b : ∀ᶠ r in 𝓝[>] (0:ℝ), j (-r) ∈ S := by
    have l : S ∈ 𝓝 (j (-(0:ℝ))) := by rw [neg_zero]; exact nh
    exact (show Continuous (fun r : ℝ => j (-r)) by unfold j; fun_prop).continuousAt.continuousWithinAt l
  obtain ⟨δ,d,u⟩ := near C solo
  obtain ⟨r,⟨hr,hs⟩,hr'⟩ :=
    ((a.and b).and (Ioo_mem_nhdsGT d)).exists
  obtain ⟨x,y,g,ex,ey,gx,gy,wg⟩ := bottomTest t ht r (u.self_of_nhds solo r hr') _ hz
  have ax : param C t (j (-r)) = x.val := ex.symm
  have ay : param C t (j r) = y.val := ey.symm
  have link : Link (stems w) H (slice C k V) x y := by
    refine ⟨_,?_,wg⟩
    change Inside V (Path.segment x.val y.val)
    rw [Inside,← range_subset_iff,Path.range_segment]
    exact (convex_ball _ _).segment_subset (ax ▸ (p.valid _ hs).1) (ay ▸ (p.valid _ hr).1)
  let U := slice C k (param C t '' S)
  have l : U ∈ 𝓝 z := by
    apply continuous_subtype_val.continuousAt.preimage_mem_nhds
    change param C t '' S ∈ 𝓝 z.val
    rw [o,← chart]
    exact image_mem_map nh
  have sub : U ⊆ slice C k V := by
    rintro a' ⟨q,hq,e⟩
    exact (show a'.val ∈ V from e ▸ (p.valid _ hq).1)
  have joined (q : C.Complement k) (hq : q ∈ U) (cq : clear C k q) :
      Link (stems w) H (slice C k V) x q := by
    obtain ⟨i,hi,eq⟩ := hq
    have ne : i.1.2 ≠ 0 := by
      intro e
      have d' : C.f i.1.1 = q.val.1 := by
        have c := congrArg Prod.fst eq
        simpa only [param,e,zero_smul,add_zero] using c
      have d'' := (p.valid _ hi).2.1
      apply cq
      refine ⟨_,⟨(i.1.1 : AddCircle (1:ℝ)),rfl⟩,?_⟩
      rw [C.projection.spaceCurve_apply k (Ioo_subset_Icc_self d'')]
      exact d'
    rcases lt_or_gt_of_ne ne with lo|hi'
    · exact link_side w H p m gx cq hs hi ax eq (Or.inl ⟨neg_lt_zero.mpr hr'.1,lo⟩)
    exact link.trans (link_side w H p m gy cq hr hi ay eq (Or.inr ⟨hr'.1,hi'⟩))
  refine ⟨interior U,isOpen_interior,mem_interior_iff_mem_nhds.mpr l,?_⟩
  intro q s cq cs path hh
  have j' : JoinedIn (interior U) q s := ⟨path,hh⟩
  exact Link.test (joined q (interior_subset j'.source_mem) cq)
    (joined s (interior_subset j'.target_mem) cs) (fun f => sub (interior_subset (hh f)))
    (hom_ball _ _ m)

end Knot.Sheets.Relay
