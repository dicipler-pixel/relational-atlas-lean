module
public import GenChart

@[expose] public section
noncomputable section
namespace Knot.Sheets.Relay
open Set Metric Filter Topology unitInterval Knot.Geometry Knot.Winding Knot.Stem.Trace

section
variable {X : Type} [TopologicalSpace X] {b : X}
variable (P : ∀ x, Q b x) (H : Subgroup (FundamentalGroup X b))

def Link (V : Set X) (x y : X) : Prop := ∃ q : Path x y, Inside V q ∧ closed P (.mk q) ∈ H

variable {P H} {V : Set X} {x y z : X}
theorem Link.trans (a : Link P H V x y) (b' : Link P H V y z) : Link P H V x z := by
  obtain ⟨p,hp,i⟩ := a
  obtain ⟨q,hq,j⟩ := b'
  refine ⟨_,hp.trans hq,?_⟩
  rw [Path.Homotopic.Quotient.mk_trans,compose]
  exact H.mul_mem j i

theorem Link.test {p : Path y z} (a : Link P H V x y) (d : Link P H V x z)
    (hp : Inside V p) (hom : ∀ q r : Path x z, Inside V q → Inside V r → q.Homotopic r) :
    closed P (.mk p) ∈ H := by
  obtain ⟨q,hq,i⟩ := a
  obtain ⟨r,hr,j⟩ := d
  rw [← Path.Homotopic.Quotient.eq.mpr (hom _ r (hq.trans hp) hr),
    Path.Homotopic.Quotient.mk_trans,compose] at j
  simpa only [mul_inv_cancel_right] using H.mul_mem j (H.inv_mem i)
end

variable {C : ClassicalProjection} {k : C.KnotLift} {h : ℝ}
variable (w : High C k h) (H : Subgroup (C.PiOne k (roof w 0)))

abbrev slice (C : ClassicalProjection) (k : C.KnotLift) (V : Set Space) :=
  (Subtype.val : C.Complement k → Space) ⁻¹' V

theorem hom_ball (o : Space) (ε : ℝ) (m : ball o ε ⊆ missing C k)
    {x y : C.Complement k} (p q : Path x y)
    (hp : Inside (slice C k (ball o ε)) p) (hq : Inside (slice C k (ball o ε)) q) :
    p.Homotopic q := by
  refine ⟨{
    toFun := fun z => ⟨(1-(z.1:ℝ)) • (p z.2).val + (z.1:ℝ) • (q z.2).val,
      m (convex_ball o ε (hp z.2) (hq z.2) (sub_nonneg.mpr z.1.property.2)
        z.1.property.1 (sub_add_cancel _ _))⟩
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    apply Subtype.ext
    simp
  · intro t
    apply Subtype.ext
    simp
  · intro t s h'
    apply Subtype.ext
    rcases h' with h'|h'
    · subst s
      simp [← add_smul]
    · rw [Set.mem_singleton_iff] at h'
      subst s
      simp [← add_smul]

structure Patch (C : ClassicalProjection) (t : ℝ) (V : Set Space) (S : Set Space) : Prop where
  convex : Convex ℝ S
  valid : ∀ p ∈ S, (param C t p ∈ V) ∧ p.1.1 ∈ Ioo (0:ℝ) 1 ∧
    (p.1.2 ≠ 0 → Clear C.f (param C t p).1 0 1)

variable {t : ℝ} {V S : Set Space}

theorem patch (C : ClassicalProjection) (ht : t ∈ Ioo (0:ℝ) 1) (s : Solo C.f t)
    (a : ℝ) (v : V ∈ 𝓝 (C.f t,a)) :
    ∃ S ∈ 𝓝 ((t,0),a), Patch C t V S := by
  have j : param C t ((t,0),a) = (C.f t,a) := by simp only [param,zero_smul,add_zero]
  have h' := (param_cont C t).continuousAt.preimage_mem_nhds (j.symm ▸ v :
    V ∈ 𝓝 (param C t ((t,0),a)))
  obtain ⟨ε,pos,g⟩ := Metric.mem_nhds_iff.mp (inter_mem h' (strip C ht s a))
  exact ⟨_,ball_mem_nhds _ pos,convex_ball _ _,fun _ u => g u⟩

theorem link_side (p : Patch C t V S) (m : V ⊆ missing C k)
    {x y : C.Complement k} (gx : clear C k x) (gy : clear C k y)
    {u v : Space} (hu : u ∈ S) (hv : v ∈ S)
    (ux : param C t u = x.val) (vy : param C t v = y.val)
    (side : (u.1.2 < 0 ∧ v.1.2 < 0) ∨ (0 < u.1.2 ∧ 0 < v.1.2)) :
    Link (stems w) H (slice C k V) x y := by
  let q := Path.segment u v
  have sign (r : I) : (q r).1.2 ≠ 0 := by
    have j : q r ∈ segment ℝ u v := by rw [← Path.range_segment]; exact mem_range_self r
    obtain ⟨a,b,ha,hb,ab,e⟩ := j
    rw [← e]
    change a*u.1.2 + b*v.1.2 ≠ 0
    rcases side with d|d
    · exact (show a*u.1.2+b*v.1.2 < 0 from
        convex_Iio (0:ℝ) d.1 d.2 ha hb ab).ne
    exact (show 0 < a*u.1.2+b*v.1.2 from
      convex_Ioi (0:ℝ) d.1 d.2 ha hb ab).ne'
  have inside : Inside S q := by
    rw [Inside,← range_subset_iff,show q = _ from rfl,Path.range_segment]
    exact p.convex.segment_subset hu hv
  let b : Path x y := {
    toFun r := ⟨_,m (p.valid _ (inside r)).1⟩
    continuous_toFun := (param_cont C t |>.comp q.continuous).subtype_mk _
    source' := by apply Subtype.ext; simpa using ux
    target' := by apply Subtype.ext; simpa using vy }
  refine ⟨b,fun r => (p.valid _ (inside r)).1,?_⟩
  have g : ∀ r, OpenSky (b r) := by
    rintro r _ ⟨l,rfl⟩ e
    obtain ⟨d,hd,rfl⟩ := AddCircle.eq_coe_Ico l
    rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self hd)] at e
    exact ((p.valid _ (inside r)).2.2 (sign r) d (Ico_subset_Icc_self hd) e).elim
  rw [clear_wall w gx gy b g]
  exact H.one_mem

end Knot.Sheets.Relay
