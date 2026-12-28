module
public import CrossLaw

@[expose] public section
noncomputable section
open Set Metric Topology Filter unitInterval FundamentalGroup
namespace Knot.Sheets.Lanes
open Knot.Geometry Knot.Winding

variable {C : ClassicalProjection} {k : C.KnotLift}
def Pull (q : Pt) (x : missing C k) : Prop :=
  ∀ r : I, (mix r x.val.1 q,x.val.2) ∈ missing C k

def Within (U : missing C k → Prop) {x y : missing C k} (p : Path x y) :=
  ∀ t, U (p t)

theorem Within.join {U : missing C k → Prop} {x y z : missing C k}
    {p : Path x y} {r : Path y z} (hp : Within U p) (hr : Within U r) :
    Within U (p.trans r) := by
  intro t
  simp only [Path.trans_apply]
  split
  · apply hp
  · apply hr

theorem fixed_mix (r : ℝ) (q : Pt) : mix r q q = q := by
  rw [mix,← add_smul,sub_add_cancel,one_smul]

variable {q : Pt} (cq : Clear C.f q 0 1)
def vtx (k : C.KnotLift) (cq : Clear C.f q 0 1) (h : ℝ) : missing C k := ⟨(q,h),off cq _⟩

theorem retract {s t : ℝ} (p : Path (vtx k cq s) (vtx k cq t)) (hp : Within (Pull q) p) :
    p.Homotopic (show Path (vtx k cq s) (vtx k cq t) from {
      toFun r := vtx k cq ((1-(r:ℝ))*s+r*t)
      continuous_toFun := by unfold vtx; fun_prop
      source' := by simp
      target' := by simp }) := by
  let r : Path (vtx k cq s) (vtx k cq t) := {
    toFun a := vtx k cq (p a).val.2
    continuous_toFun := by unfold vtx; fun_prop
    source' := by rw [p.source]; rfl
    target' := by rw [p.target]; rfl }
  apply Path.Homotopic.trans (p₁:=r)
  · refine ⟨{
      toFun := fun z => ⟨_,hp z.2 z.1⟩
      continuous_toFun := by unfold mix; fun_prop
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro a; apply Subtype.ext; simp [mix]
    · intro a; apply Subtype.ext; simp [mix,r,vtx]
    · intro a b h
      apply Subtype.ext
      rcases h with h|h
      · subst b
        change (mix a (p 0).val.1 q,(p 0).val.2) = (p 0).val
        rw [p.source]; simp [vtx,fixed_mix]
      · rw [mem_singleton_iff] at h; subst b
        change (mix a (p 1).val.1 q,(p 1).val.2) = (p 1).val
        rw [p.target]; simp [vtx,fixed_mix]
  refine ⟨{
    toFun := fun z => vtx k cq ((1-(z.1:ℝ))*(p z.2).val.2 +
      z.1*((1-(z.2:ℝ))*s+z.2*t))
    continuous_toFun := by unfold vtx; fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro a; simp [r]
  · intro a; simp
  · intro a b h
    rcases h with h|h
    · subst b
      change vtx k cq ((1-(a:ℝ))*(p 0).val.2+(a:ℝ)*((1-(↑(0:I):ℝ))*s+(↑(0:I):ℝ)*t)) = vtx k cq (p 0).val.2
      rw [p.source]; congr 1; simp [vtx]; ring
    · rw [mem_singleton_iff] at h; subst b
      change vtx k cq ((1-(a:ℝ))*(p 1).val.2+(a:ℝ)*((1-(↑(1:I):ℝ))*s+(↑(1:I):ℝ)*t)) = vtx k cq (p 1).val.2
      rw [p.target]; congr 1; simp [vtx]; ring

include cq in
theorem pull_unique {x y : missing C k} (p r : Path x y)
    (hp : Within (Pull q) p) (hr : Within (Pull q) r)
    (hx : ∀ u : Pt, (u,x.val.2) ∈ missing C k)
    (hy : ∀ u : Pt, (u,y.val.2) ∈ missing C k) :
    Path.Homotopic.Quotient.mk p = .mk r := by
  let a : Path (vtx k cq x.val.2) x := {
    toFun t := ⟨_,hx (mix t q x.val.1)⟩
    continuous_toFun := by unfold mix; fun_prop
    source' := by apply Subtype.ext; simp [mix,vtx]
    target' := by apply Subtype.ext; simp [mix] }
  let b : Path y (vtx k cq y.val.2) := {
    toFun t := ⟨_,hy (mix t y.val.1 q)⟩
    continuous_toFun := by unfold mix; fun_prop
    source' := by apply Subtype.ext; simp [mix]
    target' := by apply Subtype.ext; simp [mix,vtx] }
  have left : Within (Pull q) a := fun _ _ => hx _
  have right : Within (Pull q) b := fun _ _ => hy _
  have u := retract cq _ (left.join (hp.join right))
  have v := retract cq _ (left.join (hr.join right))
  have e := Path.Homotopic.Quotient.eq.mpr (u.trans v.symm)
  have f := congrArg (fun z => (Path.Homotopic.Quotient.mk a).symm.trans
    (z.trans (Path.Homotopic.Quotient.mk b).symm)) e
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.trans_refl] at f
  rw [← Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.mk a).symm _ (.mk r),Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.refl_trans] at f
  exact f

include cq in
theorem pull_walk {o : Pt} {R : ℝ} {s t : Layer C k o R} (d : Column s t q) :
    Within (Pull q) (walk s t q d) := by
  intro r a
  change (mix a (mix (across r) o q) q,(1-drop r)*s.z+drop r*t.z) ∈ missing C k
  have l := r.property.1
  have u := r.property.2
  have rad : across r ∈ Icc (0:ℝ) 1 := by
    unfold across
    exact ⟨le_min (le_min (by linarith) (by linarith)) zero_le_one,min_le_right _ _⟩
  have hit := inside (inside (mem_ball_self s.pos) d.1 rad) d.1 a.property
  by_cases c : 3*(r:ℝ) ≤ 1
  · have e : drop r = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simpa only [e,sub_zero,one_mul,zero_mul,add_zero] using s.safe _ hit
  by_cases b : 2 ≤ 3*(r:ℝ)
  · have e : drop r = 1 := by
      unfold drop
      rw [min_eq_left (show 1 ≤ 3*(r:ℝ)-1 by linarith),max_eq_right zero_le_one]
    simpa only [e,sub_self,one_mul,zero_mul,zero_add] using t.safe _ hit
  have e : across r = 1 := min_eq_right (le_min (by linarith) (by linarith))
  rw [e,show mix 1 o q = q by simp [mix],fixed_mix]
  exact off cq _

end Knot.Sheets.Lanes
