module
public import AttackSlot

@[expose] public section
noncomputable section
namespace Knot.Stem.Trace
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Relay Set unitInterval Real
variable {C : ClassicalProjection} {k : C.KnotLift} {h : ℝ} (w : High C k h)
variable {a b x y : C.Complement k}
def straight : Path (0:I) 1 where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

theorem move_sky (p : Path a b) (q : Path x y)
    (F : p.toContinuousMap.Homotopy q.toContinuousMap)
    (ha : clear C k a) (hb : clear C k b) (hx : clear C k x) (hy : clear C k y)
    (s : ∀ i, OpenSky (F (i,0))) (t : ∀ i, OpenSky (F (i,1))) :
    closed (stems w) (.mk p) = closed (stems w) (.mk q) := by
  have e := congrArg (closed (stems w))
    (Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt F straight))
  have a0 : clear C k (p 0) := by rwa [p.source]
  have a1 : clear C k (p 1) := by rwa [p.target]
  have b0 : clear C k (q 0) := by rwa [q.source]
  have b1 : clear C k (q 1) := by rwa [q.target]
  have l := clear_wall w a0 b0 (F.evalAt 0) s
  have r := clear_wall w a1 b1 (F.evalAt 1) t
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    compose,compose,l,r,one_mul,mul_one] at e
  have cast {c d i j : C.Complement k} (v : Path c d) (g : i = c) (f : j = d) :
      closed (stems w) (.mk (v.cast g f)) = closed (stems w) (.mk v) := by
    subst i j
    rfl
  exact (cast p p.source p.target).symm.trans (e.trans (cast q q.source q.target))

def halfTime : I := ⟨1/2,by constructor <;> norm_num⟩
variable (p : Domain C)
theorem off_normal {x : C.Complement k} {d : ℝ}
    (a : x.val.1 = C.f p.val.1 + d • normal C p.val.1) (b : |d| ≤ p.val.2) (n : d ≠ 0) :
    clear C k x := by
  rintro ⟨_,⟨v,rfl⟩,e⟩
  obtain ⟨u,hu,rfl⟩ := AddCircle.eq_coe_Ico v
  rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self hu)] at e
  exact p.property.2.2 _ b n u (Ico_subset_Icc_self hu) (e.trans a)

theorem split_circle :
    element w p = closed (stems w) (.mk ((loop C k p).subpath halfTime 1)) := by
  let l := loop C k p
  have e : clear C k (l 0) := by rw [l.source]; exact free_start C k p
  have f : clear C k (l halfTime) := by
    apply off_normal p (d:=-p.val.2)
    · simp [l,loop_val,plane,circlePoint,halfTime,show 2*π*2⁻¹ = π by ring]
    · rw [abs_neg,abs_of_pos p.property.2.1]
    · exact neg_ne_zero.mpr p.property.2.1.ne'
  have sky : ∀ i, OpenSky (l.subpath 0 halfTime i) := by
    intro i
    have hi : l.subpath 0 halfTime i ∈ range (l.subpath 0 halfTime) := ⟨_,rfl⟩
    rw [Path.range_subpath_of_le _ _ _ zero_le] at hi
    obtain ⟨u,hu,eq⟩ := hi
    rw [←eq]
    let d := (circlePoint p.val.2 u).1
    by_cases b : d = 0
    · rintro _ ⟨v,rfl⟩ ev
      obtain ⟨s,hs,rfl⟩ := AddCircle.eq_coe_Ico v
      rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self hs)] at ev ⊢
      change C.f s = C.f p.val.1 + d • normal C p.val.1 at ev
      rw [b,zero_smul,add_zero] at ev
      have v := p.property.1 s (Ico_subset_Icc_self hs) ev
      subst s
      change k.height _ < k.height _ + (circlePoint p.val.2 u).2
      have hn : 0 ≤ (circlePoint p.val.2 u).2 := by
        have h' : (u:ℝ) ≤ 1/2 := hu.2
        apply mul_nonneg p.property.2.1.le
        apply sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) u.property.1)
        nlinarith [pi_pos]
      exact lt_add_of_pos_right _ (hn.lt_of_ne fun q =>
        (circle_small (ε:=p.val.2+1) ⟨p.property.2.1,lt_add_one _⟩ u).2 (Prod.ext b q.symm))
    · have a : |d| ≤ p.val.2 := by
        simp only [d,circlePoint,abs_mul,abs_of_pos p.property.2.1]
        exact mul_le_of_le_one_right p.property.2.1.le (abs_cos_le_one _)
      exact fun z hz g => (off_normal (x:=l u) p rfl a b ⟨z,hz,g⟩).elim
  have t := clear_wall w e f _ sky
  have j := compose (stems w) (.mk (l.subpath 0 halfTime)) (.mk (l.subpath halfTime 1))
  rw [Path.Homotopic.mk_subpath_trans_mk_subpath,t,mul_one,Path.subpath_zero_one] at j
  have cast {c d i j : C.Complement k} (v : Path c d) (g : i = c) (f : j = d) :
      closed (stems w) (.mk (v.cast g f)) = closed (stems w) (.mk v) := by
    subst i j
    rfl
  rw [cast] at j
  exact j
end Knot.Stem.Trace
