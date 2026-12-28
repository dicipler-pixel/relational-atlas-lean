module
public import AttackGuard

@[expose] public section
noncomputable section
namespace Knot.Stem.Trace
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Relay Set Filter Topology Metric unitInterval Real

variable (C : ClassicalProjection) (k : C.KnotLift)

abbrev Wide := {p : ℝ × ℝ // Guard C k p.1 p.2}

def liftPt (t : ℝ) (z : Pt) : Pt × ℝ :=
  (C.f t + z.1 • normal C t,alt C k t + z.2)

theorem wide_safe (p : Wide C k) (s : I) :
    liftPt C k p.val.1 (circlePoint p.val.2 s) ∈ missing C k := by
  have ne := (circle_small (ε:=p.val.2 + 1) ⟨p.property.1,lt_add_one _⟩ s).2
  let z := circlePoint p.val.2 s
  have a : |z.1| ≤ p.val.2 := by
    simp only [z,circlePoint,abs_mul,abs_of_pos p.property.1]
    exact mul_le_of_le_one_right p.property.1.le (abs_cos_le_one _)
  have b : |z.2| ≤ p.val.2 := by
    simp only [z,circlePoint,abs_mul,abs_of_pos p.property.1]
    exact mul_le_of_le_one_right p.property.1.le (abs_sin_le_one _)
  intro hit
  obtain ⟨x,y⟩ := p.property.2 _ hit z.1 a rfl (by
    change alt C k p.val.1 - p.val.2 ≤ alt C k p.val.1 + z.2
    linarith [(abs_le.mp b).1])
  exact ne (Prod.ext x (add_left_cancel (y.trans (add_zero _).symm)))

def wideTube : C(Wide C k × I, C.Complement k) where
  toFun z := ⟨_,wide_safe C k z.1 z.2⟩
  continuous_toFun := by
    have hf := C.smooth.continuous
    have hn := normal_cont C
    have hk := alt_cont C k
    unfold liftPt circlePoint
    fun_prop

theorem wide_loop (p : Wide C k) : wideTube C k (p,0) = wideTube C k (p,1) := by
  apply Subtype.ext
  simp [wideTube,circlePoint]

theorem wide_sky (p : Wide C k) : OpenSky (start (wideTube C k) p) := by
  intro y hy ey
  change y.1 = C.f p.val.1 + (circlePoint p.val.2 0).1 • normal C p.val.1 at ey
  change y.2 < alt C k p.val.1 + (circlePoint p.val.2 0).2
  simp only [circlePoint,mul_zero,sin_zero,cos_zero,mul_one,add_zero] at ey ⊢
  by_contra! h
  exact p.property.1.ne' (p.property.2 y hy p.val.2 (abs_of_pos p.property.1).le
    ey ((sub_le_self _ p.property.1.le).trans h)).1

structure Match (x t : ℝ) : Prop where
  base : C.f x = C.f t
  norm : normal C x = normal C t
  ht : alt C k x = k.height t

theorem same (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Match C k t t :=
  ⟨rfl,rfl,alt_apply C k ht⟩

theorem shifted (t : ℝ) (ht : t + 1 ∈ Icc (0:ℝ) 1) : Match C k t (t+1) := by
  refine ⟨(C.period t).symm,by unfold normal; rw [C.derivative_periodic t],?_⟩
  rw [← alt_apply C k ht]
  unfold alt
  rw [AddCircle.coe_add_period]

variable {C k} {h : ℝ} (w : High C k h)

def wideLoop (p : Wide C k) := circle (wideTube C k) (wide_loop C k) p

theorem same_loop {x t r : ℝ} (m : Match C k x t)
    (g : Guard C k x r) (a : Safe C t r) (s : I) :
    wideLoop ⟨(x,r),g⟩ s = loop C k ⟨(t,r),a⟩ s := by
  apply Subtype.ext
  change liftPt C k x (circlePoint r s) = plane C k t (normal C t) (circlePoint r s)
  rw [liftPt,plane,m.base,m.norm,m.ht]

theorem closed_eq {X : Type} [TopologicalSpace X] {o x y : X} (P : ∀ z, Q o z)
    {p : Path x x} {q : Path y y} (e : ∀ s, p s = q s) :
    closed P (.mk p) = closed P (.mk q) := by
  have eq : x = y := by simpa using e 0
  subst y
  rw [show p = q from Path.ext (funext e)]

theorem bridge {x y t u r : ℝ} (m : Match C k x t) (n : Match C k y u)
    (a : Safe C t r) (b : Safe C u r)
    (d : ∀ s : I, Guard C k (Path.segment x y s) r) :
    element w ⟨(t,r),a⟩ = element w ⟨(u,r),b⟩ := by
  have gx : Guard C k x r := by simpa using d 0
  have gy : Guard C k y r := by simpa using d 1
  let p : Wide C k := ⟨(x,r),gx⟩
  let q : Wide C k := ⟨(y,r),gy⟩
  let v : Path p q := {
    toFun s := ⟨(Path.segment x y s,r),d s⟩
    continuous_toFun := by fun_prop
    source' := by apply Subtype.ext; simp [p]
    target' := by apply Subtype.ext; simp [q] }
  have e₁ : clear C k (start (wideTube C k) p) := by
    change clear C k (wideLoop p 0)
    rw [same_loop m gx a]
    exact free_start C k _
  have e₂ : clear C k (start (wideTube C k) q) := by
    change clear C k (wideLoop q 0)
    rw [same_loop n gy b]
    exact free_start C k _
  have f : ∀ s, OpenSky (follow (wideTube C k) v s) := fun s => wide_sky C k (v s)
  have clear_path := clear_wall w e₁ e₂ _ f
  have eq : Path.Homotopic.Quotient.mk ((follow (wideTube C k) v).trans (wideLoop q)) =
      .mk ((wideLoop p).trans (follow (wideTube C k) v)) :=
    Path.Homotopic.Quotient.eq.mpr
      (Path.Homotopic.map_trans_evalAt (family (wideTube C k) (wide_loop C k)) v)
  have e := congrArg (closed (stems w)) eq
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    compose,compose,clear_path,mul_one,one_mul,
    closed_eq _ (same_loop m gx a),closed_eq _ (same_loop n gy b)] at e
  exact e.symm

theorem near_bridge {z : ℝ} (v : Visible C k z) :
    ∃ ε > (0:ℝ), ∀ x ∈ ball z ε, ∀ y ∈ ball z ε, ∀ t u, Match C k x t → Match C k y u →
      Solo C.f t → Solo C.f u →
      ∃ r, ∃ (a : Safe C t r) (b : Safe C u r), element w ⟨(t,r),a⟩ = element w ⟨(u,r),b⟩ := by
  obtain ⟨δ,pos,g⟩ := uniform_guard C k v
  obtain ⟨ε,q,e⟩ := Metric.mem_nhds_iff.mp g
  refine ⟨ε,q,?_⟩
  intro x hx y hy t u m n a b
  obtain ⟨d₁,h₁,i⟩ := near C a
  obtain ⟨d₂,h₂,j⟩ := near C b
  obtain ⟨r,hr,w'⟩ := exists_between (lt_min pos (lt_min h₁ h₂))
  obtain ⟨d,l⟩ := lt_min_iff.mp w'
  refine ⟨r,i.self_of_nhds a r ⟨hr,(lt_min_iff.mp l).1⟩,
    j.self_of_nhds b r ⟨hr,(lt_min_iff.mp l).2⟩,bridge w m n _ _ ?_⟩
  intro s
  have hit := (convex_ball z ε).segment_subset hx hy
  rw [← Path.range_segment] at hit
  exact e (hit (mem_range_self s)) r ⟨hr,d⟩

end Knot.Stem.Trace
