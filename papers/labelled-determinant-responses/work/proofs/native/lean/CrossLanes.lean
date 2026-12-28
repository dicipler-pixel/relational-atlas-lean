module
public import Meridian
public import Travel

@[expose] public section
noncomputable section
open Set Metric Topology Filter unitInterval
namespace Knot.Sheets.Lanes
open Knot.Geometry Knot.Winding
variable (C : ClassicalProjection) (k : C.KnotLift) (o : Pt) (R : ℝ)

structure Layer where
  z : ℝ
  pos : 0 < R
  safe : ∀ x ∈ ball o R, (x,z) ∈ missing C k

variable {C k o R}
def Layer.center (s : Layer C k o R) : missing C k :=
  ⟨(o,s.z),s.safe _ (mem_ball_self s.pos)⟩

variable (s t : Layer C k o R)
def mix (r : ℝ) (x y : Pt) := (1-r) • x + r • y

theorem inside {x y : Pt} (hx : x ∈ ball o R) (hy : y ∈ ball o R)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : mix r x y ∈ ball o R :=
  convex_ball _ _ hx hy (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)

def Column (x : Pt) : Prop :=
  x ∈ ball o R ∧ ∀ z ∈ uIcc s.z t.z, (x,z) ∈ missing C k

def across (r : I) := min (min (3*(r:ℝ)) (3-3*r)) 1
def drop (r : I) := max 0 (min 1 (3*(r:ℝ)-1))
def route (x : Pt) (r : I) : Pt × ℝ :=
  (mix (across r) o x,(1-drop r)*s.z+drop r*t.z)

theorem route_safe (x : Pt) (hx : Column s t x) (r : I) :
    route s t x r ∈ missing C k := by
  have l := r.property.1
  have u := r.property.2
  have rad : across r ∈ Icc (0:ℝ) 1 := by
    unfold across
    exact ⟨le_min (le_min (by linarith) (by linarith)) zero_le_one,min_le_right _ _⟩
  have hit := inside (mem_ball_self s.pos) hx.1 rad
  unfold route
  by_cases a : 3*(r:ℝ) ≤ 1
  · have e : drop r = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simpa only [e,sub_zero,one_mul,zero_mul,add_zero] using s.safe _ hit
  by_cases b : 2 ≤ 3*(r:ℝ)
  · have e : drop r = 1 := by
      unfold drop
      rw [min_eq_left (show 1 ≤ 3*(r:ℝ)-1 by linarith),max_eq_right zero_le_one]
    simpa only [e,sub_self,one_mul,zero_mul,zero_add] using t.safe _ hit
  have e : across r = 1 := min_eq_right (le_min (by linarith) (by linarith))
  rw [e,mix,sub_self,zero_smul,one_smul,zero_add]
  have lo : 0 ≤ drop r := le_max_left _ _
  have hi : drop r ≤ 1 := max_le zero_le_one (min_le_left _ _)
  exact hx.2 _ (convex_uIcc s.z t.z left_mem_uIcc right_mem_uIcc
      (sub_nonneg.mpr hi) lo (sub_add_cancel _ _))

def walk (x : Pt) (hx : Column s t x) : Path s.center t.center where
  toFun r := ⟨route s t x r,route_safe s t x hx r⟩
  continuous_toFun := by unfold route mix across drop; fun_prop
  source' := by apply Subtype.ext; norm_num [route,mix,across,drop,Layer.center]
  target' := by apply Subtype.ext; norm_num [route,mix,across,drop,Layer.center]

theorem slide {x y : Pt} (hx : Column s t x) (hy : Column s t y)
    (clear : ∀ r : I, Column s t (mix r x y)) :
    Path.Homotopic.Quotient.mk (walk s t x hx) = .mk (walk s t y hy) := by
  apply Path.Homotopic.Quotient.eq.mpr
  refine ⟨{
    toFun := fun z => ⟨route s t (mix z.1 x y) z.2,route_safe _ _ _ (clear z.1) _⟩
    continuous_toFun := by unfold route mix across drop; fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro r
    apply Subtype.ext
    change route s t _ _ = route s t _ _
    simp [mix]
  · intro r
    apply Subtype.ext
    change route s t _ _ = route s t _ _
    simp [mix]
  · intro a r h
    apply Subtype.ext
    change route s t _ _ = route s t _ _
    rcases h with h|h
    · subst r
      norm_num [route,across,mix]
    · rw [mem_singleton_iff] at h
      subst r
      norm_num [route,across,mix]

theorem off {x : Pt} (hx : Clear C.f x 0 1) (z : ℝ) : (x,z) ∈ missing C k := by
  rintro ⟨a,ha⟩
  obtain ⟨u,hu,rfl⟩ := AddCircle.eq_coe_Ico a
  rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self hu)] at ha
  exact hx u (Ico_subset_Icc_self hu) (congrArg Prod.fst ha)

theorem ray_move {x y : Pt} (hx : Column s t x) (hy : y ∈ ball o R)
    (ray : Ray C.f x y) :
    Path.Homotopic.Quotient.mk (walk s t x hx) =
    .mk (walk s t y ⟨hy,fun z _ => off (by simpa using ray 1 ⟨zero_lt_one,le_rfl⟩) z⟩) := by
  apply slide
  intro r
  rcases r.property.1.eq_or_lt with e|e
  · simpa [mix,← e] using hx
  refine ⟨inside hx.1 hy r.property,fun z _ => off ?_ z⟩
  have h := ray r ⟨e,r.property.2⟩
  rwa [mix,sub_smul,one_smul,sub_add_eq_add_sub,add_sub_assoc,← smul_sub] 

end Knot.Sheets.Lanes
