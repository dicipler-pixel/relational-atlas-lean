module
public import CrossChart

@[expose] public section
noncomputable section
open Set Metric Topology Filter unitInterval
namespace Knot.Sheets.Lanes
open Knot.Geometry Knot.Winding Knot.Geometry.Crossing
variable {C : ClassicalProjection} {k : C.KnotLift} {i : C.Site}
variable {a b : ℝ}

theorem solo_column {o : Pt} {R : ℝ} (s t : Layer C k o R) (u : ℝ)
    (h : Solo C.f u) (x : C.f u ∈ ball o R) (z : k.height u ∉ uIcc s.z t.z) :
    Column s t (C.f u) := by
  refine ⟨x,?_⟩
  rintro y hy ⟨r,e⟩
  obtain ⟨v,hv,rfl⟩ := AddCircle.eq_coe_Ico r
  rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self hv)] at e
  obtain ⟨l,g⟩ := Prod.mk.inj e
  have f := h v (Ico_subset_Icc_self hv) l
  exact z (by rwa [←f,g])

def atStep (a h : ℝ) (u : Bool) := a + dir u * h
def corner (C : ClassicalProjection) (a b h : ℝ) (u v : Bool) :=
  C.f (atStep a h u) + (C.f (atStep b h v) - C.f b)

theorem sectors (p : Placed C k i a b) (S : Levels C k a b) (u v : Bool) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), corner C a b h u v ∈ ball (C.f a) S.radius ∧
      corner C a b h u v ∈ slice C.f (deriv C.f)
        (if v then orient C a b else !(orient C a b)) (atStep a h u) ∧
      corner C a b h u v ∈ slice C.f (deriv C.f)
        (if u then !(orient C a b) else orient C a b) (atStep b h v) := by
  have sa := Projection.secant_of_strict (C.smooth.hasStrictDerivAt (x:=a) one_ne_zero)
  have sb := Projection.secant_of_strict (C.smooth.hasStrictDerivAt (x:=b) one_ne_zero)
  have hf := C.smooth.continuous
  have hD := C.smooth.continuous_deriv le_rfl
  have hn : cross (deriv C.f b) (deriv C.f a) ≠ 0 := by rw [anti]; exact neg_ne_zero.mpr p.transv
  have hu : dir u ≠ 0 := by cases u <;> norm_num [dir]
  have hv : dir v ≠ 0 := by cases v <;> norm_num [dir]
  have ss := signs p.transv
  have hi : positive (if v then orient C a b else !(orient C a b))
      (deriv C.f a) (dir v • deriv C.f b) := by cases v; exact ss.2.1; exact ss.1
  have hj : positive (if u then !(orient C a b) else orient C a b)
      (deriv C.f b) (dir u • deriv C.f a) := by cases u; exact ss.2.2.1; exact ss.2.2.2
  have lim : Tendsto (fun h => corner C a b h u v) (𝓝[>] (0:ℝ)) (𝓝 (C.f a)) := by
    have h : Continuous (fun h => corner C a b h u v) := by unfold corner atStep; fun_prop
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [corner,atStep] using h.tendsto 0
  filter_upwards [lim.eventually (ball_mem_nhds _ S.hi.pos),
    rays hf p.equal p.only sa sb p.transv hu hv,
    rays hf p.equal.symm (fun t ht e => (p.only t ht (e.trans p.equal.symm)).symm) sb sa hn hv hu,
    side_limit hD sb (dir u) (dir v) _ hi,side_limit hD sa (dir v) (dir u) _ hj]
    with h small e w left right
  refine ⟨small,⟨?_,e⟩,?_⟩
  · rw [corner,add_sub_cancel_left]; exact left
  · rw [show corner C a b h u v = C.f (atStep b h v) + (C.f (atStep a h u) - C.f a) by
      unfold corner; rw [p.equal]; abel]
    exact ⟨by rw [add_sub_cancel_left]; exact right,w⟩

structure Square (S : Levels C k a b) (h : ℝ) : Prop where
  pos : 0 < h
  oa : ∀ u, Column S.mid S.lo (C.f (atStep a h u))
  ub : ∀ v, Column S.hi S.mid (C.f (atStep b h v))
  small : ∀ u v, corner C a b h u v ∈ ball (C.f a) S.radius
  sideA : ∀ u v, corner C a b h u v ∈ slice C.f (deriv C.f)
        (if v then orient C a b else !(orient C a b)) (atStep a h u)
  sideB : ∀ u v, corner C a b h u v ∈ slice C.f (deriv C.f)
        (if u then !(orient C a b) else orient C a b) (atStep b h v)

theorem limit_step (a : ℝ) (u : Bool) :
    Tendsto (fun h => atStep a h u) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have h : Continuous (fun h => atStep a h u) := by unfold atStep; fun_prop
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa [atStep] using h.tendsto 0

theorem square (S : Levels C k (over C k i) (under C k i)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Square S h := by
  let a := over C k i
  let b := under C k i
  have p := placed C k i
  have oa : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, Column S.mid S.lo (C.f (atStep a h u)) := by
    refine eventually_all.mpr fun u => ?_
    filter_upwards [solo_shift C i (!(C.projection.above k i)) u,
      ((C.smooth.continuous.tendsto _).comp (limit_step a u)).eventually
        (ball_mem_nhds _ S.hi.pos),
      ((k.continuous.tendsto _).comp (limit_step a u)).eventually
        (Ioi_mem_nhds S.below)] with h so small high
    apply solo_column _ _ _ so small
    rw [uIcc_of_ge (S.low.le.trans S.above.le)]
    exact fun hx => (not_le.mpr high) hx.2
  have ub : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v, Column S.hi S.mid (C.f (atStep b h v)) := by
    refine eventually_all.mpr fun v => ?_
    have lim : Tendsto (fun h => C.f (atStep b h v)) (𝓝[>] (0:ℝ)) (𝓝 (C.f a)) := by
      rw [show C.f a = C.f b from p.equal]
      exact (C.smooth.continuous.tendsto _).comp (limit_step b v)
    filter_upwards [solo_shift C i (C.projection.above k i) v,
      lim.eventually (ball_mem_nhds _ S.hi.pos),
      ((k.continuous.tendsto _).comp (limit_step b v)).eventually
        (Iio_mem_nhds S.above)] with h so small low
    apply solo_column _ _ _ so small
    rw [uIcc_of_ge (S.below.le.trans S.high.le)]
    exact fun hx => (not_le.mpr low) hx.1
  filter_upwards [self_mem_nhdsWithin,oa,ub,
    eventually_all.mpr (fun u => eventually_all.mpr (sectors p S u))] with h pos e f g
  exact ⟨pos,e,f,fun u v => (g u v).1,fun u v => (g u v).2.1,fun u v => (g u v).2.2⟩

end Knot.Sheets.Lanes
