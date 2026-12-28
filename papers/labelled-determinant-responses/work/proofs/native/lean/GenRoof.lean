module
public import GenWall

@[expose] public section
noncomputable section
namespace Knot.Sheets.Relay
open Set Metric Filter Topology unitInterval Knot.Geometry Knot.Winding FundamentalGroup
variable (C : ClassicalProjection) (k : C.KnotLift)

def High (h : ℝ) : Prop :=
  ∀ p ∈ Set.range (C.projection.spaceCurve k), p.2 < h

theorem exists_high : ∃ h, High C k h := by
  obtain ⟨h,b⟩ := ((isCompact_range (C.projection.spaceCurve_embedding k).continuous).image
    continuous_snd).bddAbove
  exact ⟨h+1,fun p v => lt_of_le_of_lt (b (mem_image_of_mem _ v)) (lt_add_one _)⟩

variable {C k} {h : ℝ} (w : High C k h)

def roof (w : High C k h) (p : Pt) : C.Complement k :=
  ⟨(p,h),fun e => lt_irrefl h (w _ e)⟩

/-- A shadow-free endpoint has a canonical stem across the roof and down the clear line. -/
def stem {x : C.Complement k} (hx : clear C k x) : Path (roof w 0) x :=
  let a : Path (roof w 0) (roof w x.val.1) := {
    toFun t := roof w (Path.segment 0 x.val.1 t)
    continuous_toFun := by unfold roof; fun_prop
    source' := by simp
    target' := by simp }
  let b : Path (roof w x.val.1) x := {
    toFun t := ⟨(x.val.1,Path.segment h x.val.2 t),fun e => hx ⟨_,e,rfl⟩⟩
    continuous_toFun := by fun_prop
    source' := by apply Subtype.ext; simp [roof]
    target' := by apply Subtype.ext; simp }
  a.trans b

open Classical in
def stems (w : High C k h) (x : C.Complement k) : Q (roof w 0) x :=
  let _ : PathConnectedSpace (C.Complement k) := complement_paths C k
  if hx : clear C k x then .mk (stem w hx)
  else .mk (PathConnectedSpace.somePath _ _)

theorem stems_eq {x : C.Complement k} (hx : clear C k x) :
    stems w x = .mk (stem w hx) := by simp [stems,hx]

def OpenSky (x : C.Complement k) : Prop :=
  ∀ p ∈ Set.range (C.projection.spaceCurve k), p.1 = x.val.1 → p.2 < x.val.2

theorem sky_stem {x : C.Complement k} (hx : clear C k x) :
    Inside {z : C.Complement k | OpenSky z} (stem w hx) := by
  intro t
  simp only [stem,Path.trans_apply]
  split
  · exact fun p hp _ => w p hp
  · exact fun p hp e => (hx ⟨p,hp,e⟩).elim

def raised {x y : C.Complement k} (p : Path x y) :
    Path (roof w x.val.1) (roof w y.val.1) where
  toFun t := roof w (p t).val.1
  continuous_toFun := by unfold roof; fun_prop
  source' := by simp
  target' := by simp

theorem sky_trivial (p : Path (roof w 0) (roof w 0)) (s : ∀ t, OpenSky (p t)) :
    p.Homotopic (Path.refl (roof w 0)) := by
  let q : Path (roof w 0) (roof w 0) := raised w p
  have m (t u : I) :
      ((p u).val.1,(1-(t:ℝ))*(p u).val.2 + (t:ℝ)*h) ∈ missing C k := by
    intro hit
    have a := s u _ hit rfl
    have b := w _ hit
    dsimp only at a b
    rcases le_total (p u).val.2 h with cases|cases
    · linarith [mul_nonneg t.property.1 (sub_nonneg.mpr cases)]
    · linarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr cases)]
  have slide : p.Homotopic q := by
    refine ⟨{
      toFun := fun z => ⟨_,m z.1 z.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro t
      apply Subtype.ext
      simp
    · intro t
      apply Subtype.ext
      simp only [q,raised]
      simp [roof]
    · intro t u hu
      apply Subtype.ext
      rcases hu with e|e
      · subst u
        simp [roof]
        erw [p.source]
        simp [roof]
        ring
      · rw [Set.mem_singleton_iff] at e
        subst u
        simp [roof]
        erw [p.target]
        simp [roof]
        ring
  apply slide.trans
  refine ⟨{
    toFun := fun z => roof w ((1-(z.1:ℝ)) • (p z.2).val.1)
    continuous_toFun := by unfold roof; fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro u
    simp [q,raised]
  · intro u
    simp
  · intro t u hu
    rcases hu with e|e
    · subst u
      simp [q,raised,roof]
      erw [p.source]
      simp [roof]
    · rw [Set.mem_singleton_iff] at e
      subst u
      simp [q,raised,roof]
      erw [p.target]
      simp [roof]

theorem clear_wall {x y : C.Complement k} (hx : clear C k x) (hy : clear C k y)
    (p : Path x y) (s : ∀ t, OpenSky (p t)) :
    closed (stems w) (.mk p) = 1 := by
  have a : Inside {z : C.Complement k | OpenSky z} (stem w hy).symm :=
    fun j => sky_stem w hy (unitInterval.symm j)
  have q := sky_trivial w _ ((sky_stem w hx).trans ((show Inside {z : C.Complement k | OpenSky z} p from s).trans a))
  have e := Path.Homotopic.Quotient.eq.mpr q
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.mk_refl] at e
  unfold closed
  rw [stems_eq w hx,stems_eq w hy,e]
  rfl

/-- No assumption on the number of intersections of a loop with the projected shadow.
Only straight chords whose vertical curtains meet the knot strictly above them remain. -/
theorem by_hit (H : Subgroup (C.PiOne k (roof w 0))) (u :
    ∀ z : C.Complement k, ∃ U ∈ 𝓝 z, ∀ x ∈ U, ∀ y ∈ U, clear C k x → clear C k y →
      ∀ a : Chord C k x y,
      (∃ (t : I) (v : Pt × ℝ), v ∈ Set.range (C.projection.spaceCurve k) ∧
       v.1 = (chord C k a t).val.1 ∧ (chord C k a t).val.2 < v.2) →
        closed (stems w) (.mk (chord C k a)) ∈ H) : H = ⊤ := by
  apply by_chords C k (stems w) H
  intro z
  obtain ⟨U,m,f⟩ := u z
  refine ⟨U,m,?_⟩
  intro x hx y hy gx gy a
  by_cases l : ∀ t, OpenSky (chord C k a t)
  · rw [clear_wall w gx gy _ l]
    exact H.one_mem
  apply f x hx y hy gx gy a
  unfold OpenSky at l
  push Not at l
  obtain ⟨t,v,hv,e,g⟩ := l
  refine ⟨t,v,hv,e,g.lt_of_ne ?_⟩
  intro eq
  exact (chord C k a t).property ((Prod.ext e eq.symm : v = (chord C k a t).val) ▸ hv)
end Knot.Sheets.Relay
