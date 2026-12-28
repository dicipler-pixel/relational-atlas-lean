module
public import AttackSlot

@[expose] public section
noncomputable section
namespace Knot.Stem.Trace
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Relay Set Filter Topology Metric unitInterval

variable (C : ClassicalProjection) (k : C.KnotLift)

abbrev Clock := AddCircle (1:ℝ)
def alt (t : ℝ) := (C.projection.spaceCurve k (t : Clock)).2

theorem alt_cont : Continuous (alt C k) :=
  ((C.projection.spaceCurve_embedding k).continuous.comp (AddCircle.continuous_mk' _)).snd

theorem alt_apply {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : alt C k t = k.height t := by
  unfold alt
  rw [C.projection.spaceCurve_apply k ht]

theorem pt (t : ℝ) : C.projection.spaceCurve k (t : Clock) = (C.f t,alt C k t) := by
  have f (x : Clock) : (C.projection.spaceCurve k x).1 = C.period.lift x := by
    obtain ⟨a,h,rfl⟩ := AddCircle.eq_coe_Ico x
    rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self h)]
    rfl
  exact Prod.ext (f _) rfl

def Visible (t : ℝ) := ∀ y ∈ Set.range (C.projection.spaceCurve k),
  y.1 = C.f t → y.2 ≤ alt C k t

def Guard (t r : ℝ) : Prop := 0 < r ∧ ∀ y ∈ Set.range (C.projection.spaceCurve k),
  ∀ u : ℝ, |u| ≤ r → y.1 = C.f t + u • normal C t → alt C k t - r ≤ y.2 →
    u = 0 ∧ y.2 = alt C k t

theorem local_sec (t : ℝ) :
    ∃ V : Set Clock, IsOpen V ∧ (t : Clock) ∈ V ∧
      ∀ᶠ x in 𝓝 t, ∀ a ∈ V, ∀ u : ℝ,
        (C.projection.spaceCurve k a).1 = C.f x + u • normal C x →
          u = 0 ∧ (C.projection.spaceCurve k a).2 = alt C k x := by
  obtain ⟨S,hS,e,g⟩ := Projection.secant_of_strict
    (C.smooth.hasStrictDerivAt (x:=t) one_ne_zero)
  have pos : 0 < cross (S (t,t)) (normal C (t,t).1) := by
    rw [e]
    exact oriented C t
  have h : ∀ᶠ z in 𝓝 (t,t), 0 < cross (S z) (normal C z.1) :=
    continuousAt_const.eventually_lt
      (cross_cont.continuousAt.comp (hS.prodMk ((normal_cont C).comp continuous_fst).continuousAt)) pos
  obtain ⟨U,hU,W,hW,b⟩ := mem_nhds_prod_iff.mp h
  let p := fun s : ℝ => (s : Clock)
  have op : IsOpenMap p := QuotientAddGroup.isOpenMap_coe
  refine ⟨p '' interior W,op _ isOpen_interior,⟨t,mem_interior_iff_mem_nhds.mpr hW,rfl⟩,?_⟩
  filter_upwards [hU] with x hx
  rintro _ ⟨s,hs,rfl⟩ u hu
  have a : 0 < cross (S (x,s)) (normal C x) :=
    b (show (x,s) ∈ U ×ˢ W from ⟨hx,interior_subset hs⟩)
  unfold p at hu ⊢
  rw [pt] at hu ⊢
  change C.f s = C.f x + u • normal C x at hu
  have c := g x s
  rw [hu,add_sub_cancel_left] at c
  have d := congrArg (cross (S (x,s))) c
  rw [cross_smul,cross_smul,show cross (S (x,s)) (S (x,s)) = 0 by unfold cross; ring,
    mul_zero] at d
  have z := (mul_eq_zero.mp d).resolve_right a.ne'
  rw [z,zero_smul] at c
  have nz : S (x,s) ≠ 0 := by
    intro e'
    simp [e',cross] at a
  have w := sub_eq_zero.mp ((smul_eq_zero.mp c.symm).resolve_right nz)
  exact ⟨z,congrArg (alt C k) w⟩

theorem uniform_guard {t : ℝ} (v : Visible C k t) :
    ∃ δ > (0:ℝ), ∀ᶠ x in 𝓝 t, ∀ r ∈ Ioo 0 δ, Guard C k x r := by
  obtain ⟨V,o,m,b⟩ := local_sec C k t
  let K := C.projection.spaceCurve k '' Vᶜ
  have ck : IsCompact K := o.isClosed_compl.isCompact.image
    (C.projection.spaceCurve_embedding k).continuous
  let A := {z : (ℝ × ℝ × ℝ) × Pt × ℝ |
    z.2.1 ≠ C.f z.1.1 + z.1.2.1 • normal C z.1.1 ∨ z.2.2 < alt C k z.1.1 - z.1.2.2}
  have oA : IsOpen A := by
    have hf := C.smooth.continuous
    have hn := normal_cont C
    have ha := alt_cont C k
    have h1 : IsOpen {z : (ℝ × ℝ × ℝ) × Pt × ℝ | z.2.1 ≠ C.f z.1.1 + z.1.2.1 • normal C z.1.1} := isOpen_ne_fun (by fun_prop) (by fun_prop)
    have h2 : IsOpen {z : (ℝ × ℝ × ℝ) × Pt × ℝ | z.2.2 < alt C k z.1.1 - z.1.2.2} := isOpen_lt (by fun_prop) (by fun_prop)
    exact h1.union h2
  have ok : {(t,(0:ℝ),(0:ℝ))} ×ˢ K ⊆ A := by
    rintro ⟨x,y⟩ ⟨e,a,ha,rfl⟩
    change x = _ at e
    subst x
    simp only [A,mem_ofPred_eq,zero_smul,add_zero,sub_zero]
    refine or_iff_not_imp_left.mpr fun q => ?_
    have eq := not_not.mp q
    apply (v _ ⟨a,rfl⟩ eq).lt_of_ne
    intro z
    have e' := C.projection.spaceCurve_injective k
      ((show C.projection.spaceCurve k a = (C.f t,alt C k t) from Prod.ext eq z).trans (pt C k t).symm)
    exact ha (e'.symm ▸ m)
  obtain ⟨U,W,ou,_,su,sw,e⟩ := generalized_tube_lemma isCompact_singleton ck oA ok
  obtain ⟨δ,p,j⟩ := Metric.isOpen_iff.mp ou _ (su (mem_singleton _))
  refine ⟨δ,p,?_⟩
  filter_upwards [b,ball_mem_nhds t p] with x hx ex
  intro r hr
  refine ⟨hr.1,?_⟩
  rintro _ ⟨a,rfl⟩ u hu q y
  by_cases av : a ∈ V
  · exact hx a av u q
  have l : (x,u,r) ∈ ball (t,(0:ℝ),(0:ℝ)) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff,Real.dist_eq u,Real.dist_eq r,
      sub_zero,sub_zero,abs_of_pos hr.1]
    exact ⟨ex,hu.trans_lt hr.2,hr.2⟩
  have bad := e (show ((x,u,r),C.projection.spaceCurve k a) ∈ U ×ˢ W from
    ⟨j l,sw ⟨a,av,rfl⟩⟩)
  exact ((bad.resolve_left (not_not.mpr q)).not_ge y).elim

end Knot.Stem.Trace
