module

public import Knot.ContinuousRay

@[expose] public section


/-! At a transverse double point, two short branch displacements form
a parallelogram. Its fourth vertex belongs to both incident side sectors.
Compactness makes the clearance uniform along each entire open segment. -/
noncomputable section
namespace Knot.Geometry.Crossing
open Winding Filter Set Topology

theorem tube {X : Type} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    (P : ℝ → X → Prop) (h : ∀ x ∈ K, ∀ᶠ q : ℝ × X in 𝓝 (0,x), P q.1 q.2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, P t x := by
  refine hc.induction_on (p := fun s => ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ s, P t x)
    (by simp) ?_ ?_ ?_
  · intro s t hs ht
    exact ht.mono fun _ e x hx => e x (hs hx)
  · intro s t hs ht
    exact (hs.and ht).mono fun _ e x hx => hx.elim (e.1 x) (e.2 x)
  · intro x hx
    have e := h x hx
    rw [nhds_prod_eq] at e
    obtain ⟨u,hu,v,hv,eq⟩ := mem_prod_iff.mp e
    exact ⟨v,mem_nhdsWithin_of_mem_nhds hv,
      (eventually_mem_set.mpr hu).mono fun t ht y hy => eq (a:=(t,y)) ⟨ht,hy⟩⟩

theorem cross_lim {α : Type} {l : Filter α} {a b : α → Pt} {u v : Pt}
    (ha : Tendsto a l (𝓝 u)) (hb : Tendsto b l (𝓝 v)) :
    Tendsto (fun x => cross (a x) (b x)) l (𝓝 (cross u v)) :=
  ((continuous_fst.tendsto _ |>.comp ha).mul (continuous_snd.tendsto _ |>.comp hb)).sub
    ((continuous_snd.tendsto _ |>.comp ha).mul (continuous_fst.tendsto _ |>.comp hb))

theorem anti (a b : Pt) : cross a b = -cross b a := by unfold cross; ring

theorem bline (a b : Pt) (x y : ℝ) : cross a (x • a + y • b) = y * cross a b := by
  simp [cross]; ring

theorem nonparallel {a b : Pt} (h : cross a b ≠ 0)
    {x y : ℝ} (hy : y ≠ 0) (e : x • a = y • b) : False := by
  have t := bline a b 0 y
  rw [← e,zero_smul,zero_add] at t
  have zero : cross a (x • a) = 0 := by simp [cross]; ring
  exact mul_ne_zero hy h (t.symm.trans zero)

variable {f : ℝ → Pt} {a b : ℝ} {A B : Pt}

theorem rays (hf : Continuous f) (he : f a = f b)
    (only : ∀ t ∈ Icc (0:ℝ) 1, f t = f a → t = a ∨ t = b)
    (sa : Secant f a A) (sb : Secant f b B) (hne : cross A B ≠ 0)
    {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Ray f (f (a+u*h)) (f (a+u*h) + (f (b+v*h) - f b)) := by
  obtain ⟨L,hL,eL,sL⟩ := sa
  obtain ⟨M,hM,eM,sM⟩ := sb
  let P (h : ℝ) (rt : ℝ × ℝ) := h ≠ 0 → rt.1 ≠ 0 →
    f rt.2 ≠ f (a+u*h) + rt.1 • (f (b+v*h) - f b)
  let K := (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)
  suffices ∀ᶠ h in 𝓝 (0:ℝ), ∀ rt ∈ K, P h rt by
    filter_upwards [this.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)),self_mem_nhdsWithin] with h w hh
    intro r hr
    rw [add_sub_cancel_left]
    exact fun t ht => w (r,t) ⟨⟨hr.1.le,hr.2⟩,ht⟩ (ne_of_gt hh) hr.1.ne'
  apply tube (isCompact_Icc.prod isCompact_Icc)
  rintro ⟨r,t⟩ ⟨_,ht⟩
  let F := 𝓝 ((0:ℝ),(r,t))
  have dz : Tendsto Prod.fst F (𝓝 (0:ℝ)) := continuous_fst.tendsto _
  have rz : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.1) F (𝓝 r) :=
    (continuous_fst.comp continuous_snd).tendsto _
  have tz : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.2) F (𝓝 t) :=
    (continuous_snd.comp continuous_snd).tendsto _
  have ax : Tendsto (fun q => a + u*q.1) F (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).add ((tendsto_const_nhds (x:=u)).mul dz)
  have bx : Tendsto (fun q => b + v*q.1) F (𝓝 b) := by
    simpa using (tendsto_const_nhds (x:=b)).add ((tendsto_const_nhds (x:=v)).mul dz)
  have l : Tendsto L (𝓝 (a,a)) (𝓝 A) := eL ▸ hL.tendsto
  have m : Tendsto M (𝓝 (b,b)) (𝓝 B) := eM ▸ hM.tendsto
  have mb := m.comp ((tendsto_const_nhds (x:=b)).prodMk_nhds bx)
  by_cases c : f t = f a
  · rcases only t ht c with eq|eq
    · have lt' : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.2) F (𝓝 a) := eq ▸ tz
      have q := (cross_lim (l.comp (ax.prodMk_nhds lt')) mb).eventually_ne hne
      filter_upwards [q] with z nz
      intro hh hr e
      change f z.2.2 = f (a+u*z.1) + z.2.1 • (f (b+v*z.1) - f b) at e
      have rel := (sL (a+u*z.1) z.2.2).symm
      rw [e,add_sub_cancel_left,sM,add_sub_cancel_left,smul_smul] at rel
      exact nonparallel nz (mul_ne_zero hr (mul_ne_zero hv hh)) rel
    · have lt' : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.2) F (𝓝 b) := eq ▸ tz
      have la := l.comp ((tendsto_const_nhds (x:=a)).prodMk_nhds ax)
      have mt := m.comp ((tendsto_const_nhds (x:=b)).prodMk_nhds lt')
      have hne' : cross B (u • A + (r*v) • B) ≠ 0 := by
        rw [add_comm,bline,anti]
        exact mul_ne_zero hu (neg_ne_zero.mpr hne)
      have q := (cross_lim mt (((tendsto_const_nhds (x:=u)).smul la).add
        ((rz.mul (tendsto_const_nhds (x:=v))).smul mb))).eventually_ne hne'
      filter_upwards [q] with z nz
      intro hh _ e
      change f z.2.2 = f (a+u*z.1) + z.2.1 • (f (b+v*z.1) - f b) at e
      have rel := (sM b z.2.2).symm
      rw [e,add_sub_right_comm,← he,sL,he,sM,add_sub_cancel_left,add_sub_cancel_left] at rel
      apply nonparallel (x:=z.2.2 - b) nz hh
      dsimp only [Function.comp_apply]
      rw [rel,smul_add,smul_smul,smul_smul,smul_smul]
      ring_nf
  · have pz := (hf.tendsto _).comp tz
    have az := (hf.tendsto _).comp ax
    have bz := (hf.tendsto _).comp bx
    have nz : f t - (f a + r • (f b - f b)) ≠ 0 := by simpa using sub_ne_zero.mpr c
    have q := (pz.sub (az.add (rz.smul (bz.sub tendsto_const_nhds)))).eventually_ne nz
    filter_upwards [q] with z h
    exact fun _ _ => sub_ne_zero.mp h

end Knot.Geometry.Crossing
