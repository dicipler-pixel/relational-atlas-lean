module
public import GenAway

@[expose] public section
noncomputable section
namespace Knot.Sheets.Relay
open Set Metric Filter Topology unitInterval Knot.Geometry Knot.Winding FundamentalGroup

variable (C : ClassicalProjection) (k : C.KnotLift)

def critical : Set Pt := insert (C.f 0) ((fun q : ℝ × ℝ => C.f q.1) '' events C.f)

theorem critical_finite : (critical C).Finite :=
  (C.projection.finite.image (fun q : ℝ × ℝ => C.f q.1)).insert _

theorem critical_shadow : critical C ⊆ Prod.fst '' Set.range (C.projection.spaceCurve k) := by
  have inc (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      C.f u ∈ Prod.fst '' Set.range (C.projection.spaceCurve k) :=
    ⟨_,⟨(u : AddCircle (1:ℝ)),rfl⟩,congrArg Prod.fst (C.projection.spaceCurve_apply k hu)⟩
  rintro p (rfl|⟨q,v,rfl⟩)
  · exact inc 0 (left_mem_Icc.mpr zero_le_one)
  exact inc _ ⟨v.1.le,(v.2.1.trans v.2.2.1).le⟩

theorem solo_of_good {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : C.f t ∉ critical C) :
    t ∈ Ioo (0:ℝ) 1 ∧ Solo C.f t := by
  have a (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (e : C.f r = C.f t) : r ∈ Ioo (0:ℝ) 1 := by
    refine ⟨hr.1.lt_of_ne ?_,hr.2.lt_of_ne ?_⟩
    · rintro rfl
      exact h (Or.inl e.symm)
    · rintro rfl
      exact h (Or.inl (e.symm.trans C.projection.closed.symm))
  have g := a t ht rfl
  refine ⟨g,?_⟩
  intro u hu e
  have b := a u hu e
  rcases lt_trichotomy u t with l|l|l
  · exact (h (Or.inr ⟨(u,t),⟨b.1,l,g.2,e⟩,e⟩)).elim
  · exact l
  exact (h (Or.inr ⟨(t,u),⟨g.1,l,b.2,e.symm⟩,rfl⟩)).elim

theorem sky_open : IsOpen {z : C.Complement k | OpenSky z} := by
  let F := C.projection.spaceCurve k
  have c : Continuous F := (C.projection.spaceCurve_embedding k).continuous
  let S := {p : C.Complement k × AddCircle (1:ℝ) |
    (F p.2).1 = p.1.val.1 ∧ p.1.val.2 ≤ (F p.2).2}
  have closedS : IsClosed S := (isClosed_eq (c.comp continuous_snd).fst
    (continuous_fst.subtype_val.fst)).inter
      (isClosed_le continuous_fst.subtype_val.snd (c.comp continuous_snd).snd)
  have e : {z : C.Complement k | OpenSky z} = (Prod.fst '' S)ᶜ := by
    ext z
    constructor
    · rintro h ⟨⟨x,u⟩,⟨i,j⟩,rfl⟩
      exact (h _ ⟨u,rfl⟩ i).not_ge j
    rintro m _ ⟨u,rfl⟩ i
    exact lt_of_not_ge (fun l => m ⟨(z,u),⟨i,l⟩,rfl⟩)
  rw [e]
  exact (isClosedMap_fst_of_compactSpace _ closedS).isOpen_compl

variable {C k} {h : ℝ} (w : High C k h) (H : Subgroup (C.PiOne k (roof w 0)))

/-- A local generation test on regular, single-strand shadows suffices globally. -/
theorem by_solo (test : ∀ t ∈ Ioo (0:ℝ) 1, Solo C.f t →
    ∀ z : C.Complement k, z.val.1 = C.f t → z.val.2 < k.height t →
      Local C k (stems w) H z) : H = ⊤ := by
  apply by_finite C k (stems w) H _ (critical_finite C) (critical_shadow C k)
  intro z nz
  by_cases s : OpenSky z
  · refine ⟨_,sky_open C k,s,?_⟩
    intro x y gx gy p hp
    rw [clear_wall w gx gy p hp]
    exact H.one_mem
  unfold OpenSky at s
  push Not at s
  obtain ⟨_,⟨u,rfl⟩,e,a⟩ := s
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico u
  have lt := Ico_subset_Icc_self ht
  rw [C.projection.spaceCurve_apply k lt] at e a
  change C.f t = z.val.1 at e
  have b := solo_of_good C lt (e.symm ▸ nz)
  apply test t b.1 b.2 z e.symm
  apply lt_of_le_of_ne a
  intro f
  exact z.property ⟨t,(C.projection.spaceCurve_apply k lt).trans (Prod.ext e f.symm)⟩
end Knot.Sheets.Relay
