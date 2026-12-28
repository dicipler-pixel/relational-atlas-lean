module
public import WSpec

@[expose] public section
noncomputable section
namespace Knot.Wall
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Lanes Knot.Sheets.Relay Knot.Stem.Trace
open Set Filter Topology

variable (C : ClassicalProjection) (k : C.KnotLift)

/-- There is no equality case on the complement itself. -/
theorem not_level (x : C.Complement k) (a : Clock) (q : foot C k a = x.val.1) :
    level C k a ≠ x.val.2 := fun h => x.property ⟨a,Prod.ext q h⟩

theorem closed_above :
    IsClosed {z : C.Complement k × Clock | Above C k z.1 z.2} := by
  have m : Continuous (foot C k) := (C.projection.spaceCurve_embedding k).continuous.fst
  have n : Continuous (level C k) := (C.projection.spaceCurve_embedding k).continuous.snd
  have a : IsClosed {z : C.Complement k × Clock | foot C k z.2 = z.1.val.1} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have b : IsClosed {z : C.Complement k × Clock | z.1.val.2 ≤ level C k z.2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  apply (show ∀ U V : Set (C.Complement k × Clock), IsClosed U → U = V → IsClosed V from fun U V h e => e ▸ h) _ _ (a.inter b)
  apply Set.ext
  rintro ⟨x,t⟩
  exact ⟨fun h => ⟨h.1,h.2.lt_of_ne (not_level C k x t h.1).symm⟩,
    fun h => ⟨h.1,h.2.le⟩⟩

/-- Nearby complement points can lose strands. No new strand can enter
from outside any prescribed neighborhoods of the old upper fiber. -/
theorem nearby (x : C.Complement k) (V : Set Clock)
    (h : ∀ a, Above C k x a → V ∈ 𝓝 a) :
    ∀ᶠ y in 𝓝 x, ∀ a, Above C k y a → a ∈ V := by
  have a : {x} ×ˢ (interior V)ᶜ ⊆ {z : C.Complement k × Clock | Above C k z.1 z.2}ᶜ := by
    rintro ⟨y,t⟩ ⟨e,f⟩ z
    change y = x at e
    subst y
    exact f (mem_interior_iff_mem_nhds.mpr (h t z))
  obtain ⟨P,Q,o,_,p,q,b⟩ := generalized_tube_lemma isCompact_singleton
    isOpen_interior.isClosed_compl.isCompact (closed_above C k).isOpen_compl a
  filter_upwards [o.mem_nhds (p (mem_singleton x))] with y u
  intro t t'
  by_contra w
  exact b (show (y,t) ∈ P ×ˢ Q from ⟨u,q (fun h' => w (interior_subset h'))⟩) t'

theorem above_unique_time : Function.Injective
    (fun z : C.Site × Bool => (C.projection.atTime z : Clock)) := by
  have a (z : C.Site × Bool) : C.projection.atTime z ∈ Ico (0:ℝ) (0+1) := by
    rw [zero_add]
    exact Ioo_subset_Ico_self (C.projection.ends z)
  intro i j e
  exact C.projection.injective ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a i) (a j)).mp e)

theorem upper_lower (i j : C.Site) : U C k i ≠ D C k j := by
  intro e
  have z : (i,!(C.projection.above k i)) = (j,C.projection.above k j) :=
    above_unique_time C e
  obtain ⟨rfl,y⟩ := Prod.mk.inj z
  cases h : C.projection.above k i <;> simp [h] at y

theorem lower_inj : Function.Injective (D C k) := by
  intro i j h
  have z : (i,C.projection.above k i) = (j,C.projection.above k j) :=
    above_unique_time C h
  exact (Prod.mk.inj z).1

theorem upper_of_lower {x : C.Complement k} {i : C.Site}
    (u : Above C k x (D C k i)) : Above C k x (U C k i) := by
  have h := placed C k i
  have a : over C k i ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (C.projection.ends _)
  have b : under C k i ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (C.projection.ends _)
  unfold Above foot level D at u
  unfold Above foot level U
  rw [C.projection.spaceCurve_apply k b] at u
  rw [C.projection.spaceCurve_apply k a]
  exact ⟨h.equal.trans u.1,u.2.trans h.high⟩

theorem lower_iff_pair (x : C.Complement k) (i : C.Site) :
    Above C k x (D C k i) ↔ PairAt C k x i := by
  refine ⟨fun d => ⟨upper_of_lower C k d,d,?_⟩,fun z => z.2.1⟩
  intro s b
  have u := (upper_of_lower C k d).1
  obtain ⟨v,hv,rfl⟩ := AddCircle.eq_coe_Ico s
  have a : over C k i ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (C.projection.ends _)
  have e := b.1.trans u.symm
  unfold foot U at e
  rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self hv),
    C.projection.spaceCurve_apply k a] at e
  rcases (placed C k i).only v (Ico_subset_Icc_self hv) e with t|t
  · exact .inl (congrArg (fun y : ℝ => (y : Clock)) t)
  · exact .inr (congrArg (fun y : ℝ => (y : Clock)) t)

theorem pair_near (x : C.Complement k) :
    ∀ᶠ y in 𝓝 x, ∀ i, PairAt C k y i → PairAt C k x i := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases h : PairAt C k x i
  · exact Eventually.of_forall (fun _ _ => h)
  have c : IsClosed {y | Above C k y (D C k i)} :=
    (closed_above C k).preimage
      (show Continuous (fun y : C.Complement k => (y,D C k i)) from
        continuous_id.prodMk continuous_const)
  filter_upwards [c.isOpen_compl.mem_nhds (x:=x) (fun e => h ((lower_iff_pair C k x i).mp e))]
    with y hy
  exact fun v => (hy v.2.1).elim

theorem ordered_pair {x : C.Complement k} {a b : ℝ}
    (ha : a ∈ Ico (0:ℝ) 1) (hb : b ∈ Ico (0:ℝ) 1) (ab : a < b)
    (p : Above C k x a) (q : Above C k x b) : ∃ i, PairAt C k x i := by
  have e := p.1.trans q.1.symm
  unfold foot at e
  rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self ha),
    C.projection.spaceCurve_apply k (Ico_subset_Icc_self hb)] at e
  change C.f a = C.f b at e
  have u : 0 < a := by
    refine ha.1.lt_of_ne fun h => ?_
    exact C.seam b ⟨ha.1.trans_lt ab,hb.2⟩ (e.symm.trans (congrArg C.f h.symm))
  let i : C.Site := ⟨(a,b),u,ab,hb.2,e⟩
  refine ⟨i,(lower_iff_pair C k x i).mp ?_⟩
  unfold D under
  cases C.projection.above k i
  · exact p
  · exact q

theorem classify (x : C.Complement k) :
    OpenSky x ∨ (∃ a, SoloAt C k x a) ∨ (∃ i, PairAt C k x i) := by
  by_cases u : ∃ a, Above C k x a
  · right
    obtain ⟨a,p⟩ := u
    by_cases v : ∀ b, Above C k x b → b = a
    · exact .inl ⟨a,p,v⟩
    push Not at v
    obtain ⟨b,q,h⟩ := v
    obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico a
    obtain ⟨s,hs,rfl⟩ := AddCircle.eq_coe_Ico b
    have ne : s ≠ t := fun e => h (congrArg (fun y : ℝ => (y : Clock)) e)
    right
    rcases lt_or_gt_of_ne ne with z|z
    · exact ordered_pair C k hs ht z q p
    · exact ordered_pair C k ht hs z p q
  left
  rintro _ ⟨a,rfl⟩ e
  exact lt_of_le_of_ne (le_of_not_gt fun h => u ⟨a,e,h⟩) (not_level C k x a e)

theorem vertical : Vertical C k where
  casesAt := classify C k
  regular := by
    rintro x a h i rfl
    exact upper_lower C k i i (h.2 _ (upper_of_lower C k h.1))
  aboveOver := upper_lower C k
  distinct i := upper_lower C k i i
  nearby := nearby C k
  pair_near := pair_near C k
  unique := by
    intro x i j p q
    rcases q.2.2 _ p.2.1 with h|h
    · exact (upper_lower C k j i h.symm).elim
    · exact lower_inj C k h

end Knot.Wall
