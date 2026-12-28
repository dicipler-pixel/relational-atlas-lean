module

public import Knot.ContinuousTrace

@[expose] public section


/-! Extract all double points and their time ranks from the actual real map.
The diagonal and the seam are included in the local isolation test.
Compactness, rather than an input list of sites, gives finiteness. -/
noncomputable section
namespace Knot.Geometry
open Winding Set Filter Topology

def events (f : ℝ → Pt) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < 1 ∧ f q.1 = f q.2}

/-- A projection with a regular seam. The local condition says that nearby
parameters on one branch cannot collide, and nearby distinct branches meet
only at the indicated double point. The two endpoints represent the seam. -/
structure Projection where
  f : ℝ → Pt
  continuous : Continuous f
  closed : f 0 = f 1
  seam : ∀ t ∈ Ioo (0:ℝ) 1, f t ≠ f 0
  mate : ∀ a ∈ Ioo (0:ℝ) 1, ∀ b ∈ Ioo (0:ℝ) 1, ∀ c ∈ Ioo (0:ℝ) 1,
    a ≠ b → a ≠ c → f a = f b → f a = f c → b = c
  isolated : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, f a = f b →
    ∀ᶠ q in 𝓝 (a,b), q ∈ events f → q = (a,b)

namespace Projection
variable (p : Projection)

theorem finite : (events p.f).Finite := by
  let S := (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)
  have sub : events p.f ⊆ S := by
    rintro ⟨a,b⟩ ⟨ha,hab,hb,_⟩
    exact ⟨⟨ha.le,(hab.trans hb).le⟩,⟨(ha.trans hab).le,hb.le⟩⟩
  have K : IsCompact S := isCompact_Icc.prod isCompact_Icc
  suffices (S ∩ events p.f).Finite by rwa [inter_eq_self_of_subset_right sub] at this
  refine K.induction_on (p := fun s => (s ∩ events p.f).Finite)
    (by simp) (fun _ _ h k => k.subset (inter_subset_inter h (Subset.refl _))) ?_ ?_
  · intro s t a b
    rw [union_inter_distrib_right]
    exact a.union b
  · rintro ⟨a,b⟩ ⟨ha,hb⟩
    have h : ∀ᶠ q in 𝓝 (a,b), q ∈ events p.f → q = (a,b) := by
      by_cases e : p.f a = p.f b
      · exact p.isolated a ha b hb e
      have closed := isClosed_eq (p.continuous.comp (continuous_fst (Y:=ℝ)))
        (p.continuous.comp continuous_snd)
      filter_upwards [closed.isOpen_compl.mem_nhds (x:=(a,b)) e] with q hq
      exact fun h => (hq h.2.2.2).elim
    refine ⟨_,mem_nhdsWithin_of_mem_nhds h,(finite_singleton (a,b)).subset ?_⟩
    exact fun _ h => h.1 h.2

abbrev Site := ↥(events p.f)
instance sites : Fintype p.Site := p.finite.fintype
instance eqSite : DecidableEq p.Site := Classical.typeDecidableEq _

def atTime (i : p.Site × Bool) : ℝ := if i.2 then i.1.val.2 else i.1.val.1

theorem ends (i : p.Site × Bool) :
    0 < p.atTime i ∧ p.atTime i < 1 := by
  obtain ⟨⟨⟨a,b⟩,ha,hab,hb,_⟩,e⟩ := i
  cases e
  · exact ⟨ha,hab.trans hb⟩
  · exact ⟨ha.trans hab,hb⟩

def other (i : p.Site × Bool) := (i.1,!i.2)

theorem partner (i : p.Site × Bool) :
    p.atTime i ≠ p.atTime (p.other i) ∧ p.f (p.atTime i) = p.f (p.atTime (p.other i)) := by
  obtain ⟨⟨⟨a,b⟩,_,hab,_,e⟩,z⟩ := i
  cases z
  · exact ⟨hab.ne,e⟩
  · exact ⟨hab.ne',e.symm⟩

theorem injective : Function.Injective p.atTime := by
  intro i j h
  have eq := p.mate _ (p.ends i) _ (p.ends (p.other i)) _ (p.ends (p.other j))
    (p.partner i).1 (h.symm ▸ (p.partner j).1) (p.partner i).2
    (by rw [h]; exact (p.partner j).2)
  obtain ⟨⟨⟨a,b⟩,_,hab,_,_⟩,u⟩ := i
  obtain ⟨⟨⟨c,d⟩,_,hcd,_,_⟩,w⟩ := j
  change a < b at hab
  change c < d at hcd
  cases u <;> cases w <;> simp [atTime,other] at h eq
  · exact Prod.ext (Subtype.ext (Prod.ext h eq)) rfl
  · exact (not_lt.mpr (by rw [h,eq]; exact hcd.le) hab).elim
  · exact (not_lt.mpr (by rw [h,eq]; exact hcd.le) hab).elim
  · exact Prod.ext (Subtype.ext (Prod.ext eq h)) rfl

def clock := Finset.univ.image p.atTime
theorem size : p.clock.card = Fintype.card p.Site * 2 := by
  rw [clock,Finset.card_image_of_injective _ p.injective,Finset.card_univ,Fintype.card_prod,
    Fintype.card_bool]

def tick (i : p.Site × Bool) : ↥p.clock :=
  ⟨p.atTime i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

def pos (i : p.Site × Bool) := (p.clock.orderIsoOfFin p.size).symm (p.tick i)

theorem pos_inj : Function.Injective p.pos := by
  intro i j eq
  exact p.injective (congrArg Subtype.val ((p.clock.orderIsoOfFin p.size).symm.injective eq))

def visits : Conway.Visits p.Site where
  left i := (p.pos (i,false)).val
  right i := (p.pos (i,true)).val
  ordered i := (p.clock.orderIsoOfFin p.size).symm.strictMono
    (show p.tick (i,false) < p.tick (i,true) from i.property.2.1)
  distinct := by
    intro i j
    have e (q : p.Site × Bool) : (if q.2 then (p.pos (q.1,true)).val
        else (p.pos (q.1,false)).val) = (p.pos q).val := by
      rcases q with ⟨a,_|_⟩ <;> rfl
    intro h
    exact p.pos_inj (Fin.ext ((e i).symm.trans (h.trans (e j))))

def time (k : ℕ) := if h : k < Fintype.card p.Site * 2 then
    ((p.clock.orderIsoOfFin p.size) ⟨k,h⟩).val else 1

theorem lookup (i : p.Site × Bool) : p.time (p.pos i).val = p.atTime i := by
  rw [time,dite_eq_left (p.pos i).isLt]
  change ((p.clock.orderIsoOfFin p.size) (p.pos i)).val = _
  rw [pos,OrderIso.apply_symm_apply]
  rfl

theorem left_time (i : p.Site) : p.time (p.visits.left i) = i.val.1 := p.lookup (i,false)
theorem right_time (i : p.Site) : p.time (p.visits.right i) = i.val.2 := p.lookup (i,true)

def trace : Trace p.Site where
  f := p.f
  continuous := p.continuous
  closed := p.closed
  visits := p.visits
  time := p.time
  increasing k l h b := by
    rw [time,time,dite_eq_left (lt_trans h b),dite_eq_left b]
    exact (p.clock.orderIsoOfFin p.size).strictMono (show (⟨k,lt_trans h b⟩ : Fin _) < ⟨l,b⟩ from h)
  bounded i := (p.pos (i,true)).isLt
  start i := by rw [left_time]; exact i.property.1
  finish i := by rw [right_time]; exact i.property.2.2.1
  same i := by rw [left_time,right_time]; exact i.property.2.2.2

end Projection
end Knot.Geometry
