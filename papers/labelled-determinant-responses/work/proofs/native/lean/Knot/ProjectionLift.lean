module

public import Knot.Projection
public import Knot.HeightsPeriodic

@[expose] public section


/-! A real height separates the two strands over each crossing. Every
overpass assignment occurs for an actual closed space curve with this
same projection and with a smooth periodic choice of height. -/
noncomputable section
namespace Knot.Geometry.Projection
open Winding Set
variable (p : Projection)

structure Lift where
  height : ℝ → ℝ
  continuous : Continuous height
  closed : height 0 = height 1
  simple : InjOn (fun t => (p.f t,height t)) (Ico 0 1)

def above (k : p.Lift) (i : p.Site) := decide (k.height i.val.2 < k.height i.val.1)

theorem separates (k : p.Lift) (i : p.Site) :
    k.height i.val.1 ≠ k.height i.val.2 := by
  obtain ⟨a,b,c,e⟩ := i.property
  intro h
  exact b.ne (k.simple ⟨a.le,b.trans c⟩ ⟨(a.trans b).le,c⟩ (Prod.ext e h))

theorem simple_of_separates (h : ℝ → ℝ)
    (hs : ∀ i : p.Site, h i.val.1 ≠ h i.val.2) :
    InjOn (fun t => (p.f t,h t)) (Ico 0 1) := by
  have aux (a b : ℝ) (ha : a ∈ Ico (0:ℝ) 1) (hb : b ∈ Ico (0:ℝ) 1)
      (lt : a < b) (he : (p.f a,h a) = (p.f b,h b)) : False := by
    obtain ⟨q,w⟩ := Prod.mk.inj he
    rcases ha.1.eq_or_lt with e|e
    · subst a
      exact p.seam b ⟨lt,hb.2⟩ q.symm
    exact hs ⟨(a,b),e,lt,hb.2,q⟩ w
  intro a ha b hb eq
  exact le_antisymm (le_of_not_gt (fun h' => aux b a hb ha h' eq.symm))
    (le_of_not_gt (fun h' => aux a b ha hb h' eq))

theorem comparisons (k : p.Lift) (i : p.Site) :
    (p.above k i = true ↔ k.height (p.trace.time (p.trace.visits.right i)) <
      k.height (p.trace.time (p.trace.visits.left i))) ∧
    (p.above k i = false ↔ k.height (p.trace.time (p.trace.visits.left i)) <
      k.height (p.trace.time (p.trace.visits.right i))) := by
  simp only [trace,left_time,right_time,above,decide_eq_true_eq,decide_eq_false_iff_not]
  exact ⟨trivial,not_lt.trans ⟨fun h => lt_of_le_of_ne h (p.separates k i),le_of_lt⟩⟩

theorem realize (v : p.Site → Bool) :
    ∃ k : p.Lift, p.above k = v ∧ Function.Periodic k.height 1 ∧
      ∀ n, ContDiff ℝ n k.height := by
  let z : p.Site × Bool → ℝ := fun i => if v i.1 ^^ i.2 then 1 else 0
  obtain ⟨h,sm,period,e⟩ := Heights.periodic p.atTime p.injective
    (fun i => (p.ends i).1) (fun i => (p.ends i).2) z
  have a (i : p.Site) : h i.val.1 = if v i then 1 else 0 := by
    cases u : v i <;> simpa [atTime,z,u] using e (i,false)
  have b (i : p.Site) : h i.val.2 = if !v i then 1 else 0 := by
    cases u : v i <;> simpa [atTime,z,u] using e (i,true)
  have sep (i : p.Site) : h i.val.1 ≠ h i.val.2 := by
    rw [a,b]
    cases q : v i <;> simp
  refine ⟨⟨h,(sm 0).continuous,by simpa using (period 0).symm,
    p.simple_of_separates h sep⟩,?_,period,sm⟩
  funext i
  change decide (h i.val.2 < h i.val.1) = v i
  rw [a,b]
  cases q : v i <;> simp

/-- The switched table can be interpreted pointwise by changing only
the real height of the spatial knot. -/
theorem switch (k : p.Lift) (s : Finset p.Site) :
    ∃ j : p.Lift, ∀ i, p.above j i = (p.above k i ^^ decide (i ∈ s)) := by
  obtain ⟨j,hj,_⟩ := p.realize (fun i => p.above k i ^^ decide (i ∈ s))
  exact ⟨j,congrFun hj⟩

end Knot.Geometry.Projection
