module

public import Knot.ContinuousTrace
public import Knot.ContinuousCut

@[expose] public section


/-! An atlas supplies local side markers in traversal order. Around each
crossing they are joined through the complement according to the four
sectors. There is no assumption on the number or topology of the faces. -/
noncomputable section
namespace Knot.Geometry
open Winding Conway Set Count

/-- A connection through the complement of the drawing. -/
def Route (f : ℝ → Pt) (p q : Pt) : Prop :=
  ∃ z : ℝ → Pt, Continuous z ∧ z 0 = p ∧ z 1 = q ∧
    ∀ t ∈ Icc (0:ℝ) 1, Clear f (z t) 0 1

variable {ι : Type} [Fintype ι]

/-- At k, the segment joining the two side markers tests a regular arc in
the gap after the first k visits. Its two ends are ordered by the chosen
left/right convention. The last marker connects back to the first through
the uncut arc. Entries beyond the last repeat the initial side labels. -/
structure Atlas (g : Trace ι) where
  side : ℕ → Bool → Pt
  cuts : ∀ k, k ≤ Fintype.card ι * 2 → Winding.Cut g.f (side k)
  after : ∀ k (h : k ≤ Fintype.card ι * 2) j, j < k → g.time j ≤ (cuts k h).a
  before : ∀ k (h : k ≤ Fintype.card ι * 2) j, k ≤ j → j < Fintype.card ι * 2 →
    (cuts k h).b ≤ g.time j
  seam : ∀ b, Route g.f (side (Fintype.card ι * 2) b) (side 0 b)
  padding : ∀ k, Fintype.card ι * 2 < k → side k = side 0
  turn : ι → Bool
  nw : ∀ i, Route g.f (side (g.visits.left i) (turn i)) (side (g.visits.right i+1) (turn i))
  sw : ∀ i, Route g.f (side (g.visits.left i) (!(turn i))) (side (g.visits.right i) (turn i))
  ne : ∀ i, Route g.f (side (g.visits.left i+1) (turn i)) (side (g.visits.right i+1) (!(turn i)))
  se : ∀ i, Route g.f (side (g.visits.left i+1) (!(turn i))) (side (g.visits.right i) (!(turn i)))

namespace Trace
variable (g : Trace ι)

theorem occurs (k : ℕ) (hk : k < Fintype.card ι * 2) :
    ∃ i, g.visits.left i = k ∨ g.visits.right i = k := by
  let pos : ι × Bool → Fin (Fintype.card ι * 2) := fun z =>
    ⟨if z.2 then g.visits.right z.1 else g.visits.left z.1,by
      split
      · exact g.bounded _
      · exact lt_trans (g.visits.ordered _) (g.bounded _)⟩
  have hi : Function.Injective pos := fun _ _ e => g.visits.distinct (congrArg Fin.val e)
  have hs : Function.Bijective pos := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,by simp⟩
  obtain ⟨⟨i,b⟩,e⟩ := hs.2 ⟨k,hk⟩
  refine ⟨i,?_⟩
  cases b
  · exact Or.inl (congrArg Fin.val e)
  · exact Or.inr (congrArg Fin.val e)

theorem past_or_gap (k : ℕ) (h : Arcs.Past g.visits k ∨ Arcs.Gap g.visits k) :
    Fintype.card ι * 2 ≤ k := by
  by_contra! e
  obtain ⟨i,t⟩ := g.occurs k e
  rcases h with h|h
  · have u := g.visits.ordered i
    have v := h i
    omega
  · exact t.elim (h i).1 (h i).2

def first (i : ι) := g.time (g.visits.left i)
def last (i : ι) := g.time (g.visits.right i)

theorem subarc (i : ι) : g.first i ≤ g.last i :=
  (g.increasing _ _ (g.visits.ordered i) (g.bounded i)).le

end Trace

namespace Atlas
variable {g : Trace ι} (d : Atlas g)

def colors (a b : ℝ) (x : ℕ × Bool) : F := wind g.f (d.side x.1 x.2) a b

theorem coloring {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (he : g.f a = g.f b) :
    Regions.Coloring g.visits d.turn (d.colors a b) := by
  have eq {p q} (u : Route g.f p q) : wind g.f p a b = wind g.f q a b := by
    obtain ⟨z,hz,rfl,rfl,h⟩ := u
    exact constant_wind g.continuous hab hz (fun t ht => (h t ht).sub ha hb) (Or.inl he)
  have stop (k : ℕ) (v : Bool) (hk : Fintype.card ι * 2 ≤ k) :
      d.colors a b (k,v) = d.colors a b (0,v) := by
    rcases hk.eq_or_lt with h|h
    · subst k; exact eq (d.seam v)
    · simp [colors,d.padding _ h]
  intro x y h
  cases h with
  | gap k v hg =>
    have u := g.past_or_gap k (Or.inr hg)
    exact (stop k v u).trans (stop (k+1) v (by omega)).symm
  | close k v hp => exact stop k v (g.past_or_gap k (Or.inl hp))
  | nw i => exact eq (d.nw i)
  | sw i => exact eq (d.sw i)
  | ne i => exact eq (d.ne i)
  | se i => exact eq (d.se i)

def whole := d.colors 0 1
def part (i : ι) := d.colors (g.first i) (g.last i)

theorem whole_coloring : Regions.Coloring g.visits d.turn d.whole :=
  d.coloring le_rfl le_rfl zero_le_one g.closed

theorem part_coloring (i : ι) : Regions.Coloring g.visits d.turn (d.part i) :=
  d.coloring (g.start i).le (g.finish i).le (g.subarc i) (g.same i)

theorem whole_side (k : ℕ) (hk : k ≤ Fintype.card ι * 2) :
    Regions.side d.whole k = 1 :=
  (d.cuts k hk).inside_wind g.continuous le_rfl le_rfl (d.cuts k hk).ha (d.cuts k hk).hb

theorem part_side (k : ℕ) (hk : k ≤ Fintype.card ι * 2) (i : ι) :
    Regions.side (d.part i) k = ((if g.visits.left i < k then 1 else 0) +
      (if g.visits.right i < k then 1 else 0) : F) := by
  have outside (h : (d.cuts k hk).b ≤ g.first i ∨ g.last i ≤ (d.cuts k hk).a) :
      Regions.side (d.part i) k = 0 := by
    have e := (d.cuts k hk).outside_wind g.continuous (g.start i).le (g.finish i).le
      (g.subarc i) h.symm
    change wind _ _ (g.first i) (g.last i) + wind _ _ (g.first i) (g.last i) = _
    refine Eq.trans (congrArg (fun x => x + wind g.f (d.side k false) (g.first i) (g.last i)) e) ?_
    exact (show ∀ x : F, x+x=0 by decide) _
  rcases lt_or_ge (g.visits.right i) k with h|h
  · rw [outside (Or.inr (d.after k hk _ h)),ite_eq_left (lt_trans (g.visits.ordered i) h),
      ite_eq_left h]
    decide
  rcases lt_or_ge (g.visits.left i) k with w|w
  · rw [ite_eq_left w,ite_eq_right (not_lt.mpr h),add_zero]
    exact (d.cuts k hk).inside_wind g.continuous (g.start i).le (g.finish i).le
      (d.after k hk _ w) (d.before k hk _ h (g.bounded i))
  · rw [outside (Or.inl (d.before k hk _ w (lt_trans (g.visits.ordered i) (g.bounded i)))),
      ite_eq_right (not_lt.mpr w),ite_eq_right (not_lt.mpr h),zero_add]

end Atlas
end Knot.Geometry
