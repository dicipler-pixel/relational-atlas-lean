module

public import Knot.AxisCut
public import Knot.ContinuousAtlas

@[expose] public section


/-! Construct all test segments simultaneously from local samples.
Each sample has a unique preimage and crosses its horizontal level
strictly. The only further geometric data are the side convention
and routes around the seam and four corners in the complement. -/
noncomputable section
namespace Knot.Geometry
open Winding Set Filter Topology

variable {ι : Type} [Fintype ι] {g : Trace ι}

structure Samples (g : Trace ι) where
  time : ℕ → ℝ
  inside : ∀ k, k ≤ Fintype.card ι * 2 → time k ∈ Ioo (0 : ℝ) 1
  after : ∀ k, k ≤ Fintype.card ι * 2 → ∀ j, j < k → g.time j < time k
  before : ∀ k, k ≤ Fintype.card ι * 2 → ∀ j, k ≤ j → j < Fintype.card ι * 2 → time k < g.time j
  solo : ∀ k, k ≤ Fintype.card ι * 2 → Solo g.f (time k)
  trans : ∀ k, k ≤ Fintype.card ι * 2 → Transverse g.f (time k)
  flip : ℕ → Bool

namespace Samples
variable (s : Samples g)

def sides (ε : ℝ) (k : ℕ) (b : Bool) : Pt :=
  let j := if k ≤ Fintype.card ι * 2 then k else 0
  marker (g.f (s.time j)) ε (b ^^ s.flip j)

theorem padding (ε : ℝ) (k : ℕ) (h : Fintype.card ι * 2 < k) :
    s.sides ε k = s.sides ε 0 := by
  funext b
  simp [sides,not_le.mpr h]

def reverse {f : ℝ → Pt} {u : Bool → Pt} (c : Cut f u) : Cut f (fun b => u (!b)) where
  a := c.a
  b := c.b
  ha := c.ha
  hb := c.hb
  hab := c.hab
  level := c.level.symm
  straddle := by simp only [Bool.not_true,← c.level]; exact c.straddle
  between := c.between.symm
  outside x hx h e := by
    rw [min_comm,max_comm]
    exact c.outside x hx h (e.trans c.level.symm)

theorem small (k : ℕ) (hk : k ≤ Fintype.card ι * 2) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ c : Cut g.f (s.sides ε k),
      (∀ j, j < k → g.time j ≤ c.a) ∧
      (∀ j, k ≤ j → j < Fintype.card ι * 2 → c.b ≤ g.time j) := by
  let l := if k = 0 then 0 else max 0 (g.time (k-1))
  let r := if k < Fintype.card ι * 2 then min 1 (g.time k) else 1
  obtain ⟨p,q⟩ := s.inside k hk
  have hl : 0 ≤ l := by unfold l; split; exact le_rfl; exact le_max_left _ _
  have hr : r ≤ 1 := by unfold r; split; exact min_le_left _ _; exact le_rfl
  have hl' : l < s.time k := by
    unfold l
    split
    · exact p
    exact max_lt p (s.after k hk _ (by omega))
  have hr' : s.time k < r := by
    unfold r
    split
    · exact lt_min q (s.before k hk k le_rfl (by assumption))
    exact q
  have le (j : ℕ) (h : j < k) : g.time j ≤ l := by
    rw [show l = max 0 (g.time (k-1)) from ite_eq_right (by omega : k ≠ 0)]
    apply le_max_of_le_right
    rcases (show j ≤ k-1 by omega).eq_or_lt with e|e
    · rw [e]
    exact (g.increasing j _ e (by omega)).le
  have ge (j : ℕ) (h : k ≤ j) (hj : j < Fintype.card ι * 2) : r ≤ g.time j := by
    rw [show r = min 1 (g.time k) from ite_eq_left (lt_of_le_of_lt h hj)]
    apply min_le_of_right_le
    rcases h.eq_or_lt with e|e
    · rw [e]
    exact (g.increasing _ _ e hj).le
  obtain ⟨δ,hδ,cut⟩ := small_cut g.continuous (s.solo k hk) (s.trans k hk) hl hr hl' hr'
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  obtain ⟨c,a,_,_,b⟩ := cut ε hε
  have left (j : ℕ) (h : j < k) := (le j h).trans a.le
  have right (j : ℕ) (h : k ≤ j) (hj : j < Fintype.card ι * 2) := b.le.trans (ge j h hj)
  cases flip : s.flip k
  · have e : s.sides ε k = marker (g.f (s.time k)) ε := by
      funext t
      simp [sides,hk,flip]
    rw [e]
    exact ⟨c,left,right⟩
  · have e : s.sides ε k = fun t => marker (g.f (s.time k)) ε (!t) := by
      funext t
      simp [sides,hk,flip]
    rw [e]
    exact ⟨reverse c,left,right⟩

structure Around (turn : ι → Bool) (ε : ℝ) : Prop where
  seam : ∀ b, Route g.f (s.sides ε (Fintype.card ι*2) b) (s.sides ε 0 b)
  nw : ∀ i, Route g.f (s.sides ε (g.visits.left i) (turn i))
      (s.sides ε (g.visits.right i+1) (turn i))
  sw : ∀ i, Route g.f (s.sides ε (g.visits.left i) (!(turn i)))
      (s.sides ε (g.visits.right i) (turn i))
  ne : ∀ i, Route g.f (s.sides ε (g.visits.left i+1) (turn i))
      (s.sides ε (g.visits.right i+1) (!(turn i)))
  se : ∀ i, Route g.f (s.sides ε (g.visits.left i+1) (!(turn i)))
      (s.sides ε (g.visits.right i) (!(turn i)))

theorem atlas (turn : ι → Bool) (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, s.Around turn ε) :
    ∃ d : Atlas g, d.turn = turn := by
  have cut := (eventually_all_finite (finite_Iic (Fintype.card ι * 2))).mpr s.small
  obtain ⟨ε,ha,hc⟩ := (h.and cut).exists
  choose u hu using hc
  exact ⟨⟨s.sides ε,u,fun k hk => (hu k hk).1, fun k hk => (hu k hk).2,
    ha.seam,s.padding ε,turn,ha.nw,ha.sw,ha.ne,ha.se⟩,rfl⟩

end Samples
end Knot.Geometry
