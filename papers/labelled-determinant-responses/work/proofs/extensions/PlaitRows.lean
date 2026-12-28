module

public import Plait
@[expose] public section
noncomputable section
namespace Extremal
open Set Real

/-- Heights and slopes as functions of horizontal position. A and C
are traversed backwards, so both raw derivatives change sign. -/
structure Row where
  B : ℝ
  D : ℝ
  A : ℝ
  dB : ℝ
  dD : ℝ
  dA : ℝ

def ordinary (q : ℕ) (x : ℝ) : Row :=
  ⟨-3,wave q x,-wave q x,0,slope q x,-slope q x⟩

def bottom (q : ℕ) (u : ℝ) : Row :=
  let c := wave 1 u
  let d := slope 1 u
  if Even q then ⟨-2-c,1,-2+c,-d,0,d⟩ else ⟨-2-c,-2+c,1,-d,d,0⟩

def middle (q : ℕ) (u : ℝ) : Row :=
  let c := wave 1 u
  let d := slope 1 u
  if Even q then ⟨-c,c,-3,-d,d,0⟩ else ⟨-c,-3,c,-d,0,d⟩

def strips (q : ℕ) (x : ℝ) : Row :=
  if x ≤ 1 then ordinary q x else if x ≤ 2 then bottom q (x-1) else middle q (x-2)

theorem strips_bottom (q : ℕ) {x : ℝ} (h : x ∈ Icc (1:ℝ) 2) :
    strips q x = bottom q (x-1) := by
  rcases h.1.eq_or_lt with e | e
  · subst x
    by_cases u : Even q <;>
      norm_num [strips,ordinary,bottom,wave,slope,cos_nat_mul_pi,sin_nat_mul_pi,neg_one_pow_eq_ite,u]
  · simp [strips,not_le.mpr e,h.2]

theorem strips_middle (q : ℕ) {x : ℝ} (h : x ∈ Icc (2:ℝ) 3) :
    strips q x = middle q (x-2) := by
  rcases h.1.eq_or_lt with e | e
  · subst x
    by_cases u : Even q <;> norm_num [strips,bottom,middle,wave,slope,u]
  · simp [strips,not_le.mpr e,show ¬ x ≤ 1 by linarith]

theorem at_cell (q : ℕ) (j : ℕ) (hj : j < 16) (T u : ℝ)
    (h : T = j+u) (hu : 0 ≤ u) (hv : u ≤ 1) :
    eval q (T/16) = cell q j u := by
  rw [h]
  exact chart q hj ⟨hu,hv⟩

theorem rows (q : ℕ) (x : ℝ) (h : x ∈ Icc (0:ℝ) 3) :
    let r := strips q x
    eval q (x/16) = ((x,r.B),(1,r.dB)) ∧
    eval q ((7-x)/16) = ((x,3),(-1,0)) ∧
    eval q ((8+x)/16) = ((x,r.D),(1,r.dD)) ∧
    eval q ((15-x)/16) = ((x,r.A),(-1,-r.dA)) := by
  obtain ⟨a,b⟩ := h
  dsimp only
  by_cases hx : x ≤ 1
  · rw [at_cell q 0 (by decide) x x (by simp) a hx,
        at_cell q 6 (by decide) (7-x) (1-x) (by norm_num; ring) (by linarith) (by linarith),
        at_cell q 8 (by decide) (8+x) x (by norm_num) a hx,
        at_cell q 14 (by decide) (15-x) (1-x) (by norm_num; ring) (by linarith) (by linarith)]
    norm_num [strips,hx,ordinary,cell,arc]
  by_cases hn : x ≤ 2
  · rw [strips_bottom q ⟨by linarith,hn⟩,
        at_cell q 1 (by decide) x (x-1) (by norm_num) (by linarith) (by linarith),
        at_cell q 5 (by decide) (7-x) (2-x) (by norm_num; ring) (by linarith) (by linarith),
        at_cell q 9 (by decide) (8+x) (x-1) (by norm_num; ring) (by linarith) (by linarith),
        at_cell q 13 (by decide) (15-x) (2-x) (by norm_num; ring) (by linarith) (by linarith)]
    by_cases u : Even q <;>
      norm_num [bottom,cell,arc,u,sub_eq_add_neg,show (1:ℝ)+-(2 + -x)=x + -1 by ring]
    ring_nf
    simp
  rw [strips_middle q ⟨by linarith,b⟩,
      at_cell q 2 (by decide) x (x-2) (by norm_num) (by linarith) (by linarith),
      at_cell q 4 (by decide) (7-x) (3-x) (by norm_num; ring) (by linarith) (by linarith),
      at_cell q 10 (by decide) (8+x) (x-2) (by norm_num; ring) (by linarith) (by linarith),
      at_cell q 12 (by decide) (15-x) (3-x) (by norm_num; ring) (by linarith) (by linarith)]
  by_cases u : Even q <;>
    norm_num [middle,cell,arc,u,sub_eq_add_neg,show (1:ℝ)+-(3 + -x)=x + -2 by ring]
  ring_nf
  simp
end Extremal
end
