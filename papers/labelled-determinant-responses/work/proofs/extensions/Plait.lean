module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! One trip round a four-strand plat. Raw time runs from 0 to 16.
A unit cell is a graph or a cap. The second component of a jet
is the velocity in raw time. The first and last jets agree. -/

namespace Extremal
noncomputable section
open Real Set Topology

abbrev XY := ℝ × ℝ
abbrev Jet := XY × XY

def wave (n : ℕ) (x : ℝ) := cos (n*π*x)
def slope (n : ℕ) (x : ℝ) := -(n*π) * sin (n*π*x)

def arc (x v a y w : ℝ) (n : ℕ) (rev : Bool) (u : ℝ) : Jet :=
  let z := if rev then 1-u else u
  ((x+v*u+a*u^2, y+w*wave n z),
    (v+2*a*u, w*slope n z * (if rev then -1 else 1)))

def cell (q : ℕ) : ℕ → ℝ → Jet
  | 0 => arc 0 1 0 (-3) 0 1 false
  | 1 => arc 1 1 0 (-2) (-1) 1 false
  | 2 => arc 2 1 0 0 (-1) 1 false
  | 3 => arc 3 1 (-1) 2 (-1) 1 false
  | 4 => arc 3 (-1) 0 3 0 1 false
  | 5 => arc 2 (-1) 0 3 0 1 false
  | 6 => arc 1 (-1) 0 3 0 1 false
  | 7 => arc 0 (-1) 1 2 1 1 false
  | 8 => arc 0 1 0 0 1 q false
  | 9 => if Even q then arc 1 1 0 1 0 1 false else arc 1 1 0 (-2) 1 1 false
  | 10 => if Even q then arc 2 1 0 0 1 1 false else arc 2 1 0 (-3) 0 1 false
  | 11 => arc 3 1 (-1) (-2) (if Even q then 1 else -1) 1 false
  | 12 => if Even q then arc 3 (-1) 0 (-3) 0 1 true else arc 3 (-1) 0 0 1 1 true
  | 13 => if Even q then arc 2 (-1) 0 (-2) 1 1 true else arc 2 (-1) 0 1 0 1 true
  | 14 => arc 1 (-1) 0 0 (-1) q true
  | _ => arc 0 (-1) 1 (-2) 1 1 false

theorem boundary (q : ℕ) {j : ℕ} (hj : j < 15) : cell q j 1 = cell q (j+1) 0 := by
  interval_cases j <;> norm_num [cell,arc,wave,slope,cos_nat_mul_pi,sin_nat_mul_pi,neg_one_pow_eq_ite]
  all_goals split <;> norm_num [arc,wave,slope, *]

theorem closed (q : ℕ) : cell q 15 1 = cell q 0 0 := by
  norm_num [cell,arc,wave,slope]

theorem arc_diff (x v a y w : ℝ) (n : ℕ) (rev : Bool) (u : ℝ) :
    HasDerivAt (fun t => (arc x v a y w n rev t).1) (arc x v a y w n rev u).2 u ∧
    Continuous (fun t => (arc x v a y w n rev t).2) := by
  have hu := hasDerivAt_id' u
  have hx : HasDerivAt (fun t => x+v*t+a*t^2) (v+2*a*u) u := by
    convert ((hu.const_mul v).const_add x).add ((hu.pow 2).const_mul a) using 1
    ring
  cases rev
  · have hy := (((hu.const_mul ((n:ℝ)*π)).cos).const_mul w).const_add y
    constructor
    · convert hx.prodMk hy using 1
      all_goals simp [arc,slope,wave]
      left; ring
    · simp only [arc,slope,Bool.false_eq_true,ite_false]
      fun_prop
  · have hy := ((((hu.const_sub 1).const_mul ((n:ℝ)*π)).cos).const_mul w).const_add y
    constructor
    · convert hx.prodMk hy using 1
      all_goals simp [arc,slope,wave]
      left; ring
    · simp only [arc,slope,ite_true]
      fun_prop

theorem cell_diff (q : ℕ) {j : ℕ} (hj : j < 16) (u : ℝ) :
    HasDerivAt (fun t => (cell q j t).1) (cell q j u).2 u ∧
    Continuous (fun t => (cell q j t).2) := by
  interval_cases j <;> simp only [cell] <;> (try split) <;> exact arc_diff ..

theorem regular (q : ℕ) {j : ℕ} (hj : j < 16) (u : ℝ) : (cell q j u).2 ≠ 0 := by
  intro h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  interval_cases j <;> simp only [cell] at x y
  all_goals try split at x
  all_goals norm_num [arc] at x
  all_goals
    have hu : u = 1/2 := by linarith
    norm_num [arc,slope,hu,show π*(1/2)=π/2 by ring,Real.pi_ne_zero] at y
  all_goals (split at y <;> exact Real.pi_ne_zero (by linarith))

def eval (q : ℕ) (t : ℝ) : Jet :=
  let s := 16 * Int.fract t
  cell q ⌊s⌋₊ (s - ⌊s⌋₊)

def f (q : ℕ) (t : ℝ) := (eval q t).1

theorem periodic (q : ℕ) : Function.Periodic (f q) 1 := by
  intro t
  simp [f,eval,Int.fract_add_one]

theorem chart (q : ℕ) {j : ℕ} (hj : j < 16) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    eval q ((j + u)/16) = cell q j u := by
  obtain ⟨a,b⟩ := hu
  have hj' : (j:ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ hj
  by_cases h : (j:ℝ) + u = 16
  · have ej : j = 15 := by exact_mod_cast (show (j:ℝ) = 15 by linarith)
    subst j
    norm_num at h
    have eu : u = 1 := by linarith
    rw [eu,closed]
    norm_num [eval]
  have hi : (j:ℝ) + u < 16 := lt_of_le_of_ne (by linarith) h
  unfold eval
  rw [Int.fract_eq_self.mpr ⟨by positivity,by linarith⟩,show 16*((j+u)/16)=j+u by ring]
  rcases b.eq_or_lt with e | e
  · rw [e]
    have hj1 : j < 15 := by exact_mod_cast (show (j:ℝ)<15 by linarith)
    have eq : ⌊(j:ℝ)+1⌋₊ = j+1 := (Nat.floor_eq_iff (by positivity)).mpr (by push_cast; constructor <;> linarith)
    simp only [eq,Nat.cast_add,Nat.cast_one,sub_self,boundary q hj1]
  · have eq : ⌊(j:ℝ)+u⌋₊ = j := (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith,by linarith⟩
    simp [eq]

end
end Extremal
