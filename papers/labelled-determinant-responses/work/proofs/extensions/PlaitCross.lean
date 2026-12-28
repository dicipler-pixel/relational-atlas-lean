module
public import PlaitRoots
public import PlaitSmooth
@[expose] public section
noncomputable section
namespace Extremal
open Set Real Knot.FamilyConway

/-- The sign of the ordered pair of planar velocities, before any
over/under assignment. This convention counts the ordinary strand from zero. -/
def desired {q : ℕ} : Site q → Prop
  | none => Even q
  | some none => ¬ Even q
  | some (some i) => ¬ Even i.val

theorem bottom_only {q : ℕ} {x y s t : ℝ} (hx : x ∈ Icc (1:ℝ) 2)
    (hs : On (bottom q (x-1)) x y s) (ht : On (bottom q (x-1)) x y t) (hlt : s < t) :
    times (q:=q) none = (s/16,t/16) := by
  obtain ⟨l,u⟩ := wave_bounds 1 (x-1)
  obtain ⟨hx1,hx2⟩ := hx
  have o := crossing_options ⟨by linarith,by linarith⟩ hs ht hlt
    (by unfold bottom; dsimp only; split <;> dsimp only <;> linarith)
    (by unfold bottom; dsimp only; split <;> dsimp only <;> linarith)
    (by unfold bottom; dsimp only; split <;> dsimp only <;> linarith)
  by_cases he : Even q <;> simp only [bottom,he,ite_true,ite_false] at o <;>
    rcases o with ⟨i,j,e⟩ | ⟨i,j,e⟩ | ⟨i,j,e⟩ <;> try linarith
  all_goals
    have w := wave_one (x:=x-1) ⟨by linarith,by linarith⟩ (by linarith)
    simp only [times,he,ite_true,ite_false,Prod.mk.injEq]
    constructor <;> linarith

theorem middle_only {q : ℕ} {x y s t : ℝ} (hx : x ∈ Icc (2:ℝ) 3)
    (hs : On (middle q (x-2)) x y s) (ht : On (middle q (x-2)) x y t) (hlt : s < t) :
    times (q:=q) (some none) = (s/16,t/16) := by
  obtain ⟨l,u⟩ := wave_bounds 1 (x-2)
  obtain ⟨hx1,hx2⟩ := hx
  have o := crossing_options ⟨by linarith,by linarith⟩ hs ht hlt
    (by unfold middle; dsimp only; split <;> dsimp only <;> linarith)
    (by unfold middle; dsimp only; split <;> dsimp only <;> linarith)
    (by unfold middle; dsimp only; split <;> dsimp only <;> linarith)
  by_cases he : Even q <;> simp only [middle,he,ite_true,ite_false] at o <;>
    rcases o with ⟨i,j,e⟩ | ⟨i,j,e⟩ | ⟨i,j,e⟩ <;> try linarith
  all_goals
    have w := wave_one (x:=x-2) ⟨by linarith,by linarith⟩ (by linarith)
    simp only [times,he,ite_true,ite_false,Prod.mk.injEq]
    constructor <;> linarith

theorem collisions {q : ℕ} (hq : 0 < q) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b < 1) (eq : f q a = f q b) : ∃ i : Site q, times i = (a,b) := by
  have h := visible q (16*a) (by linarith) (by linarith)
  have k := visible q (16*b) (by linarith) (by linarith)
  rw [show 16*a/16 = a by ring,eq] at h
  rw [show 16*b/16 = b by ring] at k
  obtain ⟨hx,hs,ht⟩ := shared h k (by linarith)
  generalize (f q b).1 = x at hx hs ht
  generalize (f q b).2 = y at hs ht
  by_cases h1 : x ≤ 1
  · rw [strips,ite_eq_left h1] at hs ht
    obtain ⟨i,j,e⟩ := ordinary_only hx hs ht (by linarith)
    obtain ⟨m,w⟩ := roots hq ⟨hx.1,h1⟩ e
    refine ⟨some (some m),?_⟩
    simp only [times,w,Prod.mk.injEq]
    constructor <;> linarith
  by_cases h2 : x ≤ 2
  · have h3 : x ∈ Icc (1:ℝ) 2 := ⟨by linarith,h2⟩
    rw [strips_bottom q h3] at hs ht
    refine ⟨none,?_⟩
    simpa only [show 16*a/16 = a by ring,show 16*b/16 = b by ring] using
      bottom_only h3 hs ht (by linarith)
  have h3 : x ∈ Icc (2:ℝ) 3 := ⟨by linarith,hx.2⟩
  rw [strips_middle q h3] at hs ht
  refine ⟨some none,?_⟩
  simpa only [show 16*a/16 = a by ring,show 16*b/16 = b by ring] using
    middle_only h3 hs ht (by linarith)

/-- Raw ordered determinant is exactly 2π times this factor. -/
def factor {q : ℕ} : Site q → ℝ
  | none => if Even q then 1 else -1
  | some none => if Even q then -1 else 1
  | some (some i) => if Even i.val then -(q:ℝ) else (q:ℝ)

def area (a b : XY) := a.1*b.2 - a.2*b.1

theorem visit_jet {q : ℕ} (hq : 0 < q) (i : Site q) :
    let a := eval q (times i).1
    let b := eval q (times i).2
    a.1 = b.1 ∧ area a.2 b.2 = 2*π*factor i := by
  rcases i with (_|(_|i))
  · obtain ⟨B,_,D,A⟩ := rows q (3/2) (by norm_num)
    rw [strips_bottom q (by norm_num)] at B D A
    by_cases he : Even q
    · simp only [times,he,ite_true,B,show (27:ℝ)/2/16 = (15-3/2)/16 by ring,A]
      norm_num [bottom,he,area,factor,wave,slope,show π*(1/2) = π/2 by ring]
      ring
    · simp only [times,he,ite_false,B,show (19:ℝ)/2/16 = (8+3/2)/16 by ring,D]
      norm_num [bottom,he,area,factor,wave,slope,show π*(1/2) = π/2 by ring]
      ring
  · obtain ⟨B,_,D,A⟩ := rows q (5/2) (by norm_num)
    rw [strips_middle q (by norm_num)] at B D A
    by_cases he : Even q
    · simp only [times,he,ite_true,B,show (21:ℝ)/2/16 = (8+5/2)/16 by ring,D]
      norm_num [middle,he,area,factor,wave,slope,show π*(1/2) = π/2 by ring]
      ring
    · simp only [times,he,ite_false,B,show (25:ℝ)/2/16 = (15-5/2)/16 by ring,A]
      norm_num [middle,he,area,factor,wave,slope,show π*(1/2) = π/2 by ring]
      ring
  · obtain ⟨hx,hc,hd⟩ := root_jet hq i
    obtain ⟨_,_,D,A⟩ := rows q (root i) ⟨hx.1,by linarith [hx.2]⟩
    by_cases he : Even i.val <;>
      simp [times,D,A,strips,hx.2,ordinary,hc,hd,area,factor,he] <;> ring

theorem paired {q : ℕ} (hq : 0 < q) (i : Site q) :
    f q (times i).1 = f q (times i).2 := (visit_jet hq i).1

theorem det_eq {q : ℕ} (hq : 0 < q) (i : Site q) :
    area (deriv (f q) (times i).1) (deriv (f q) (times i).2) = 512*π*factor i := by
  rw [(derivative q _).1.deriv,(derivative q _).1.deriv]
  have d := (visit_jet hq i).2
  simp only [area,speed, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at d ⊢
  linarith

theorem sign {q : ℕ} (hq : 0 < q) (i : Site q) :
    let a := deriv (f q) (times i).1
    let b := deriv (f q) (times i).2
    let D := a.1*b.2-a.2*b.1
    D ≠ 0 ∧ (0 < D ↔ desired i) := by
  change area _ _ ≠ 0 ∧ (0 < area _ _ ↔ desired i)
  rw [det_eq hq i]
  have hpos : 0 < π * q := by positivity
  rcases i with (_|(_|i))
  · by_cases he : Even q <;> simp [desired,factor,he,pi_ne_zero] <;> linarith [pi_pos]
  · by_cases he : Even q <;> simp [desired,factor,he,pi_ne_zero] <;> linarith [pi_pos]
  · by_cases he : Even i.val <;> simp [desired,factor,he,pi_ne_zero,hq.ne'] <;> linarith

end Extremal
end
