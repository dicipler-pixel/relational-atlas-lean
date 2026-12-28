module
public import PlaitTimes
public import Knot.Classical
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace Extremal
open Knot.Geometry Knot.FamilyConway Set
variable {q : ℕ}
theorem root_bounds (i : Fin q) : 0 < root i ∧ root i < 1 := by
  have h : (i.val : ℝ) + 1 ≤ q := by exact_mod_cast i.isLt
  have hi : 0 < (q : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
  unfold root
  exact ⟨div_pos (by positivity) hi, (div_lt_one hi).2 (by linarith)⟩
theorem root_inc (i j : Fin q) (h : i.val < j.val) : root i < root j :=
  div_lt_div_of_pos_right (add_lt_add_left (by exact_mod_cast h) _) (by exact_mod_cast i.pos)
def slot (x : Site q × Bool) : ℕ := if x.2 then right x.1 else left x.1
def stamp (x : Site q × Bool) : ℝ := if x.2 then (times x.1).2 else (times x.1).1
theorem bounds (i : Site q) :
    0 < (times i).1 ∧ (times i).1 < (times i).2 ∧ (times i).2 < 1 := by
  rcases i with (_|(_|i))
  · by_cases h : Even q <;> norm_num [times,h]
  · by_cases h : Even q <;> norm_num [times,h]
  · obtain ⟨lo,hi⟩ := root_bounds i
    simp only [times]
    constructor <;> [linarith; constructor <;> linarith]

set_option maxHeartbeats 1400000 in
theorem chronological (x y : Site q × Bool) (h : slot x < slot y) : stamp x < stamp y := by
  have par : (q : ZMod 2) = 1 ↔ ¬ Even q :=
    ZMod.natCast_eq_one_iff_odd.trans Nat.not_even_iff_odd.symm
  let good : Site q → Prop
    | some (some i) => 0 < root i ∧ root i < 1
    | _ => True
  have unit (z : Site q) : good z := by
    rcases z with (_|(_|i))
    · trivial
    · trivial
    · exact root_bounds i
  have hx := unit x.1
  have hy := unit y.1
  rcases x with ⟨(_|(_|i)),(_|_)⟩ <;> rcases y with ⟨(_|(_|j)),(_|_)⟩
  all_goals by_cases e : Even q <;> simp [slot,left,right,stamp,times,par,e] at h ⊢
  all_goals try omega
  all_goals simp only [good] at hx hy
  all_goals try linarith
  all_goals first | linarith [root_inc i j (by omega)] | linarith [root_inc j i (by omega)]

theorem stamp_inj : Function.Injective (@stamp q) := by
  intro x y h
  rcases lt_trichotomy (slot x) (slot y) with l|e|g
  · exact ((chronological x y l).ne h).elim
  · exact distinct q e
  · exact ((chronological y x g).ne h.symm).elim

def Covers (q : ℕ) (f : ℝ → ℝ × ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b < 1 → f a = f b → ∃ i : Site q, times i = (a,b)


def package (q : ℕ) (f : ℝ → ℝ × ℝ)
    (per : Function.Periodic f 1) (sm : ContDiff ℝ 1 f) (reg : ∀ t, deriv f t ≠ 0)
    (cover : Covers q f)
    (tr : ∀ i : Site q, cross (deriv f (times i).1) (deriv f (times i).2) ≠ 0) :
    ClassicalProjection where
  f := f
  period := per
  smooth := sm
  regular := reg
  seam := by
    intro t ht e
    obtain ⟨i,hi⟩ := cover _ _ le_rfl ht.1 ht.2 e.symm
    exact (bounds i).1.ne (congrArg Prod.fst hi).symm
  double := by
    have matchPair (a b : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
        (n : a ≠ b) (e : f a = f b) :
        ∃ x : Site q × Bool, stamp x = a ∧ stamp (x.1,!x.2) = b := by
      rcases lt_or_gt_of_ne n with l|l
      · obtain ⟨i,h⟩ := cover _ _ ha.1.le l hb.2 e
        exact ⟨(i,false), congrArg Prod.fst h, congrArg Prod.snd h⟩
      · obtain ⟨i,h⟩ := cover _ _ hb.1.le l ha.2 e.symm
        exact ⟨(i,true), congrArg Prod.snd h, congrArg Prod.fst h⟩
    intro a ha b hb c hc n m e d
    obtain ⟨x,hx,ux⟩ := matchPair a b ha hb n e
    obtain ⟨y,hy,uy⟩ := matchPair a c ha hc m d
    obtain rfl := stamp_inj (hx.trans hy.symm)
    exact ux.symm.trans uy
  transverse := by
    rintro ⟨a,b⟩ ⟨ha,l,hb,e⟩
    obtain ⟨i,h⟩ := cover a b ha.le l hb e
    rw [← h]
    exact tr i

theorem event_labels (C : ClassicalProjection) (cover : Covers q C.f)
    (pair : ∀ i : Site q, C.f (times i).1 = C.f (times i).2) :
    ∃ e : C.Site ≃ Site q, ∀ i : C.Site, i.val = times (e i) := by
  let g : Site q → C.Site := fun i =>
    ⟨times i,(bounds i).1,(bounds i).2.1,(bounds i).2.2,pair i⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j h
      have e : times i = times j := congrArg Subtype.val h
      exact congrArg Prod.fst (stamp_inj (a₁:=(i,false)) (a₂:=(j,false)) (congrArg Prod.fst e))
    · rintro ⟨⟨a,b⟩,ha,l,hb,e⟩
      obtain ⟨i,h⟩ := cover a b ha.le l hb e
      exact ⟨i,Subtype.ext h⟩
  let e := Equiv.ofBijective g bij
  exact ⟨e.symm,fun i => congrArg Subtype.val (e.apply_symm_apply i).symm⟩
