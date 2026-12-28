module

public import Knot.WirArcs

@[expose] public section


/-! Each crossing contributes two jumps of a checkerboard-signed color.
The total telescopes. Opposite shades at the two visits imply that either
jump sum is zero exactly when the Fox equation holds, so *any* one row
may be omitted. The proof also works in characteristic two. -/
noncomputable section
namespace Knot.Wir
open Conway FoxColor Finset

variable {ι : Type} [Fintype ι] (p : Visits ι) (v : ι → Bool)
variable {R : Type} [CommRing R]

def jump (z : ℕ → R) (k : ℕ) := z (k+1) - z k

def partialSum (z : ℕ → R) (k : ℕ) :=
  ∑ i, ((if p.left i < k then jump z (p.left i) else 0) +
    (if p.right i < k then jump z (p.right i) else 0))

theorem total_before (z : ℕ → R) (gap : ∀ k, Arcs.Gap p k → z k = z (k+1)) (k : ℕ) :
    partialSum p z k = z k - z 0 := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    have h (a : ℕ) :
        (if a < k+1 then jump z a else 0) - (if a < k then jump z a else 0) =
        if a = k then jump z k else 0 := by
      rcases lt_trichotomy a k with t|t|t
      · simp [t, t.ne, Nat.lt_succ_of_lt t]
      · simp [t]
      · simp [t.ne',not_lt.mpr t.le,not_lt.mpr (show k+1 ≤ a from t)]
    suffices partialSum p z (k+1) - partialSum p z k = (z (k+1) - z 0) - partialSum p z k from sub_left_inj.mp this
    conv_rhs => rw [ih]
    rw [sub_sub_sub_cancel_right]
    simp only [partialSum,← sum_sub_distrib,add_sub_add_comm,h]
    by_cases g : Arcs.Gap p k
    · symm
      rw [← gap k g,sub_self]
      exact (sum_eq_zero fun i _ => by simp [(g i).1,(g i).2]).symm
    unfold Arcs.Gap at g
    push Not at g
    obtain ⟨i,e⟩ := g
    have hit : p.left i = k ∨ p.right i = k := or_iff_not_imp_left.mpr e
    rw [sum_eq_single i]
    · rcases hit with rfl|rfl
      · simp [jump,ne_of_gt (p.ordered i)]
      · simp [jump,ne_of_lt (p.ordered i)]
    · intro j _ hj
      obtain ⟨a,b,c,d⟩ := Arcs.apart p j i hj
      rcases hit with rfl|rfl
      · simp [a,c]
      · simp [b,d]
    · simp

theorem total (z : ℕ → R) (gap : ∀ k, Arcs.Gap p k → z k = z (k+1))
    (close : ∀ k, Arcs.Past p k → z k = z 0) :
    ∑ i, (jump z (p.left i) + jump z (p.right i)) = 0 := by
  let k := univ.sup p.right + 1
  have h (i : ι) : p.right i < k := Nat.lt_succ_of_le (le_sup (f := p.right) (mem_univ i))
  have l (i : ι) := (p.ordered i).trans (h i)
  have e := total_before p z gap k
  rw [close k h,sub_self] at e
  simpa only [partialSum,h,l,ite_true] using e

def twist (y : ℕ → R) (k : ℕ) :=
  if Regions.shade p k = 0 then y k else -y k

theorem total_twist {y : ℕ → R} (a : Along p v y) :
    ∑ i, (jump (twist p y) (p.left i) + jump (twist p y) (p.right i)) = 0 := by
  apply total
  · intro k h
    unfold twist Regions.shade
    rw [Arcs.step_gap p 0 1 k h,a.gap k h]
  · intro k h
    unfold twist Regions.shade
    rw [Arcs.paint_past p 0 1 k h,a.close k h]

variable (g : Drawing ι)

theorem twist_zero {y : ℕ → R} (a : Along g.visits v y) (i : ι) :
    jump (twist g.visits y) (g.visits.left i) + jump (twist g.visits y) (g.visits.right i)
      = 0 ↔ Rule g.visits v y i := by
  have b := a.same i
  have o := Regions.opposite_shade g.visits (g.smooth g.shade) g.euler i
  have bin : ∀ z : Count.F, z = 0 ∨ z = 1 := by decide
  have two : (1:Count.F) + 1 = 0 := by decide
  have rot (l l' r r' : R) : -l' - l + (r' - -r) = 0 ↔ l + l' = r + r' := by
    rw [← sub_eq_zero (a := l + l')]
    have e : -l' - l + (r' - -r) = -(l + l' - (r + r')) := by abel
    rw [e,neg_eq_zero]
  have rev (l l' r r' : R) : l' - -l + (-r' - r) = 0 ↔ l + l' = r + r' := by
    have e : l' - -l + (-r' - r) = l + l' - (r + r') := by abel
    rw [e,sub_eq_zero]
  unfold jump twist
  rw [Regions.shade_left,Regions.shade_right,o]
  have both : y (g.visits.left i) + y (g.visits.left i+1) =
      y (g.visits.right i) + y (g.visits.right i+1) ↔ Rule g.visits v y i := by
    cases h : v i <;> simp [over,under,h,Rule] at b ⊢
    · rw [← b]
    · rw [← b,eq_comm]
  rcases bin (Regions.shade g.visits (g.visits.left i)) with e|e
  · simpa only [e,zero_add,two,one_ne_zero,ite_false,ite_true,rot] using both
  · simpa only [e,zero_add,two,one_ne_zero,ite_false,ite_true,rev] using both

theorem restore (r : ι) {y : ℕ → R} (a : Along g.visits v y)
    (keep : ∀ i, i ≠ r → Rule g.visits v y i) :
    ∀ i, Rule g.visits v y i := by
  intro i
  by_cases h : i = r
  · subst i
    apply (twist_zero v g a r).mp
    have e := total_twist g.visits v a
    rw [sum_eq_single r] at e
    · exact e
    · exact fun j _ hj => (twist_zero v g a j).mpr (keep j hj)
    · simp
  exact keep i h

end Knot.Wir
