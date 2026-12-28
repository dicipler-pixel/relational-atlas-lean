module

public import Knot.FoxColor

@[expose] public section


/-! The Wirtinger arc immediately after a given underpass is labelled by
that crossing. The seam may be anywhere, even in an unused position.
The distinguished crossing r only witnesses that there is at least one arc. -/
noncomputable section
namespace Knot.Wir
open Conway FoxColor Finset

variable {ι : Type} (p : Visits ι) (v : ι → Bool) (r : ι)

def under (i : ι) := if v i then p.right i else p.left i
def over (i : ι) := if v i then p.left i else p.right i

theorem under_injective : Function.Injective (under p v) := by
  intro i j h
  exact congrArg Prod.fst (p.distinct (a₁ := (i,v i)) (a₂ := (j,v j)) h)

theorem apart_over (i j : ι) : under p v i ≠ over p v j := by
  by_cases e : i = j
  · subst j
    cases h : v i <;> simp [under,over,h,ne_of_lt (p.ordered i),ne_of_gt (p.ordered i)]
  obtain ⟨a,b,c,d⟩ := Arcs.apart p i j e
  unfold under over
  split_ifs <;> assumption

def Previous (k : ℕ) (i : ι) : Prop :=
  (under p v i < k ∧ ∀ j, under p v j < k → under p v j ≤ under p v i) ∨
  ((∀ j, k ≤ under p v j) ∧ ∀ j, under p v j ≤ under p v i)

theorem previous_unique {k : ℕ} {i j : ι} (a : Previous p v k i) (b : Previous p v k j) :
    i = j := by
  apply under_injective p v
  rcases a with a|a <;> rcases b with b|b
  · exact le_antisymm (b.2 i a.1) (a.2 j b.1)
  · exact (not_lt.mpr (b.1 i) a.1).elim
  · exact (not_lt.mpr (a.1 j) b.1).elim
  · exact le_antisymm (b.2 i) (a.2 j)

variable [Fintype ι]

include r in
theorem exists_previous (k : ℕ) : ∃ i, Previous p v k i := by
  by_cases h : ∃ j, under p v j < k
  · obtain ⟨j,hj⟩ := h
    let t := univ.filter (fun i => under p v i < k)
    have ht : t.Nonempty := ⟨j, by simp [t,hj]⟩
    obtain ⟨i,hi,e⟩ := exists_max_image t (under p v) ht
    exact ⟨i,.inl ⟨(mem_filter.mp hi).2,fun a ha => e a (by simp [t,ha])⟩⟩
  · obtain ⟨i,_,e⟩ := exists_max_image univ (under p v) ⟨r,mem_univ _⟩
    exact ⟨i,.inr ⟨fun j => le_of_not_gt (fun g => h ⟨j,g⟩),fun j => e j (mem_univ _)⟩⟩

def arc (k : ℕ) := (exists_previous p v r k).choose

theorem previous (k : ℕ) : Previous p v k (arc p v r k) :=
  (exists_previous p v r k).choose_spec

theorem arc_after (i : ι) : arc p v r (under p v i + 1) = i :=
  previous_unique p v (previous p v r _) (.inl ⟨Nat.lt_succ_self _,fun _ h => Nat.le_of_lt_succ h⟩)

theorem arc_step (k : ℕ) (h : ∀ i, under p v i ≠ k) :
    arc p v r k = arc p v r (k+1) := by
  apply previous_unique p v _ (previous p v r _)
  rcases previous p v r k with a|a
  · exact .inl ⟨Nat.lt_succ_of_lt a.1,fun j hj =>
      a.2 j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (h j))⟩
  · exact .inr ⟨fun j => Nat.succ_le_of_lt (lt_of_le_of_ne (a.1 j) (h j).symm),a.2⟩

theorem arc_close (k : ℕ) (h : Arcs.Past p k) : arc p v r k = arc p v r 0 := by
  have hu (i : ι) : under p v i < k := by
    unfold under
    split
    · exact h i
    · exact (p.ordered i).trans (h i)
  apply previous_unique p v (previous p v r _)
  rcases previous p v r 0 with a|a
  · exact (Nat.not_lt_zero _ a.1).elim
  exact .inl ⟨hu _, fun j _ => a.2 j⟩

variable {R : Type} [CommRing R]

structure Along (y : ℕ → R) : Prop where
  gap : ∀ k, Arcs.Gap p k → y k = y (k+1)
  close : ∀ k, Arcs.Past p k → y k = y 0
  same : ∀ i, y (over p v i) = y (over p v i + 1)

def Rule (y : ℕ → R) (i : ι) : Prop :=
  y (under p v i) + y (under p v i + 1) = y (over p v i) + y (over p v i)

omit [Fintype ι] in
theorem valid_iff (y : ℕ → R) : Valid p v y ↔ y 0 = 0 ∧ Along p v y ∧ ∀ i, Rule p v y i := by
  have step (i : ι) : localRule (v i) (y (p.left i)) (y (p.left i+1))
      (y (p.right i)) (y (p.right i+1)) ↔
      y (over p v i) = y (over p v i+1) ∧ Rule p v y i := by
    cases h : v i <;> simp [Rule,under,over,localRule,h]
  constructor
  · intro h
    exact ⟨h.zero,⟨h.gap,h.close,fun i => ((step i).mp (h.cross i)).1⟩,
      fun i => ((step i).mp (h.cross i)).2⟩
  · rintro ⟨h,a,b⟩
    exact ⟨h,a.gap,a.close,fun i => (step i).mpr ⟨a.same i,b i⟩⟩

omit [CommRing R] in
theorem along_arc (f : ι → R) : Along p v (fun k => f (arc p v r k)) where
  gap k h := congrArg f (arc_step p v r k (fun i => by
    unfold under
    split
    · exact (h i).2
    · exact (h i).1))
  close k h := congrArg f (arc_close p v r k h)
  same i := congrArg f (arc_step p v r _ (fun j => apart_over p v j i))

omit [Fintype ι] in
omit [CommRing R] in
theorem along_step {y : ℕ → R} (a : Along p v y) (k : ℕ) (h : ∀ i, under p v i ≠ k) :
    y k = y (k+1) := by
  by_cases g : Arcs.Gap p k
  · exact a.gap k g
  unfold Arcs.Gap at g
  push Not at g
  obtain ⟨i,e⟩ := g
  have t : p.left i = k ∨ p.right i = k := or_iff_not_imp_left.mpr e
  have u := h i
  have b : over p v i = k := by
    cases l : v i <;> simp [under,over,l] at u ⊢ <;> tauto
  rw [← b]
  exact a.same i

omit [Fintype ι] in
omit [CommRing R] in
theorem along_segment {y : ℕ → R} (a : Along p v y) (s k : ℕ) (h : s ≤ k)
    (e : ∀ i, under p v i < k → under p v i < s) : y s = y k := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    rw [ih (fun i hi => e i (Nat.lt_succ_of_lt hi))]
    apply along_step p v a
    intro i hi
    have b := e i (Nat.lt_succ_of_le hi.le)
    omega

omit [CommRing R] in
theorem along_recover {y : ℕ → R} (a : Along p v y) (k : ℕ) :
    y (under p v (arc p v r k) + 1) = y k := by
  rcases previous p v r k with b|b
  · exact along_segment p v a _ _ b.1 (fun i h => Nat.lt_succ_of_le (b.2 i h))
  let t := univ.sup p.right + 1
  have z (i : ι) : p.right i < t := Nat.lt_succ_of_le (le_sup (f := p.right) (mem_univ i))
  have hu (i : ι) : under p v i < t := by
    unfold under
    split
    · exact z i
    · exact (p.ordered i).trans (z i)
  rw [along_segment p v a _ t (hu _) (fun i _ => Nat.lt_succ_of_le (b.2 i)),a.close t z]
  exact along_segment p v a _ _ (Nat.zero_le _) (fun i hi => (not_lt.mpr (b.1 i) hi).elim)

end Knot.Wir
