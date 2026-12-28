module

public import Move.FFrame

@[expose] public section


/-! Local Reidemeister disks. Each strand in the disk occupies two consecutive
visit positions, reserved as gaps when the strand does not cross anything.
The two positions can be traversed backwards, independently per strand.
A reversed under-strand reverses the action tag. The overpass just carries
a constant color, so its traversal direction is immaterial to the local rule.
Exterior rows cannot touch an interior color. -/

noncomputable section
namespace Knot.Reid
variable {I T C : Type} {flip : T → T}

abbrev Port (I : Type) := I × Bool
abbrev Panel (I T : Type) := Set (Port I × Port I × T)

structure Frame (I : Type) where
  start : I → ℕ
  rev : I → Bool
  apart : ∀ i j, i ≠ j → start i + 1 < start j ∨ start j + 1 < start i

namespace Frame

variable (s : Frame I)
def center (i : I) : ℕ := s.start i + 1
def slot (p : Port I) : ℕ := if s.rev p.1 = p.2 then s.start p.1 else s.center p.1
def entry (y : ℕ → C) (i : I) := y (if s.rev i then s.start i + 2 else s.start i)
def inner (y : ℕ → C) (i : I) := y (s.center i)
def exit (y : ℕ → C) (i : I) := y (if s.rev i then s.start i else s.start i + 2)

def row (flip : T → T) (q : Port I × Port I × T) : ℕ × ℕ × T :=
  (s.slot q.1, s.slot q.2.1, if s.rev q.2.1.1 then flip q.2.2 else q.2.2)

def splice (flip : T → T) (E : Net T) (P : Panel I T) : Net T :=
  E ∪ (s.row flip '' P)

def Away (k : ℕ) : Prop := ∀ i, s.center i ≠ k

def Clear (E : Net T) : Prop :=
  ∀ o u t, (o,u,t) ∈ E → s.Away o ∧ s.Away (o+1) ∧ s.Away u ∧ s.Away (u+1)

def fill (y : ℕ → C) (m : I → C) : ℕ → C := Function.extend s.center m y

theorem injective : Function.Injective s.center := by
  intro i j h
  by_contra ne
  have k := s.apart i j ne
  unfold center at h
  omega

theorem away_start (i) : s.Away (s.start i) := by
  intro j
  unfold center
  by_cases e : i = j
  · subst j; omega
  have k := s.apart i j e
  omega

theorem away_end (i) : s.Away (s.start i + 2) := by
  intro j
  unfold center
  by_cases e : i = j
  · subst j; omega
  have k := s.apart i j e
  omega

theorem unchanged (y : ℕ → C) (v : I → C) (k : ℕ) (h : s.Away k) :
    s.fill y v k = y k :=
  Function.extend_apply' _ _ _ (not_exists.mpr h)

theorem first (y : ℕ → C) (v : I → C) : s.entry (s.fill y v) = s.entry y := by
  funext i
  apply s.unchanged
  split
  · exact s.away_end i
  · exact s.away_start i

theorem middle (y : ℕ → C) (v : I → C) : s.inner (s.fill y v) = v :=
  funext (s.injective.extend_apply v y)

theorem last (y : ℕ → C) (v : I → C) : s.exit (s.fill y v) = s.exit y := by
  funext i
  apply s.unchanged
  split
  · exact s.away_start i
  · exact s.away_end i

theorem reset (y : ℕ → C) (v : I → C) :
    s.fill (s.fill y v) (s.inner y) = y := by
  funext k
  by_cases h : s.Away k
  · rw [s.unchanged _ _ k h,s.unchanged _ _ k h]
  unfold Away at h
  obtain ⟨i,rfl⟩ := not_forall.mp h |>.imp (fun i => not_not.mp)
  exact s.injective.extend_apply _ _ i

variable [Fintype I]
theorem exterior {E : Net T} (hE : s.Clear E) (A : Action T C flip)
    (z : C) {y : ℕ → C} (h : A.Good z E y) (v : I → C) :
    A.Good z E (s.fill y v) := by
  constructor
  · exact (s.unchanged y v 0 (fun i => Nat.succ_ne_zero (s.start i))).trans h.pin
  · obtain ⟨N,e⟩ := h.tail
    refine ⟨max N (Finset.univ.sup s.center + 1),fun k hk => ?_⟩
    obtain ⟨n,b⟩ := max_le_iff.mp hk
    have w (i) := Finset.le_sup (f:=s.center) (Finset.mem_univ i)
    exact (s.unchanged y v k (fun i => ne_of_lt (lt_of_le_of_lt (w i) b))).trans (e k n)
  · intro o u t hr
    obtain ⟨a,b,c,d⟩ := hE o u t hr
    rw [s.unchanged _ _ o a,s.unchanged _ _ _ b,
        s.unchanged _ _ u c,s.unchanged _ _ _ d]
    exact h.rows o u t hr

end Frame

namespace Action

variable (A : Action T C flip)

def pre (x m : I → C) (p : Port I) := if p.2 then m p.1 else x p.1
def post (m z : I → C) (p : Port I) := if p.2 then z p.1 else m p.1

def At (x m z : I → C) (q : Port I × Port I × T) : Prop :=
  pre x m q.1 = post m z q.1 ∧ post m z q.2.1 = A.act q.2.2 (pre x m q.1) (pre x m q.2.1)

def Inside (P : Panel I T) (x m z : I → C) := ∀ q ∈ P, A.At x m z q

theorem turn (y : ℕ → C) (s : Frame I) (o u : Port I) (t : T) :
    (y (s.slot o) = y (s.slot o+1) ∧
      y (s.slot u+1) = A.act (if s.rev u.1 then flip t else t) (y (s.slot o)) (y (s.slot u))) ↔
      A.At (s.entry y) (s.inner y) (s.exit y) (o,u,t) := by
  rcases o with ⟨i,d⟩
  rcases u with ⟨j,f⟩
  have over : y (s.slot (i,d)) = y (s.slot (i,d) + 1) ↔
      pre (s.entry y) (s.inner y) (i,d) = post (s.inner y) (s.exit y) (i,d) := by
    cases a : s.rev i <;> cases d <;>
      simp [Frame.entry,Frame.inner,Frame.exit,Frame.slot,Frame.center,a,pre,post,eq_comm]
  have head (h : y (s.slot (i,d)) = y (s.slot (i,d)+1)) :
      pre (s.entry y) (s.inner y) (i,d) = y (s.slot (i,d)) := by
    cases a : s.rev i <;> cases d <;>
      simp [Frame.entry,Frame.inner,Frame.slot,Frame.center,a,pre] at * <;> exact h.symm
  have back (b a c : C) : c = A.act (flip t) b a ↔ a = A.act t b c := by
    constructor
    · rintro rfl; exact (A.undo' ..).symm
    · rintro rfl; exact (A.undo ..).symm
  unfold At
  refine and_congr_left' over |>.trans ?_
  apply and_congr_right
  intro e
  change _ ↔ _ = A.act t (pre (s.entry y) (s.inner y) (i,d)) _
  rw [head (over.mpr e)]
  cases a : s.rev j <;> cases f <;>
    simp [Frame.entry,Frame.inner,Frame.exit,Frame.slot,Frame.center,a,pre,post,back]

theorem good_splice (s : Frame I) (E : Net T) (P : Panel I T) (z : C) (y : ℕ → C) :
    A.Good z (s.splice flip E P) y ↔
      A.Good z E y ∧ A.Inside P (s.entry y) (s.inner y) (s.exit y) := by
  constructor
  · intro h
    refine ⟨⟨h.pin,h.tail,fun o u t w => h.rows o u t (.inl w)⟩,?_⟩
    rintro ⟨o,u,t⟩ w
    exact (A.turn y s o u t).mp (h.rows _ _ _ (.inr ⟨_,w,rfl⟩))
  · rintro ⟨h,k⟩
    refine ⟨h.pin,h.tail,?_⟩
    rintro o u t (h'|⟨⟨a,b,c⟩,h',e⟩)
    · exact h.rows _ _ _ h'
    cases e
    exact (A.turn y s a b c).mpr (k _ h')

end Action
end Knot.Reid
