module

public import Knot.FoxColor

@[expose] public section


/-! Dehn splitting over a finite commutative ring, including even moduli.
The sums on consecutive arcs give coordinates on pairs of pinned potentials. -/
noncomputable section
namespace Knot.Dehn
open Conway Arcs Plane FoxColor
open scoped Plane
variable {ι : Type} (p : Visits ι) (d : ι → Bool) {R : Type} [CommRing R]

abbrev Pot (R : Type) := Row p d → R
def dual (d : ι → Bool) : ι → Bool := fun i => !d i

def value (x : Pot p d R) (v : Component p d) : R :=
  if h : v ≠ vertex p d 0 then x ⟨v,h⟩ else 0

def arc (x : Pot p d R) (k : ℕ) := value p d x (vertex p d k)
def jump (x : Pot p d R) (i : ι) := arc p d x (p.left i+1) - arc p d x (p.left i)

theorem arc_zero (x : Pot p d R) : arc p d x 0 = 0 := by simp [arc,value]

theorem arc_inj : Function.Injective (arc p d (R:=R)) := by
  intro x y he
  funext v
  have h : ∀ z, value p d x z = value p d y z := fun z =>
    Quotient.inductionOn z (fun k => congrFun he k)
  simpa [value,v.property] using h v.val

theorem linked (x : Pot p d R) {k l} (h : Arcs.Link p d k l) :
    arc p d x k = arc p d x l :=
  congrArg (value p d x) (Quotient.sound (Relation.EqvGen.rel _ _ h) : vertex p d k = vertex p d l)

theorem pair_arc (x : Pot p d R) (i : ι) :
    arc p d x (p.right i) = (if d i then arc p d x (p.left i) else arc p d x (p.left i+1)) ∧
    arc p d x (p.right i+1) = (if d i then arc p d x (p.left i+1) else arc p d x (p.left i)) := by
  have a := linked p d x (.first i)
  have b := linked p d x (.second i)
  cases e : d i <;> simp [e] at a b ⊢ <;> exact ⟨by symm; assumption, by symm; assumption⟩

theorem visit_or_gap (k : ℕ) : Gap p k ∨ ∃ i, p.left i = k ∨ p.right i = k := by
  by_cases h : Gap p k
  · exact .inl h
  unfold Gap at h
  push Not at h
  obtain ⟨i,e⟩ := h
  exact .inr ⟨i,or_iff_not_imp_left.mpr e⟩

theorem jump_inj : Function.Injective (jump p d (R:=R)) := by
  intro x y eq
  apply arc_inj p d
  funext k
  induction k with
  | zero => rw [arc_zero,arc_zero]
  | succ k ih =>
    rcases visit_or_gap p k with h|⟨i,rfl|rfl⟩
    · rw [← linked p d x (.gap k h), ← linked p d y (.gap k h),ih]
    · have e := congrFun eq i
      unfold jump at e
      rw [ih] at e
      exact sub_left_inj.mp e
    · have e := congrFun eq i
      unfold jump at e
      obtain ⟨a,b⟩ := pair_arc p d x i
      obtain ⟨c,f⟩ := pair_arc p d y i
      rw [a,c] at ih
      rw [b,f]
      cases q : d i <;> simp [q] at ih ⊢
      · rw [ih] at e
        exact sub_right_inj.mp e
      · rw [ih] at e
        exact sub_left_inj.mp e

abbrev Both (R : Type) := Pot p d R × Pot p (dual d) R
def addArcs (t : Both p d R) : ℕ → R := arc p d t.1 + arc p (dual d) t.2
def record (z : ℕ → R) (i : ι) := z (p.left i) + z (p.left i+1)

structure Balanced (z : ℕ → R) : Prop where
  zero : z 0 = 0
  gap : ∀ k, Gap p k → z k = z (k+1)
  balance : ∀ i, record p z i = z (p.right i) + z (p.right i+1)

theorem balanced (t : Both p d R) : Balanced p (addArcs p d t) := by
  constructor
  · simp [addArcs,arc_zero]
  · intro k e
    exact congrArg₂ (· + ·) (linked p d t.1 (.gap k e)) (linked p (dual d) t.2 (.gap k e))
  · intro i
    obtain ⟨a,b⟩ := pair_arc p d t.1 i
    obtain ⟨c,f⟩ := pair_arc p (dual d) t.2 i
    simp only [record,addArcs,Pi.add_apply,a,b,c,f]
    cases h : d i <;> simp only [dual,h,Bool.not_false,Bool.not_true,ite_true,
      Bool.false_eq_true,ite_false] <;> abel

theorem fox_balanced {v : ι → Bool} {z : ℕ → R} (e : Valid p v z) : Balanced p z := by
  refine ⟨e.zero,e.gap,fun i => ?_⟩
  have h := e.cross i
  unfold record
  cases b : v i <;> simp [localRule,b] at h
  · rw [h.2,← h.1]
  · rw [h.2,← h.1]

theorem unique {a b : ℕ → R} (ha : Balanced p a) (hb : Balanced p b)
    (he : record p a = record p b) : a = b := by
  funext k
  induction k with
  | zero => rw [ha.zero,hb.zero]
  | succ k ih =>
    rcases visit_or_gap p k with h|⟨i,rfl|rfl⟩
    · rw [← ha.gap _ h,← hb.gap _ h,ih]
    · have q := congrFun he i
      unfold record at q
      rw [ih] at q
      exact add_left_cancel q
    · have q := congrFun he i
      rw [ha.balance,hb.balance,ih] at q
      exact add_left_cancel q

theorem add_inj : Function.Injective (addArcs p d (R:=R)) := by
  intro x y e
  have a (k : ℕ) := congrFun e k
  simp only [addArcs,Pi.add_apply] at a
  have h : arc p d x.1 = arc p d y.1 := by
    funext k
    induction k with
    | zero => rw [arc_zero,arc_zero]
    | succ k ih =>
      rcases visit_or_gap p k with h|⟨i,rfl|rfl⟩
      · rw [← linked p d x.1 (.gap k h),← linked p d y.1 (.gap k h),ih]
      · have t := a (p.left i)
        rw [ih] at t
        have r := a (p.right i)
        have s := a (p.right i+1)
        obtain ⟨b,c⟩ := pair_arc p d x.1 i
        obtain ⟨f,g⟩ := pair_arc p d y.1 i
        obtain ⟨j,l⟩ := pair_arc p (dual d) x.2 i
        obtain ⟨m,n⟩ := pair_arc p (dual d) y.2 i
        rw [b,f,j,m] at r
        rw [c,g,l,n] at s
        have u := add_left_cancel t
        cases q : d i <;> simp [dual,q,u] at r s
        · exact r
        · exact s
      · have r := a (p.left i)
        have s := a (p.left i+1)
        obtain ⟨b,c⟩ := pair_arc p d x.1 i
        obtain ⟨f,g⟩ := pair_arc p d y.1 i
        obtain ⟨j,l⟩ := pair_arc p (dual d) x.2 i
        obtain ⟨m,n⟩ := pair_arc p (dual d) y.2 i
        have t := a (p.right i)
        rw [b,f,j,m] at t
        rw [b,f] at ih
        rw [c,g]
        have u := add_left_cancel (ih ▸ t : _)
        cases q : d i <;> simp [dual,q] at u ih ⊢
        · rw [u] at r
          exact add_right_cancel r
        · rw [u] at s
          exact add_right_cancel s
  exact Prod.ext (arc_inj p d h) (arc_inj p (dual d) (add_left_cancel
    (show arc p d y.1 + arc p (dual d) x.2 = arc p d y.1 + arc p (dual d) y.2 by
      rw [← h]; exact (show arc p d x.1 + arc p (dual d) x.2 =
        arc p d x.1 + arc p (dual d) y.2 by simpa only [addArcs,← h] using e))))
end Knot.Dehn
