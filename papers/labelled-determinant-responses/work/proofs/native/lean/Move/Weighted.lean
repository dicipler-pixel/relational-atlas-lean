module

public import Move.Numbering
public import Move.FFrame

@[expose] public section


/-! Any one Alexander row is redundant over an arbitrary commutative
ring at an arbitrary unit. The omitted row is recovered from a weighted
telescoping sum with weights produced by integer Alexander numbering. -/
noncomputable section
namespace Knot.Palette
open Numbering Wir Reid Finset
variable {R : Type} [CommRing R] (T : Rˣ)
variable {ι : Type} [Fintype ι] (g : Drawing ι) (v : ι → Bool)

def op (t : Bool) (b a : R) : R :=
  let s : R := if t then T.val else (T⁻¹).val
  s * a + (1 - s) * b

theorem undo (b a : R) (t : Bool) : op T (!t) b (op T t b a) = a := by
  cases t <;> simp only [op,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] <;>
    simp only [mul_add,← mul_assoc,(show (T⁻¹).val*T.val = 1 from T.inv_val),(show T.val*(T⁻¹).val = 1 from T.val_inv),one_mul,mul_sub,mul_one] <;> ring

def action : Action Bool R Bool.not where
  act := op T
  undo t b a := undo T b a t
  undo' t b a := by simpa using undo T b a (!t)
  idem := by intros; unfold op; ring
  dist := by intros; unfold op; ring

def law (t : Bool) (b a d : R) : Prop :=
  T.val * (if t then a else d) + (1-T.val)*b = (if t then d else a)

theorem law_iff (t : Bool) (b a d : R) : law T t b a d ↔ d = (action T).act t b a := by
  cases t
  · change op T true b d = a ↔ d = op T false b a
    constructor
    · intro h
      rw [← h]; exact (undo T _ _ true).symm
    · intro h
      rw [h]; exact undo T _ _ false
  · exact eq_comm

def row (y : ℕ → R) (i : ι) : Prop :=
  law T (g.turn i ^^ v i) (y (over g.visits v i)) (y (under g.visits v i))
    (y (under g.visits v i+1))

def weight (u : Levels g) (y : ℕ → R) (k : ℕ) := (T ^ u.q k).val * y k

theorem visits (u : Levels g) (i : ι) :
    u.q (over g.visits v i) = u.q (under g.visits v i+1) ∧
    u.q (over g.visits v i+1) = u.q (under g.visits v i) ∧
    u.q (under g.visits v i+1) = u.q (under g.visits v i) +
      (if g.turn i ^^ v i then -1 else 1) := by
  have a := u.across i
  have b := u.step i
  cases e : v i <;> cases h : g.turn i <;> simp [over,under,e,h] at * <;>
    refine ⟨by omega,by omega,by omega⟩

theorem local_eq (p q : Rˣ) (b a d : R) (t : Bool)
    (h : q = p * T ^ (if t then -1 else 1 : ℤ)) :
    (q.val*d - p.val*a) + (p.val*b - q.val*b) = 0 ↔ law T t b a d := by
  cases t
  · have e : q = p * T := by simpa using h
    rw [e,Units.val_mul]
    change _ ↔ T.val * d + (1-T.val)*b = a
    rw [← sub_eq_zero (a := T.val * d + (1-T.val)*b)]
    have l : ∀ x : R, p.val*x = 0 ↔ x = 0 := by
      intro x; exact p.isUnit.mul_right_eq_zero
    rw [← l (_ - a)]; ring_nf
  · have e : p = q * T := by
      simp only [ite_true,zpow_neg,zpow_one] at h
      rw [h,inv_mul_cancel_right]
    rw [e,Units.val_mul]
    change _ ↔ T.val * a + (1-T.val)*b = d
    rw [← sub_eq_zero (a := T.val * a + (1-T.val)*b)]
    have l : ∀ x : R, q.val*x = 0 ↔ x = 0 := by
      intro x; exact q.isUnit.mul_right_eq_zero
    rw [← l (_ - d),← neg_eq_zero (a := q.val * _)]; ring_nf

theorem jump_iff (u : Levels g) {y : ℕ → R} (a : Along g.visits v y) (i : ι) :
    jump (weight T g u y) (g.visits.left i) + jump (weight T g u y) (g.visits.right i) = 0 ↔
      row T g v y i := by
  have swap (z : ℕ → R) : jump z (g.visits.left i) + jump z (g.visits.right i) =
      jump z (under g.visits v i) + jump z (over g.visits v i) := by
    cases h : v i <;> simp [under,over,h,add_comm]
  rw [swap]
  obtain ⟨l,r,e⟩ := visits g v u i
  simp only [jump,weight,l,r,← a.same i]
  apply local_eq
  rw [e,zpow_add]

theorem restore (r : ι) {y : ℕ → R} (a : Along g.visits v y)
    (keep : ∀ i, i ≠ r → row T g v y i) : ∀ i, row T g v y i := by
  intro i
  by_cases h : i = r
  · subst i
    let u := numbering g
    apply (jump_iff T g v u a r).mp
    have z := total g.visits (weight T g u y)
      (fun k h => by rw [weight,weight,u.gap k h,a.gap k h])
      (fun k h => by rw [weight,weight,u.close k h,a.close k h])
    rw [sum_eq_single r] at z
    · exact z
    · exact fun j _ e => (jump_iff T g v u a j).mpr (keep j e)
    · simp
  exact keep i h

end Knot.Palette
