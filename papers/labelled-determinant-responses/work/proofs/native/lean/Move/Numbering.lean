module

public import Knot.ContinuousDehn
public import Knot.ColorBridge

@[expose] public section


/-! Integer Alexander numbering of the successive arcs, derived from
the spherical hypothesis. No prescribed winding numbers are needed.
Split the alternating 0/1 record into its two integral face potentials,
then take their difference. -/
noncomputable section
namespace Knot.Numbering
open Dehn Regions Conway Wir

variable {ι : Type} [Fintype ι] (g : Drawing ι)

def bitZ (a : Count.F) : ℤ := if a = 0 then 0 else 1
def stripe (p : Visits ι) (k : ℕ) := bitZ (shade p k)

theorem balanced_stripe : Balanced g.visits (stripe g.visits) := by
  constructor
  · simp [stripe,bitZ,shade,Arcs.paint_zero]
  · intro k h
    unfold stripe shade
    rw [Arcs.step_gap _ _ _ _ h]
  · intro i
    unfold Dehn.record stripe
    rw [shade_left,shade_right]
    exact (show ∀ a b : Count.F, bitZ a + bitZ (a+1) = bitZ b + bitZ (b+1) by decide) _ _

structure Levels (g : Drawing ι) where
  q : ℕ → ℤ
  gap : ∀ k, Arcs.Gap g.visits k → q k = q (k+1)
  close : ∀ k, Arcs.Past g.visits k → q k = q 0
  across : ∀ i, q (g.visits.right i) = q (g.visits.left i+1) ∧
    q (g.visits.right i+1) = q (g.visits.left i)
  step : ∀ i, q (g.visits.left i+1) = q (g.visits.left i) + if g.turn i then -1 else 1

theorem local_step (a : Count.F) (o : Bool) (x y x' y' : ℤ)
    (h : x+y = bitZ a) (k : x'+y' = bitZ (a+1))
    (w : (if decide (a + Bracket.bit o ≠ 0) then x else x') +
      (if !decide (a + Bracket.bit o ≠ 0) then y else y') = bitZ (a+1)) :
    x'-y' = x-y+(if o then -1 else 1) := by
  rcases (show ∀ z : Count.F, z = 0 ∨ z = 1 by decide) a with rfl|rfl <;>
    cases o <;> simp [bitZ,Bracket.bit,show (1:Count.F)+1=0 by decide] at * <;> omega

def numbering : Levels g := by
  classical
  let t := (arbitrary_lift g ℤ (balanced_stripe g)).choose
  have ht : addArcs g.visits (choice g) t = stripe g.visits :=
    (arbitrary_lift g ℤ (balanced_stripe g)).choose_spec.1
  let x := Dehn.arc g.visits (choice g) t.1
  let y := Dehn.arc g.visits (dual (choice g)) t.2
  have e (k : ℕ) : x k + y k = bitZ (shade g.visits k) := congrFun ht k
  have loc (i : ι) :
      (x (g.visits.right i) = if choice g i then x (g.visits.left i) else x (g.visits.left i+1)) ∧
      (y (g.visits.right i) = if !choice g i then y (g.visits.left i) else y (g.visits.left i+1)) :=
    ⟨(pair_arc _ _ t.1 i).1,(pair_arc _ _ t.2 i).1⟩
  refine ⟨fun k => x k - y k, ?_, ?_, ?_, ?_⟩
  · intro k h
    exact congrArg₂ (· - ·) (linked _ _ t.1 (.gap k h)) (linked _ _ t.2 (.gap k h))
  · intro k h
    exact congrArg₂ (· - ·) (linked _ _ t.1 (.close k h)) (linked _ _ t.2 (.close k h))
  · intro i
    have p := (pair_arc g.visits (choice g) t.1 i).2
    have u := (pair_arc g.visits (dual (choice g)) t.2 i).2
    have m := (loc i).1
    have n := (loc i).2
    have a := e (g.visits.left i)
    have b := e (g.visits.left i+1)
    have c := e (g.visits.right i)
    rw [shade_left] at b
    rw [opposite_shade _ (choice g) g.euler] at c
    change x _ = if choice g i then x _ else x _ at p
    change y _ = if !choice g i then y _ else y _ at u
    cases v : choice g i <;> simp [v] at m n p u <;> constructor <;> omega
  · intro i
    have a := e (g.visits.left i)
    have b := e (g.visits.left i+1)
    have c := e (g.visits.right i)
    rw [shade_left] at b
    rw [opposite_shade _ (choice g) g.euler,(loc i).1,(loc i).2] at c
    exact local_step _ (g.turn i) _ _ _ _ a b c

end Knot.Numbering
