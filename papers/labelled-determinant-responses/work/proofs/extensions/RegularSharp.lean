import PlaitTurn
import PlaitOrder
import PlaitCross
import Pair2Transport

noncomputable section
namespace Extremal
open Knot.Geometry Knot.FamilyConway

def regularFamily (m : ℕ) : ClassicalProjection :=
  package (m+1) (f (m+1)) (periodic _) (smooth _) (immersion _)
    (collisions (Nat.succ_pos m)) (fun i => (sign (Nat.succ_pos m) i).1)

/-- All sizes, ordered visits, ordered turns, and compatible *tables*.
The last clause supplies a nonvacuous embedded lift for every overpass vector. -/
theorem regular_sharpness (m : ℕ) :
    ∃ (C : ClassicalProjection) (e : C.Site ≃ Site (m+1)),
      C.f = f (m+1) ∧ Fintype.card C.Site = m+3 ∧
      (∀ i : C.Site, i.val = times (e i)) ∧
      (∀ i : C.Site, C.projection.visits.left i = (visits (m+1)).left (e i) ∧
        C.projection.visits.right i = (visits (m+1)).right (e i)) ∧
      (∀ i : C.Site, C.drawing.turn i = (Knot.Drawing.extremal m).turn (e i)) ∧
      (∀ (k : C.KnotLift) (r : C.Site), Nat.card (C.answers k r) = 2 ^ m) ∧
      (∀ v : Site (m+1) → Bool, ∃ k : C.KnotLift,
        (∀ i : C.Site, C.projection.above k i = v (e i)) ∧
        Function.Periodic k.height 1 ∧ (∀ n : WithTop ℕ∞, ContDiff ℝ n k.height) ∧
        Topology.IsClosedEmbedding (C.projection.spaceCurve k)) := by
  let C := regularFamily m
  have hq := Nat.succ_pos m
  obtain ⟨e,ht⟩ := event_labels C (q:=m+1) (collisions hq) (paired hq)
  have hv := rank_visits C e ht
  refine ⟨C,e,rfl,?_,ht,hv,?_,?_,Pair2Transport.realize_all_overpass C e⟩
  · rw [Fintype.card_congr e]
    simp [Site]
  · intro i
    change decide (0 < cross (deriv (f (m+1)) i.val.1) (deriv (f (m+1)) i.val.2)) = _
    rw [ht]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,turn_desired]
    exact (sign hq (e i)).2
  · exact fun k r => Pair2Transport.answers_card C e hv hq k r
end Extremal
end

#print axioms Extremal.regular_sharpness
