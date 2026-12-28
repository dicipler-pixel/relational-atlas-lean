module
public import CrossFerry
public import CrossArc
public import AttackOffset

@[expose] public section
noncomputable section
open Set Metric Topology Filter FundamentalGroup
namespace Knot.Sheets.Lanes
open Knot.Geometry Knot.Winding Knot.Stem.Trace
variable {C : ClassicalProjection} {k : C.KnotLift}
namespace Rails
namespace Local
variable {T : Rails C k} {a b h : ℝ} (D : T.Local a b)
variable (d : Square D.S h)

theorem upper_match {j : ℕ} (hj : j ≤ Fintype.card C.Site * 2) (u : Bool)
    (ht : atStep a h u ∈ C.projection.slot j) :
    T.loop j = d.upperLoop (.mk D.fromTop) u := by
  have e : corner C a b h u (orient C a b) ∈ slice C.f (deriv C.f) true (atStep a h u) := by
    have g := d.sideA u (orient C a b)
    rw [show (if orient C a b then orient C a b else !(orient C a b)) = true by
      cases orient C a b <;> rfl] at g
    exact g
  have f : corner C a b h u (!(orient C a b)) ∈ slice C.f (deriv C.f) false (atStep a h u) := by
    have g := d.sideA u (!(orient C a b))
    rw [show (if !(orient C a b) then orient C a b else !(orient C a b)) = false by
      cases orient C a b <;> rfl] at g
    exact g
  unfold loop
  rw [T.side_eq hj ht e,T.side_eq hj ht f,D.connect d u (orient C a b),
    D.connect d u (!(orient C a b)),whisker]
  rfl

theorem lower_match {j : ℕ} (hj : j ≤ Fintype.card C.Site * 2) (v : Bool)
    (ht : atStep b h v ∈ C.projection.slot j) :
    T.loop j = d.lowerLoop (.mk D.fromTop) v := by
  have e : corner C a b h (!(orient C a b)) v ∈ slice C.f (deriv C.f) true (atStep b h v) := by
    have g := d.sideB (!(orient C a b)) v
    rw [show (if !(orient C a b) then !(orient C a b) else orient C a b) = true by
      cases orient C a b <;> rfl] at g
    exact g
  have f : corner C a b h (orient C a b) v ∈ slice C.f (deriv C.f) false (atStep b h v) := by
    have g := d.sideB (orient C a b) v
    rw [show (if orient C a b then !(orient C a b) else orient C a b) = false by
      cases orient C a b <;> rfl] at g
    exact g
  unfold loop
  rw [T.side_eq hj ht e,T.side_eq hj ht f,D.connect d (!(orient C a b)) v,
    D.connect d (orient C a b) v,whisker]
  rfl

end Local

variable (T : Rails C k)
theorem slot_laws (i : C.Site) :
    let o := Wir.over C.drawing.visits (C.projection.above k) i
    let u := Wir.under C.drawing.visits (C.projection.above k) i
    T.loop o = T.loop (o+1) ∧
    T.loop o * (if orderBit C k i then T.loop u else T.loop (u+1)) =
      (if orderBit C k i then T.loop (u+1) else T.loop u) * T.loop o := by
  obtain ⟨D⟩ := T.local_exists i
  obtain ⟨h,d,oa,ob,ua,ub⟩ := ((square D.S).and
    ((over_slot C k i false).and ((over_slot C k i true).and
    ((under_slot C k i false).and (under_slot C k i true))))).exists
  have o := over_bound C k i
  have u := under_bound C k i
  dsimp only
  rw [D.upper_match d o.le false oa,D.upper_match d o true ob,
    D.lower_match d u.le false ua,D.lower_match d u true ub]
  exact ⟨d.upper_same _ _ _,d.crossing _ (placed C k i)⟩

end Rails
end Knot.Sheets.Lanes
