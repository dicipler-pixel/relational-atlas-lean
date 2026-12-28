module

public import Knot.ContinuousIndex

@[expose] public section


/-! Continuous plane projection with a finite list of paired parameter times. -/
noncomputable section
namespace Knot.Geometry
open Winding Conway

structure Trace (ι : Type) [Fintype ι] where
  f : ℝ → Winding.Pt
  continuous : Continuous f
  closed : f 0 = f 1
  visits : Conway.Visits ι
  time : ℕ → ℝ
  increasing : ∀ k l, k < l → l < Fintype.card ι * 2 → time k < time l
  bounded : ∀ i, visits.right i < Fintype.card ι * 2
  start : ∀ i, 0 < time (visits.left i)
  finish : ∀ i, time (visits.right i) < 1
  same : ∀ i, f (time (visits.left i)) = f (time (visits.right i))

end Knot.Geometry
