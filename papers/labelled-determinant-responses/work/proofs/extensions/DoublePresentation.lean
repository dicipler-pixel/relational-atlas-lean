module
public import DoubleCode
public import DoubleBracket

@[expose] public section
namespace Octahedron.Double
open Knot.Response

/-- The disjoint union is an actual presentation in the native sense. -/
theorem presented : Presented joined response := by
  intro x
  exact ⟨valid x,bracket x⟩

/-- Neither single-component shift is a period. Their sum preserves *every*
low reading but changes even the baseline magnitude. -/
theorem cancel_low :
    low response (mask 21) ≠ low response 0 ∧
    low response (mask 1344) ≠ low response 0 ∧
    low response (mask 21 + mask 1344) = low response 0 ∧
    full response (mask 21 + mask 1344) ≠ full response 0 := by
  obtain ⟨eq,_,ha,_,hb,hk,hc⟩ := cancellation
  rw [eq]
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have k := (Knot.Drift.low_iff presented _ _).mp h
    rw [sub_zero,ha] at k
    exact (show (2:ZMod 4) ≠ 0 by decide) k.2
  · intro h
    have k := (Knot.Drift.low_iff presented _ _).mp h
    rw [sub_zero,hb] at k
    exact (show (2:ZMod 4) ≠ 0 by decide) k.2
  · rw [Knot.Drift.low_iff presented,sub_zero]
    exact ⟨hk,hc⟩
  · intro h
    have k := congrFun h ∅
    simp only [full,Knot.Readings.mask_empty,add_zero,baseline.1,baseline.2.2.2] at k
    exact (show (1:ℕ) ≠ 121 by decide) k
end Octahedron.Double

#print axioms Octahedron.Double.presented
#print axioms Octahedron.Double.cancel_low
