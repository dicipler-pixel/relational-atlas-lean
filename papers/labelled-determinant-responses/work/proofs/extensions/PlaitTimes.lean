module
public import Knot.FamilyConway
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
noncomputable section
namespace Extremal
open Knot.FamilyConway
def root {q : ℕ} (i : Fin q) : ℝ := ((i.val:ℝ)+1/2)/q
def times {q : ℕ} : Site q → ℝ × ℝ
  | none => (3/2/16, (if Even q then 27/2 else 19/2)/16)
  | some none => (5/2/16, (if Even q then 21/2 else 25/2)/16)
  | some (some i) => ((8+root i)/16,(15-root i)/16)
end Extremal
end
