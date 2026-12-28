module
public import OctahedronRank

@[expose] public section
namespace Octahedron.Double
open Knot.Cut

def joined (i j : Fin 12) : ZMod 2 :=
  if i.val / 6 = j.val / 6 ∧ i.val / 2 ≠ j.val / 2 then 1 else 0

def L : Fin 6 → Fin 12 := Fin.castAdd 6
def R : Fin 6 → Fin 12 := Fin.natAdd 6

def response (x : Fin 12 → ZMod 2) : ℕ := mag (x ∘ L) * mag (x ∘ R)

def mask (n : ℕ) (i : Fin 12) : ZMod 2 := if n.testBit i.val then 1 else 0

/-- Each component has a shift with six cut edges. Both shifts together have
twelve. These are evaluated by the actual cut function modulo four. -/
theorem cancellation :
    mask 21 + mask 1344 = mask 1365 ∧
    Kernel joined (mask 21) ∧ cut joined (mask 21) = 2 ∧
    Kernel joined (mask 1344) ∧ cut joined (mask 1344) = 2 ∧
    Kernel joined (mask 1365) ∧ cut joined (mask 1365) = 0 := by
  refine ⟨?_,?_⟩
  · funext i
    exact (show ∀ j, (mask 21 + mask 1344) j = mask 1365 j by decide +kernel) i
  · unfold Kernel
    decide +kernel

theorem baseline :
    response 0 = 121 ∧ response (mask 21) = 11 ∧
    response (mask 1344) = 11 ∧ response (mask 1365) = 1 := by decide +kernel

theorem delta_pair : Knot.Drift.delta joined = 1 := by
  unfold Knot.Drift.delta
  apply ite_eq_left
  exact ⟨mask 21,cancellation.2.1,by rw [cancellation.2.2.1]; decide⟩

theorem nonadditive : Knot.Drift.delta joined ≠ Knot.Drift.delta mat + Knot.Drift.delta mat := by
  rw [delta_pair,Octahedron.delta_one]
  decide

end Octahedron.Double
#print axioms Octahedron.Double.nonadditive
