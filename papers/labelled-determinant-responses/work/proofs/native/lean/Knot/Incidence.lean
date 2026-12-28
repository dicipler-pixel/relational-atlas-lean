module

public import Knot.Binet
public import Knot.Trees

@[expose] public section


/-! Reduced signed incidence. Loops give zero columns. Parallel edges are allowed. -/
namespace Knot.Goeritz
open Matrix
variable {V ι : Type} [DecidableEq V]

def incidence (o : V) (a b : ι → V) : Matrix {v : V // v ≠ o} ι ℤ :=
  Matrix.of fun i j => (if i.val = a j then 1 else 0) - (if i.val = b j then 1 else 0)

end Knot.Goeritz
