import Knot.Cut
import Mathlib.Algebra.BigOperators.Fin

namespace Octahedron
def mat (i j : Fin 6) : ZMod 2 := if i.val / 2 = j.val / 2 then 0 else 1

theorem no_completion (p : Fin 6 → ZMod 2) : ¬ Knot.Cut.Completion mat p := by
  intro h
  have tri (i j : Fin 6) (a : mat i j = 1)
      (z : (∑ k, mat i k * mat k j) = 0) : 0 = 1 + p j + p i := by
    simpa only [z,a,one_mul,mul_one] using h i j
  have u := tri 0 2 (by decide) (by decide)
  have v := tri 2 4 (by decide) (by decide)
  have w := tri 4 0 (by decide) (by decide)
  exact (show ∀ a b c : ZMod 2, 0 = 1+b+a → 0 = 1+c+b → 0 = 1+a+c → False
    by decide) (p 0) (p 2) (p 4) u v w
end Octahedron

#print axioms Octahedron.no_completion
