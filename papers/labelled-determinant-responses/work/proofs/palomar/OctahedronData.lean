module
public import Knot.Response
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

namespace Octahedron
def mat (i j : Fin 6) : ZMod 2 := if i.val / 2 = j.val / 2 then 0 else 1

def pair (x : Fin 6 → ZMod 2) (i j : Fin 6) : ℤ := 1 - (x i).val - (x j).val

def mag (x : Fin 6 → ZMod 2) : ℕ :=
  let a := pair x 0 1
  let b := pair x 2 3
  let c := pair x 4 5
  (1 - 4 * (a*b + a*c + b*c)).natAbs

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
