import Knot.World

/-! PASS2 BUILDER pair 1 (m9): new finite word-ambiguity certificate.

Two distinct `Conway.Visits (Fin 5)` double-occurrence words with the same
interlacement matrix (K_{2,2} plus one isolated site), a common diagonal
completion, and hence two spherical drawings with equal labelled response
functions.  This is a new explicit counterexample to recovering the word from
the labelled determinant table; it is NOT a proof of minimality (the bounded
minimality check is in pass2_check.py).
-/

noncomputable section
open Knot

namespace M9WordAmbiguity

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-- aabcdecbed: left=[0,2,3,4,5], right=[1,7,6,9,8] -/
def w1 : Conway.Visits (Fin 5) where
  left := ![0, 2, 3, 4, 5]
  right := ![1, 7, 6, 9, 8]
  ordered := by decide +kernel
  distinct := by unfold Function.Injective; decide +kernel

/-- aabdebcedc: left=[0,2,6,3,4], right=[1,5,9,8,7] -/
def w2 : Conway.Visits (Fin 5) where
  left := ![0, 2, 6, 3, 4]
  right := ![1, 5, 9, 8, 7]
  ordered := by decide +kernel
  distinct := by unfold Function.Injective; decide +kernel

theorem same_matrix : Arcs.mat w1 = Arcs.mat w2 := by
  funext i j
  exact (show ∀ i j, Arcs.mat w1 i j = Arcs.mat w2 i j by decide +kernel) i j

theorem visits_ne : w1 ≠ w2 := by
  intro h
  have e : w1.left 2 = w2.left 2 := congrFun (congrArg Conway.Visits.left h) 2
  exact (by decide : (3 : ℕ) ≠ 6) e

/-- Diagonal completion on the K_{2,2} block plus isolated site: p(1)=p(2)=1. -/
def p5 : Fin 5 → Count.F := fun i => if i = 1 ∨ i = 2 then 1 else 0

def d5 : Fin 5 → Bool := fun i => decide (p5 i = 1)

theorem bit_d5 : Bracket.bit ∘ d5 = p5 := by
  funext i
  fin_cases i <;> decide

theorem completion5 : Cut.Completion (Arcs.mat w1) p5 := by
  unfold Cut.Completion
  decide +kernel

theorem euler1 : Plane.Euler (Arcs.mat w1) (Bracket.bit ∘ d5) := by
  rw [bit_d5]
  exact Plane.of_completion completion5

theorem euler2 : Plane.Euler (Arcs.mat w2) (Bracket.bit ∘ d5) := by
  rw [← same_matrix]
  exact euler1

def g1 : Knot.Drawing (Fin 5) := Knot.Drawing.ofWord w1 d5 euler1
def g2 : Knot.Drawing (Fin 5) := Knot.Drawing.ofWord w2 d5 euler2

theorem A_eq : g1.A = g2.A := by
  change Arcs.mat w1 = Arcs.mat w2
  exact same_matrix

theorem visits_diff : g1.visits ≠ g2.visits := by
  change w1 ≠ w2
  exact visits_ne

/-- New conclusion: two distinct labelled visit words on the same five labels,
both spherical drawings with a common completion, have the same labelled
response at every starting sign vector. -/
theorem responses_equal : g1.response = g2.response := by
  funext x
  have e := Knot.Drawing.equal_graph g1 g2 A_eq x
  rw [Knot.Drawing.table_eq, Knot.Drawing.table_eq,
    Knot.Drawing.signs_over, Knot.Drawing.signs_over] at e
  have e0 := congrFun e ∅
  simpa [Knot.Response.full, Knot.Readings.mask_empty] using e0

/-- For every starting sign vector and every switch set, the full labelled
tables agree at equal signs. -/
theorem tables_equal (x : Fin 5 → Count.F) (s : Finset (Fin 5)) :
    g1.table (g1.over x) s = g2.table (g2.over x) s := by
  exact congrFun (Knot.Drawing.equal_graph g1 g2 A_eq x) s

theorem responses_equal_and_visits_ne :
    g1.visits ≠ g2.visits ∧ g1.A = g2.A ∧ g1.response = g2.response :=
  ⟨visits_diff, A_eq, responses_equal⟩

#print axioms responses_equal_and_visits_ne
#print axioms responses_equal

end M9WordAmbiguity

namespace M9WordAmbiguity3

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- aabbcc -/
def w1 : Conway.Visits (Fin 3) where
  left := ![0, 2, 4]
  right := ![1, 3, 5]
  ordered := by decide +kernel
  distinct := by unfold Function.Injective; decide +kernel

/-- aabccb -/
def w2 : Conway.Visits (Fin 3) where
  left := ![0, 2, 3]
  right := ![1, 5, 4]
  ordered := by decide +kernel
  distinct := by unfold Function.Injective; decide +kernel

theorem same_matrix : Arcs.mat w1 = Arcs.mat w2 := by
  funext i j
  exact (show ∀ i j, Arcs.mat w1 i j = Arcs.mat w2 i j by decide +kernel) i j

theorem visits_ne : w1 ≠ w2 := by
  intro h
  have e : w1.left 2 = w2.left 2 := congrFun (congrArg Conway.Visits.left h) 2
  exact (by decide : (4 : ℕ) ≠ 3) e

def d0 : Fin 3 → Bool := fun _ => false

theorem bit_d0 : Bracket.bit ∘ d0 = fun _ => (0 : Count.F) := by
  funext i
  fin_cases i <;> rfl

theorem completion3 : Cut.Completion (Arcs.mat w1) (fun _ => (0 : Count.F)) := by
  unfold Cut.Completion
  decide +kernel

theorem euler1 : Plane.Euler (Arcs.mat w1) (Bracket.bit ∘ d0) := by
  rw [bit_d0]
  exact Plane.of_completion completion3

theorem euler2 : Plane.Euler (Arcs.mat w2) (Bracket.bit ∘ d0) := by
  rw [← same_matrix]
  exact euler1

def g1 : Knot.Drawing (Fin 3) := Knot.Drawing.ofWord w1 d0 euler1
def g2 : Knot.Drawing (Fin 3) := Knot.Drawing.ofWord w2 d0 euler2

theorem A_eq : g1.A = g2.A := by
  change Arcs.mat w1 = Arcs.mat w2
  exact same_matrix

theorem responses_equal : g1.response = g2.response := by
  funext x
  have e := Knot.Drawing.equal_graph g1 g2 A_eq x
  rw [Knot.Drawing.table_eq, Knot.Drawing.table_eq,
    Knot.Drawing.signs_over, Knot.Drawing.signs_over] at e
  have e0 := congrFun e ∅
  simpa [Knot.Response.full, Knot.Readings.mask_empty] using e0

theorem minimal_overall_witness :
    g1.visits ≠ g2.visits ∧ g1.A = g2.A ∧ g1.response = g2.response := by
  refine ⟨?_, A_eq, responses_equal⟩
  change w1 ≠ w2
  exact visits_ne

#print axioms minimal_overall_witness

end M9WordAmbiguity3
