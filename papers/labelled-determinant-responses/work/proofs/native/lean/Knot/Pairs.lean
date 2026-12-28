module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel

@[expose] public section


/-!
# Reconstruction from probes that omit one crossing

We take as input the Conway mixed-difference identity at every switch context and
the equality of complementary readings. These are explicit hypotheses, not Lean
proofs of the topological identities. No diagram, row sum, recovery oracle or
choice of component signs is an input to the reconstruction map.

A true sign bit denotes a negative oriented crossing. The quaternary reading is
the signed odd determinant (representative 1 mod 4), decreased by one and
divided by four, then reduced modulo four.
-/

namespace Knot.Pairs

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coefficient is zero off the graph, +1 for equal signs on an edge,
and -1 for different signs on an edge. -/
def weight (a u v : Bool) : ZMod 4 :=
  if a then (if u ^^ v then -1 else 1) else 0

def coeff (A : ι → ι → Bool) (x : ι → Bool) (i j : ι) : ZMod 4 :=
  weight (A i j) (x i) (x j)

/-- A labelled response obeying the two identities for classical diagrams. -/
structure Valid (A : ι → ι → Bool) (x : ι → Bool) (h : Finset ι → ZMod 4) : Prop where
  loopless : ∀ i, A i i = false
  mirror : ∀ s, h sᶜ = h s
  mixed : ∀ (s : Finset ι) (i j : ι), i ≠ j → i ∉ s → j ∉ s →
    h (insert i s) + h (insert j s) - h s - h (insert i (insert j s)) = coeff A x i j

/-- The baseline and switches of size one or two away from the untouched site. -/
structure Agree (r : ι) (h g : Finset ι → ZMod 4) : Prop where
  baseline : h ∅ = g ∅
  singles : ∀ i, i ≠ r → h {i} = g {i}
  pairs : ∀ i j, i ≠ r → j ≠ r → i ≠ j → h {i,j} = g {i,j}

variable {A B : ι → ι → Bool} {x y : ι → Bool}
  {h g : Finset ι → ZMod 4} {r : ι}

theorem at_empty (v : Valid A x h) (i j : ι) (ne : i ≠ j) :
    h {i} + h {j} - h ∅ - h {i,j} = coeff A x i j :=
  v.mixed ∅ i j ne (Finset.notMem_empty _) (Finset.notMem_empty _)

/-- The first discrete derivative is affine. -/
theorem gradient (v : Valid A x h) (i : ι) (s : Finset ι) (hi : i ∉ s) :
    h (insert i s) - h s = h {i} - h ∅ - ∑ j ∈ s, coeff A x i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.mem_insert, not_or] at hi
    obtain ⟨ne,hi⟩ := hi
    have e := v.mixed s i j ne hi hj
    rw [Finset.sum_insert hj, ← e, ← sub_sub, sub_right_comm, ← ih hi]
    abel

/-- Row-sum check, deduced rather than imposed. -/
theorem row (v : Valid A x h) (i : ι) :
    ∑ j, coeff A x i j = (h {i} - h ∅) + (h {i} - h ∅) := by
  have e := gradient v i (Finset.univ.erase i) (Finset.notMem_erase _ _)
  have hu := v.mirror ∅
  have hi := v.mirror {i}
  rw [Finset.compl_empty] at hu
  rw [Finset.compl_singleton] at hi
  rw [Finset.insert_erase (Finset.mem_univ _), hu, hi] at e
  have z : coeff A x i i = 0 := by simp [coeff, v.loopless, weight]
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), z, add_zero]
  have b := (eq_sub_iff_add_eq.mp e)
  rw [add_comm] at b
  rw [eq_sub_iff_add_eq.mpr b]
  abel

/-- A pair reading gives its signed edge coefficient. Set diagonal entries to zero. -/
def readPair (h : Finset ι → ZMod 4) (i j : ι) : ZMod 4 :=
  if i = j then 0 else h {i} + h {j} - h ∅ - h {i,j}

theorem readPair_eq (v : Valid A x h) (i j : ι) :
    readPair h i j = coeff A x i j := by
  by_cases e : i = j
  · subst j
    simp [readPair, coeff, v.loopless, weight]
  · exact (ite_eq_right e).trans (at_empty v i j e)

omit [Fintype ι] in
theorem readPair_comm (h : Finset ι → ZMod 4) (i j : ι) :
    readPair h i j = readPair h j i := by
  by_cases e : i = j
  · subst j; rfl
  simp only [readPair, ite_eq_right e, ite_eq_right (Ne.symm e)]
  rw [add_comm, show ({i,j} : Finset ι) = {j,i} from Finset.pair_comm i j]

/-- Compute the omitted column using no reading at r. -/
def missing (r : ι) (h : Finset ι → ZMod 4) (i : ι) : ZMod 4 :=
  (h {i} - h ∅) + (h {i} - h ∅) - ∑ j ∈ Finset.univ.erase r, readPair h i j

theorem missing_eq (v : Valid A x h) (r i : ι) :
    missing r h i = coeff A x i r := by
  unfold missing
  simp_rw [readPair_eq v]
  rw [← row v i, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ r)]
  abel

def reconstruct (r : ι) (h : Finset ι → ZMod 4) (i j : ι) : ZMod 4 :=
  if i = j then 0 else if j = r then missing r h i
  else if i = r then missing r h j else readPair h i j

theorem reconstruct_eq (v : Valid A x h) (r : ι) :
    reconstruct r h = coeff A x := by
  funext i j
  unfold reconstruct
  split
  · subst j
    simp [coeff, weight, v.loopless]
  split
  · subst j; exact missing_eq v _ _
  split
  · subst i
    rw [missing_eq v, ← readPair_eq v, readPair_comm, readPair_eq v]
  exact readPair_eq v _ _

omit [Fintype ι] in
theorem readPair_congr (a : Agree r h g) (i j : ι) (hi : i ≠ r) (hj : j ≠ r) :
    readPair h i j = readPair g i j := by
  unfold readPair
  split
  · rfl
  next ne => rw [a.baseline, a.singles i hi, a.singles j hj, a.pairs i j hi hj ne]

theorem missing_congr (a : Agree r h g) (i : ι) (hi : i ≠ r) :
    missing r h i = missing r g i := by
  unfold missing
  rw [a.baseline, a.singles i hi]
  congr 1
  exact Finset.sum_congr rfl fun j hj => readPair_congr a i j hi (Finset.mem_erase.mp hj).1

/-- Only the specified probes matter, even on inconsistent inputs. -/
theorem reconstruct_congr (a : Agree r h g) :
    reconstruct r h = reconstruct r g := by
  funext i j
  unfold reconstruct
  by_cases ne : i = j
  · simp [ne]
  by_cases hj : j = r
  · subst j
    simp [ne, missing_congr a i ne]
  by_cases hi : i = r
  · simp [hi, hj, missing_congr a j hj]
  simp [ne, hi, hj, readPair_congr a i j hi hj]

theorem recover_coeff (v : Valid A x h) (w : Valid B y g) (a : Agree r h g) :
    coeff A x = coeff B y :=
  (reconstruct_eq v r).symm.trans ((reconstruct_congr a).trans (reconstruct_eq w r))

theorem recover_symbols (v : Valid A x h) (w : Valid B y g) (a : Agree r h g) :
    h = g := by
  have ce := recover_coeff v w a
  have eq : ∀ s : Finset ι, r ∉ s → h s = g s := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => a.baseline
    | @insert i s hi ih =>
      intro hr
      simp only [Finset.mem_insert, not_or] at hr
      obtain ⟨ne,hr⟩ := hr
      have b := gradient v i s hi
      rw [a.singles i (Ne.symm ne), a.baseline, ce, ← gradient w i s hi, ih hr] at b
      exact sub_left_inj.mp b
  funext s
  by_cases hr : r ∈ s
  · rw [← v.mirror s, ← w.mirror s]
    exact eq _ (Finset.notMem_compl.mpr hr)
  exact eq s hr

theorem weight_inj : ∀ a b u v u' v' : Bool,
    weight a u v = weight b u' v' →
    a = b ∧ (a = true → (u ^^ u') = (v ^^ v')) := by decide

/-- Determine every quaternary reading, the interlacement matrix and the signs
up to a simultaneous flip on each connected component. -/
theorem recover (v : Valid A x h) (w : Valid B y g) (a : Agree r h g) :
    h = g ∧ A = B ∧ ∀ i j, A i j = true → (x i ^^ y i) = (x j ^^ y j) := by
  have c := recover_coeff v w a
  have k := fun i j => weight_inj (A i j) (B i j) (x i) (x j) (y i) (y j)
    (congrFun (congrFun c i) j)
  exact ⟨recover_symbols v w a, funext fun i => funext fun j => (k i j).1,
    fun i j => (k i j).2⟩

end Knot.Pairs
