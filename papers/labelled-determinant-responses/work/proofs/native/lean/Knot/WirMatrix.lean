module

public import Knot.WirArcs
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section


/-! Actual Wirtinger cofactors. Delete an arbitrary crossing-row r and
an arbitrary outgoing arc-column c. Use a transposition to enumerate the
remaining columns. Repeated arc labels contribute *additively* in each row.
For Alexander, the two crossing directions exchange the roles of the
incoming and outgoing under-arcs. The polynomial representative is
unnormalized. Its specialization at -1 gives an exact signed identity. -/
noncomputable section
namespace Knot.Wir
open Conway FoxColor Finset Matrix Polynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (p : Visits ι) (v : ι → Bool) (r c : ι)

abbrev Key (r : ι) := {i : ι // i ≠ r}

def column (j : Key r) := Equiv.swap r c j.val

def incoming (i : ι) := arc p v r (under p v i)
def upper (i : ι) := arc p v r (over p v i)

def ind (i j : ι) : ℤ := if i = j then 1 else 0

def foxRow (i j : ι) : ℤ :=
  ind (upper p v r i) j + ind (upper p v r i) j - ind (incoming p v r i) j - ind i j

def fox : Matrix (Key r) (Key r) ℤ :=
  of fun i j => foxRow p v r i.val (column r c j)

variable (g : Drawing ι)

/-- Positive and negative Wirtinger rows are X·incoming + (1-X)·over − outgoing
and X·outgoing + (1-X)·over − incoming, up to a choice of global convention. -/
def alexanderRow (i j : ι) : ℤ[X] :=
  let a := incoming g.visits v r i
  let b := upper g.visits v r i
  let s := g.turn i ^^ v i
  X * C (ind (if s then a else i) j) + (1-X) * C (ind b j) -
    C (ind (if s then i else a) j)

def alexanderMatrix : Matrix (Key r) (Key r) ℤ[X] :=
  of fun i j => alexanderRow v r g i.val (column r c j)

def alexander (g : Drawing ι) (v : ι → Bool) (r c : ι) : ℤ[X] :=
  (alexanderMatrix v r c g).det

theorem specialize_row (i j : ι) :
    eval (-1 : ℤ) (alexanderRow v r g i j) = foxRow g.visits v r i j := by
  cases h : g.turn i ^^ v i <;>
    simp [alexanderRow,h,foxRow] <;> ring

theorem specialize_matrix :
    (evalRingHom (-1 : ℤ)).mapMatrix (alexanderMatrix v r c g) = fox g.visits v r c := by
  ext i j
  exact specialize_row v r g _ _

theorem specialize (g : Drawing ι) (v : ι → Bool) (r c : ι) :
    eval (-1 : ℤ) (alexander g v r c) = (fox g.visits v r c).det := by
  change evalRingHom (-1 : ℤ) (alexanderMatrix v r c g).det = _
  rw [RingHom.map_det,specialize_matrix]

variable {R : Type} [CommRing R]

def extend (x : Key r → R) (i : ι) : R :=
  if h : Equiv.swap r c i ≠ r then x ⟨_,h⟩ else 0

omit [Fintype ι] in
theorem extend_zero (x : Key r → R) : extend r c x c = 0 := by
  simp [extend]

omit [Fintype ι] in
theorem extend_column (x : Key r → R) (j : Key r) :
    extend r c x (column r c j) = x j := by
  simp [extend,column,j.property]

theorem project (x : Key r → R) (i : ι) :
    ∑ j : Key r, (ind i (column r c j) : R) * x j = extend r c x i := by
  by_cases h : Equiv.swap r c i ≠ r
  · let k : Key r := ⟨_,h⟩
    rw [sum_eq_single k]
    · have e : column r c k = i := Equiv.swap_apply_self r c i
      simp [ind,e,extend,h,k]
    · intro j _ b
      have t : i ≠ column r c j := by
        intro e
        exact b (Subtype.ext (Equiv.swap_apply_eq_iff.mp e.symm))
      simp [ind,t]
    · simp
  · rw [extend,dite_eq_right h]
    apply sum_eq_zero
    intro j _
    have t : i ≠ column r c j := by
      intro e
      exact h ((Equiv.swap_apply_eq_iff.mp e.symm).symm ▸ j.property)
    simp [ind,t]

def readArc (x : Key r → R) (k : ℕ) := extend r c x (arc p v r k)

theorem row_eval (x : Key r → R) (i : Key r) :
    (((fox p v r c).map (fun z : ℤ => (z : R))) *ᵥ x) i =
      readArc p v r c x (over p v i.val) + readArc p v r c x (over p v i.val)
      - readArc p v r c x (under p v i.val) - readArc p v r c x (under p v i.val+1) := by
  simp only [mulVec,dotProduct,fox,Matrix.map_apply,of_apply,foxRow,
    Int.cast_sub,Int.cast_add,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,
    project,readArc,upper,incoming,arc_after]

theorem kernel_iff (x : Key r → R) :
    (fox p v r c).map (fun z : ℤ => (z : R)) *ᵥ x = 0 ↔
    ∀ i, i ≠ r → Rule p v (readArc p v r c x) i := by
  rw [funext_iff]
  simp only [row_eval,Pi.zero_apply,Rule,sub_sub,sub_eq_zero]
  exact ⟨fun h i hi => (h ⟨i,hi⟩).symm,fun h i => (h i.val i.property).symm⟩

end Knot.Wir
