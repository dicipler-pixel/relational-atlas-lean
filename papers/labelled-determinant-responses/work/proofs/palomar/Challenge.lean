module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Tactic.Ring

/-!
# Labelled determinant responses on a finite site set

The untouched site is r. Each short record reads the baseline, singles and
pairs away from r modulo four. Retaining one bit at each position leaves a
fibre of distinct natural-valued tables. Its exact size and an optimal list
of off-root supplementary edge observations are specified below. The graphs
and evaluations are explicit. No uniqueness of the drawing or knot is claimed.

This file fixes every definition directly using Mathlib. Its thirteen open proof
slots are the Comparator targets. The solution imports the native finite theory.
-/
@[expose] public section
noncomputable section

namespace Knot.Pairs
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- The coefficient is zero off the graph, +1 for equal signs on an edge,
and -1 for different signs on an edge. -/
def weight (a u v : Bool) : ZMod 4 :=
  if a then (if u ^^ v then -1 else 1) else 0

/-- The signed mixed coefficient for sites i and j. -/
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
/-- A pair reading gives its signed edge coefficient. Set diagonal entries to zero. -/
def readPair (h : Finset ι → ZMod 4) (i j : ι) : ZMod 4 :=
  if i = j then 0 else h {i} + h {j} - h ∅ - h {i,j}
end Knot.Pairs

namespace Knot.Bracket
variable {ι : Type}
/-- Map false to zero and true to one in the binary field. -/
def bit (a : Bool) : ZMod 2 := if a then 1 else 0
/-- The negative sign of the imaginary unit is immaterial in its real part. -/
def realPhase (k : ZMod 4) : ℤ :=
  if k = 0 then 1 else if k = 2 then -1 else 0

/-- Difference of the two local mismatch indicators modulo four. -/
def delta (a b z : Bool) : ZMod 4 :=
  (if a ^^ z then 1 else 0) - (if b ^^ z then 1 else 0)
variable [Fintype ι]
/-- Kernel of the interlacement matrix over the two-element field
after placing the state d on its diagonal. -/
def inKernel (A : ι → ι → Bool) (d : ι → Bool) (v : ι → ZMod 2) : Prop :=
  ∀ i, (∑ j, bit (A i j) * v j) + bit (d i) * v i = 0

/-- The completed binary matrix has trivial kernel. -/
def regular (A : ι → ι → Bool) (d : ι → Bool) : Prop :=
  ∀ v : ι → ZMod 2, inKernel A d v → ∀ i, v i = 0
variable {A : ι → ι → Bool} {x y : ι → Bool}
variable [DecidableEq ι]
/-- Test all binary vectors in the finite kernel condition. -/
instance regularDecidable (A : ι → ι → Bool) (d : ι → Bool) : Decidable (regular A d) := by
  unfold regular inKernel
  infer_instance

/-- Phase of a surviving pair of states, zero otherwise. -/
def contribution (A : ι → ι → Bool) (x : ι → Bool) (p : (ι → Bool) × (ι → Bool)) : ℤ :=
  if regular A p.1 ∧ regular A p.2 then realPhase (∑ i, delta (p.1 i) (p.2 i) (x i)) else 0

/-- Integer bracket sum over all ordered state pairs. -/
def squared (A : ι → ι → Bool) (x : ι → Bool) : ℤ :=
  ∑ p : (ι → Bool) × (ι → Bool), contribution A x p
/-- Flip exactly the sites in s. -/
def switched (x : ι → Bool) (s : Finset ι) : ι → Bool :=
  fun i => x i ^^ decide (i ∈ s)
/-- Signed normalization of a positive odd magnitude. For D ≡ 3 mod 4,
the signed quotient is -(D+1)/4. -/
def code (D : ℕ) : ZMod 4 :=
  if D % 4 = 1 then ↑((D - 1) / 4) else -↑((D + 1) / 4)

/-- Explicit hypotheses needed to apply the algebraic theorem to determinant tables.
The topological origins of the mixed difference and the graph-bracket evaluation
are outside this formalization. Neither input hypothesis states reconstruction. -/
structure Represents (A : ι → ι → Bool) (x : ι → Bool) (D : Finset ι → ℕ) : Prop where
  valid : Pairs.Valid A x (code ∘ D)
  bracket : ∀ s, (↑(D s) : ℤ) ^ 2 = squared A (switched x s)

variable {B : ι → ι → Bool} {D E : Finset ι → ℕ} {r : ι}
/-- Equal short readings force equal tables even with different presentations. -/
theorem reconstruct (v : Represents A x D) (w : Represents B y E)
    (a : Pairs.Agree r (code ∘ D) (code ∘ E)) : D = E := by sorry
end Knot.Bracket

namespace Knot.Cut
open Finset
/-- Binary field. -/
abbrev Bit := ZMod 2
/-- Residue ring of the four-valued reading. -/
abbrev Four := ZMod 4
/-- Reduction modulo two. -/
def red : Four →+* Bit := ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
variable {ι : Type*}
variable [Fintype ι]
/-- Expanded equation for the idempotence of A + diag(p) over the binary field. -/
def Completion (A : ι → ι → Bit) (p : ι → Bit) : Prop :=
  ∀ i j, (∑ k, A i k * A k j) = A i j + A i j * p j + p i * A i j
end Knot.Cut

namespace Knot.Readings
open Knot.Cut Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- Indicator function of the switches. -/
def mask (s : Finset ι) (i : ι) : Bit := if i ∈ s then 1 else 0
end Knot.Readings

namespace Knot.Count
open Module LinearMap
/-- The field of two elements. -/
abbrev F := ZMod 2
variable {ι : Type} [Fintype ι]
/-- Interlacement map over the binary field. -/
def adj (A : ι → ι → F) : (ι → F) →ₗ[F] (ι → F) where
  toFun x i := ∑ j, A i j * x j
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by funext i; simp [Finset.mul_sum, mul_left_comm]

/-- Sign-difference map. Its kernel consists of the functions constant along edges. -/
def edges (A : ι → ι → F) : (ι → F) →ₗ[F] (ι → ι → F) where
  toFun x i j := A i j * (x i - x j)
  map_add' x y := by funext i j; simp; ring
  map_smul' c x := by funext i j; simp; ring

/-- Binary rank of adjacency. -/
def rho (A : ι → ι → F) := finrank F (adj A).range
/-- Dimension of the edge-difference kernel. -/
def blocks (A : ι → ι → F) := finrank F (edges A).ker
/-- Residual exponent with natural subtraction. -/
def cost (A : ι → ι → F) := Fintype.card ι - rho A - blocks A
end Knot.Count

namespace Knot.Components
open Knot.Count Module
variable {ι : Type} (A : ι → ι → F)
/-- Equivalence generated by a single step along an edge. -/
def connected : Setoid ι := Relation.EqvGen.setoid (fun i j => A i j = 1)

/-- Vertices modulo connectivity. -/
abbrev Component := Quotient (connected A)
end Knot.Components

namespace Knot.Response
open Count Readings
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- All magnitudes after switching the indicated sites. -/
def full (D : (ι → F) → ℕ) (x : ι → F) (s : Finset ι) := D (x + mask s)
/-- The reduced normalized reading at a switch set. -/
def low (D : (ι → F) → ℕ) (x : ι → F) (s : Finset ι) :=
  Cut.red (Bracket.code (full D x s))

/-- Boolean adjacency of entries equal to one. -/
def graph (A : ι → ι → F) := fun i j => decide (A i j = 1)
/-- Boolean encoding of the binary sign vector. -/
def sign (x : ι → F) := fun i => decide (x i = 1)

/-- A single classical shadow supplies the ambient data for all choices of signs.
The equations required of that input are explicit in Bracket.Represents. -/
def Presented (A : ι → ι → F) (D : (ι → F) → ℕ) : Prop :=
  ∀ x, Bracket.Represents (graph A) (sign x) (full D x)
end Knot.Response

namespace Knot.Short
open Count Response Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- Equality only on short switch sets avoiding r. -/
def agree (r : ι) (a b : Finset ι → F) : Prop := ∀ s, r ∉ s → s.card ≤ 2 → a s = b s
end Knot.Short

namespace Knot.OffRoot
open Count Response Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- A function of the reported magnitudes only, requiring no sign vector. -/
def extra (t : Finset ι → ℕ) (i j : ι) : F :=
  if Pairs.readPair (Bracket.code ∘ t) i j = -1 then 1 else 0
end Knot.OffRoot

namespace Knot.Family
open Knot.Cut
/-- The two distinguished vertices are joined precisely when the number of
ordinary vertices is odd. Each ordinary vertex is joined to both of them. -/
def A (ι : Type) [Fintype ι] : Option (Option ι) → Option (Option ι) → ZMod 2
  | none, none => 0
  | some none, some none => 0
  | none, some none => Fintype.card ι
  | some none, none => Fintype.card ι
  | some (some _), some (some _) => 0
  | _, _ => 1

/-- Diagonal completion for the two-hub graph. -/
def p (ι : Type) [Fintype ι] : Option (Option ι) → ZMod 2
  | none => 1 + (Fintype.card ι : ZMod 2)
  | some none => 1 + (Fintype.card ι : ZMod 2)
  | some (some _) => 0
end Knot.Family

namespace Knot.Witness
open Knot.Cut Finset
/-- Two distinguished sites plus the ordinary class. -/
abbrev V (ι : Type) := Option (Option ι)

/-- Send a one bit to minus one and zero to plus one. -/
def sign (a : Bit) : ℤ := if a = 1 then -1 else 1
/-- Sum of signed ordinary entries. -/
def Z (ι : Type) [Fintype ι] (x : V ι → Bit) : ℤ :=
  ∑ k : ι, sign (x (some (some k)))

/-- Parity of the ordinary class, lifted to an integer. -/
def delta (ι : Type) [Fintype ι] : ℤ := ((Fintype.card ι : Bit).val : ℤ)

/-- Signed lift. In even cardinality this is 1 − (X+Y)Z.
In odd cardinality it is −(XY+(X+Y)Z). -/
def L (ι : Type) [Fintype ι] (x : V ι → Bit) : ℤ :=
  1 - delta ι * (1 + sign (x none) * sign (x (some none))) -
    (sign (x none) + sign (x (some none))) * Z ι x

/-- Absolute value of the signed lift. -/
def D (ι : Type) [Fintype ι] (x : V ι → Bit) : ℕ := (L ι x).natAbs
end Knot.Witness

namespace Knot.FamilyConway
/-- Two distinguished sites plus m ordinary sites. -/
abbrev Site (m : ℕ) := Option (Option (Fin m))
end Knot.FamilyConway

namespace Knot
/-- The sharp example has m+1 ordinary and two distinguished sites. -/
abbrev Site (m : ℕ) := FamilyConway.Site (m+1)
/-- Absolute signed lift for the two-hub example. -/
def magnitude (m : ℕ) := Witness.D (Fin (m+1))
end Knot

namespace Knot.Protocol
open Count Response Module
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : ι → ι → F} {D : (ι → F) → ℕ} {p : ι → F}
/-- All full tables with the given short low record, across presentations. -/
def fits (r : ι) (b : Finset ι → F) : Set (Finset ι → ℕ) :=
  {t | ∃ (B : ι → ι → F) (E : (ι → F) → ℕ) (y : ι → F),
    Presented B E ∧ Short.agree r (low E y) b ∧ full E y = t}
/-- Allowed supplementary observables are signs of mixed differences on edges
that avoid the designated site. -/
abbrev Edge (A : ι → ι → F) (r : ι) :=
  {ij : ι × ι // ij.1 ≠ r ∧ ij.2 ≠ r ∧ A ij.1 ij.2 = 1}

/-- Read each selected edge bit in order. -/
def observe {r : ι} (g : Fin (cost A) → Edge A r) (t : Finset ι → ℕ) : Fin (cost A) → F :=
  fun l => OffRoot.extra t (g l).val.1 (g l).val.2

/-- The low record leaves exactly this many distinct tables. The completion
belongs only to the reference system. Subtractions in the exponent are natural. -/
theorem short_fibre (hp : Cut.Completion A p) (hd : Presented A D) (r : ι) (x : ι → F) :
    Nat.card (fits r (low D x)) = 2 ^ cost A ∧
    cost A = Fintype.card ι - rho A - Nat.card (Components.Component A) ∧
    cost A ≤ Fintype.card ι - 3 := by sorry

/-- A single list of edges independent of x separates every short fibre. -/
theorem optimal_selection (hp : Cut.Completion A p) (hd : Presented A D) (r : ι) :
    ∃ g : Fin (cost A) → Edge A r, ∀ x,
      Set.InjOn (observe g) (fits r (low D x)) := by sorry

/-- No shorter fixed-length binary encoding, even one with arbitrary bits. -/
theorem minimum (hp : Cut.Completion A p) (hd : Presented A D) (r : ι) (x : ι → F) (l : ℕ) :
    Nonempty (↥(fits r (low D x)) ↪ (Fin l → F)) ↔ cost A ≤ l := by sorry

/-- Every size m+3 attains the upper bound at all x and every omitted site. -/
theorem exact_sharpness (m : ℕ) :
    Fintype.card (Site m) = m+3 ∧
    Presented (Family.A (Fin (m+1))) (magnitude m) ∧
    Cut.Completion (Family.A (Fin (m+1))) (Family.p (Fin (m+1))) ∧
    rho (Family.A (Fin (m+1))) = 2 ∧
    Nat.card (Components.Component (Family.A (Fin (m+1)))) = 1 ∧
    cost (Family.A (Fin (m+1))) = m ∧
    ∀ (r : Site m) (x : Site m → F),
      Nat.card (fits r (low (magnitude m) x)) = 2 ^ m := by sorry
end Knot.Protocol

namespace Knot.Cut
/-- Nonnegative representative lifted from the binary field. -/
def lift (x : Bit) : Four := (x.val : Four)
variable {ι : Type*} [Fintype ι]
/-- Binary kernel of adjacency. -/
def Kernel (A : ι → ι → Bit) (v : ι → Bit) : Prop :=
  ∀ i, (∑ j, A i j * v j) = 0

/-- Size modulo four of the cut from the support of v to its complement. -/
def cut (A : ι → ι → Bit) (v : ι → Bit) : Four :=
  ∑ i, ∑ j, lift (A i j) * lift (v i) * (1 - lift (v j))
end Knot.Cut

namespace Knot.Drift
open Count Response
variable {ι : Type} [Fintype ι]
/-- Lose one bit precisely if a kernel vector cuts a nonmultiple of four edges. -/
def delta (A : ι → ι → F) : ℕ := by
  exact @ite ℕ (∃ v : ι → F, Cut.Kernel A v ∧ Cut.cut A v ≠ 0)
    (Classical.propDecidable _) 1 0

/-- The correction is at most one bit. -/
theorem delta_le_one (A : ι → ι → F) : delta A ≤ 1 := by sorry

variable {A : ι → ι → F} {D : (ι → F) → ℕ} [DecidableEq ι]
/-- Two starts agree at every low entry precisely for these graph periods. -/
theorem low_iff (hd : Presented A D) (u v : ι → F) :
    low D u = low D v ↔ Cut.Kernel A (u - v) ∧ Cut.cut A (u - v) = 0 := by sorry
end Knot.Drift

namespace Knot.Corrected
open Count Response
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : ι → ι → F} {D : (ι → F) → ℕ}

/-- Subtracting the correction never requires truncation for a presented system. -/
theorem delta_le_cost (hd : Presented A D) : Drift.delta A ≤ cost A := by sorry

/-- Exact short count among all presentations without assuming a completion. -/
theorem short_count (hd : Presented A D) (r : ι) (x : ι → F) :
    Nat.card (Protocol.fits r (low D x)) = 2 ^ (cost A - Drift.delta A) := by sorry

/-- A single off-root choice works at every start with the corrected length. -/
theorem optimal_selection (hd : Presented A D) (r : ι) :
    ∃ g : Fin (cost A - Drift.delta A) → Protocol.Edge A r,
      ∀ x, Set.InjOn (fun (t : Finset ι → ℕ) l =>
        OffRoot.extra t (g l).val.1 (g l).val.2) (Protocol.fits r (low D x)) := by sorry

/-- Necessity and sufficiency among arbitrary fixed-length encodings. -/
theorem minimum (hd : Presented A D) (r : ι) (x : ι → F) (l : ℕ) :
    Nonempty (↥(Protocol.fits r (low D x)) ↪ (Fin l → F)) ↔
      cost A - Drift.delta A ≤ l := by sorry
end Knot.Corrected

namespace Octahedron
/-- The octahedral graph, with opposite vertices paired consecutively. -/
def mat (i j : Fin 6) : ZMod 2 := if i.val / 2 = j.val / 2 then 0 else 1

/-- Half the sum of the signs on one opposite pair. -/
def pair (x : Fin 6 → ZMod 2) (i j : Fin 6) : ℤ := 1 - (x i).val - (x j).val

/-- Absolute value of the six-site signed lift. -/
def mag (x : Fin 6 → ZMod 2) : ℕ :=
  let a := pair x 0 1
  let b := pair x 2 3
  let c := pair x 4 5
  (1 - 4 * (a*b + a*c + b*c)).natAbs

/-- All representation laws hold, yet there is no diagonal completion. -/
theorem counterexample :
    Knot.Response.Presented mat mag ∧ ¬ ∃ p, Knot.Cut.Completion mat p := by sorry
end Octahedron

namespace Octahedron
open Knot
/-- Three uncorrected bits, one bit of correction, four tables at every start. -/
theorem actual_fibre :
    Count.cost mat = 3 ∧ Drift.delta mat = 1 ∧
    ∀ (r : Fin 6) (x : Fin 6 → Count.F),
      Nat.card (Protocol.fits r (Response.low mag x)) = 4 := by sorry
end Octahedron
