module

public import Knot.Bracket
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# From integer Conway data to the quaternary mixed difference

Here the even Conway polynomial, one- and two-smoothing coefficient families,
and the two ordered visit positions per site are input data. We require the
coefficient skein equations, the component rule for smoothing, normalization,
mirror symmetry and the determinant evaluation. We do not construct the
polynomials from planar diagrams. No mixed-difference or row-sum formula
is assumed.
-/

namespace Knot.Conway

open Knot.Bracket

/-- Evaluation of the even terms at 2i. The bound b allows b further terms
beyond the constant and quadratic ones. Zero padding is allowed. -/
def evaluation (b : ℕ) (c : ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.range (2 + b), (-4 : ℤ)^k * c (2*k)

theorem evaluation_split (b : ℕ) (c : ℕ → ℤ) (h : c 0 = 1) :
    ∃ t : ℤ, evaluation b c = 1 - 4 * c 2 + 16 * t := by
  refine ⟨∑ k ∈ Finset.range b, (-4 : ℤ)^k * c (2 * (2+k)), ?_⟩
  unfold evaluation
  rw [Finset.sum_range_add, Finset.mul_sum]
  have hl : (∑ k ∈ Finset.range 2, (-4 : ℤ)^k * c (2*k)) = 1 - 4 * c 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [h]
    ring
  rw [hl]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_add]
  ring

/-- Sign selection is forced by the residue class. Covers negative evaluations. -/
theorem normalize (z c t : ℤ) (h : z = 1 - 4*c + 16*t) :
    code z.natAbs = -(c : ZMod 4) := by
  have hz : (if z.natAbs % 4 = 1 then (((z.natAbs - 1) / 4 : ℕ) : ℤ)
      else -(((z.natAbs + 1) / 4 : ℕ) : ℤ)) = -c + 4*t := by split <;> omega
  have cast := congrArg (fun n : ℤ => (n : ZMod 4)) hz
  have z4 : (4 : ZMod 4) = 0 := by decide
  simpa only [code, apply_ite, Int.cast_add, Int.cast_neg, Int.cast_mul,
    Int.cast_ofNat, z4, zero_mul, add_zero, Int.cast_natCast] using cast

theorem code_evaluation (b : ℕ) (c : ℕ → ℤ) (h : c 0 = 1) :
    code (evaluation b c).natAbs = -(c 2 : ZMod 4) := by
  obtain ⟨t, ht⟩ := evaluation_split b c h
  exact normalize _ _ t ht

def sign (x : Bool) : ℤ := if x then -1 else 1

variable {ι : Type}

/-- An ordered representation of the two visits to each site. The labels
need not be ordered. The cut in the circular record is arbitrary. -/
structure Visits (ι : Type) where
  left : ι → ℕ
  right : ι → ℕ
  ordered : ∀ i, left i < right i
  distinct : Function.Injective (fun p : ι × Bool =>
    if p.2 then right p.1 else left p.1)

/-- After smoothing at i, two arcs have become two circles. The first one
contains the visits strictly between the two occurrences of i. -/
def Visits.arc (p : Visits ι) (i : ι) (k : ℕ) : Bool :=
  decide (p.left i < k ∧ k < p.right i)

def Visits.alternate (p : Visits ι) (i j : ι) : Bool :=
  p.arc i (p.left j) ^^ p.arc i (p.right j)

/-- The second smoothing joins the two circles if its visits belong to
different arcs and splits one of them otherwise. -/
def Visits.components (p : Visits ι) (i j : ι) : ℕ :=
  if p.arc i (p.left j) = p.arc i (p.right j) then 3 else 1

theorem Visits.loopless (p : Visits ι) (i : ι) : p.alternate i i = false := by
  simp [Visits.alternate, Visits.arc]

theorem weight_of_components (p : Visits ι) (i j : ι) (u v : Bool) :
    ((sign u * (sign v * (if p.components i j = 1 then (1 : ℤ) else 0)) : ℤ) : ZMod 4)
    = Pairs.weight (p.alternate i j) u v := by
  have localRule : ∀ a b u v : Bool,
      ((sign u * (sign v * (if (if a = b then 3 else 1 : ℕ) = 1 then
      (1 : ℤ) else 0)) : ℤ) : ZMod 4) = Pairs.weight (a ^^ b) u v := by decide
  exact localRule _ _ _ _

variable [Fintype ι] [DecidableEq ι]

/-- A skein witness for the table of magnitudes D. The witness records
the identities used, with no graph-bracket property or reconstruction law. -/
structure Data (A : ι → ι → Bool) (x : ι → Bool) (D : Finset ι → ℕ) where
  visits : Visits ι
  graph : A = visits.alternate
  bound : ℕ
  c : Finset ι → ℕ → ℤ
  smooth : Finset ι → ι → ℕ → ℤ
  twice : Finset ι → ι → ι → ℕ → ℤ
  constant : ∀ s, c s 0 = 1
  eval : ∀ s, D s = (evaluation bound (c s)).natAbs
  mirror : ∀ s k, c sᶜ (2*k) = c s (2*k)
  skein : ∀ s i, i ∉ s → ∀ k, c s (k+1) - c (insert i s) (k+1) = sign (x i) * smooth s i k
  skeinSmooth : ∀ s i j, i ≠ j → i ∉ s → j ∉ s → ∀ k,
    smooth s i (k+1) - smooth (insert j s) i (k+1) = sign (x j) * twice s i j k
  normalized : ∀ s i j, i ≠ j → i ∉ s → j ∉ s →
    twice s i j 0 = if visits.components i j = 1 then 1 else 0

variable {A B : ι → ι → Bool} {x y : ι → Bool} {D E : Finset ι → ℕ} {r : ι}

theorem reading (v : Data A x D) (s : Finset ι) :
    code (D s) = -(v.c s 2 : ZMod 4) := by
  rw [v.eval]
  exact code_evaluation _ _ (v.constant s)

/-- No dependence on other switches survives two applications of the skein equation. -/
theorem twice_mixed (v : Data A x D) (s : Finset ι) (i j : ι)
    (ne : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    (v.c s 2 - v.c (insert i s) 2) -
      (v.c (insert j s) 2 - v.c (insert i (insert j s)) 2) =
    sign (x i) * (sign (x j) * (if v.visits.components i j = 1 then 1 else 0)) := by
  have hij : i ∉ insert j s := by simp [ne, hi]
  rw [v.skein s i hi 1, v.skein (insert j s) i hij 1, ← mul_sub,
    v.skeinSmooth s i j ne hi hj 0, v.normalized s i j ne hi hj]

theorem valid (v : Data A x D) : Pairs.Valid A x (code ∘ D) := by
  constructor
  · rw [v.graph]
    exact v.visits.loopless
  · intro s
    simp only [Function.comp_apply, reading v]
    rw [v.mirror s 1]
  · intro s i j ne hi hj
    simp only [Function.comp_apply, reading v]
    unfold Pairs.coeff
    rw [congrFun (congrFun v.graph i) j, ← weight_of_components, ← twice_mixed v s i j ne hi hj]
    simp only [Int.cast_sub]
    abel

/-- The two topological input interfaces suffice for full reconstruction. -/
theorem reconstruct (v : Data A x D) (w : Data B y E)
    (vd : ∀ s, (↑(D s) : ℤ)^2 = squared A (switched x s))
    (we : ∀ s, (↑(E s) : ℤ)^2 = squared B (switched y s))
    (a : Pairs.Agree r (code ∘ D) (code ∘ E)) : D = E :=
  Bracket.reconstruct ⟨valid v, vd⟩ ⟨valid w, we⟩ a

end Knot.Conway
