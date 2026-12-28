module
public import Mathlib.Algebra.Field.ZMod

public import Knot.Pairs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section


/-!
# The squared graph bracket at the determinant evaluation

At the determinant evaluation only the states with trivial binary kernel
survive. The real part of a product of one surviving weight and the conjugate
of another is 1, 0, -1, 0 according to the difference of Hamming distances
modulo four. Summing over ordered pairs gives the squared magnitude.

The result below proves invariance of this explicit *integer* sum under
componentwise sign reversal. It does not assume that invariance as a property
of the input, or that a connected component partition has been computed.

The bridge from a classical drawing to the two topological identities
and the equality with this sum is stated in `Represents`.
-/

namespace Knot.Bracket

variable {ι : Type}

def bit (a : Bool) : ZMod 2 := if a then 1 else 0

/-- A mask selects whole graph components when it is constant on every edge. -/
def Blockwise (A : ι → ι → Bool) (m : ι → Bool) : Prop :=
  ∀ i j, A i j = true → m i = m j

/-- The state-pair permutation exchanges the two diagonal entries on each
selected vertex. -/
def exchange (m : ι → Bool) (p : (ι → Bool) × (ι → Bool)) :
    (ι → Bool) × (ι → Bool) :=
  (fun i => if m i then p.2 i else p.1 i, fun i => if m i then p.1 i else p.2 i)

theorem exchange_twice (m : ι → Bool) (p : (ι → Bool) × (ι → Bool)) :
    exchange m (exchange m p) = p := by
  apply Prod.ext <;> funext i <;> cases hm : m i <;> simp [exchange, hm]

def exchangeEquiv (m : ι → Bool) : ((ι → Bool) × (ι → Bool)) ≃ ((ι → Bool) × (ι → Bool)) :=
  ⟨exchange m, exchange m, exchange_twice m, exchange_twice m⟩

/-- The negative sign of the imaginary unit is immaterial in its real part. -/
def realPhase (k : ZMod 4) : ℤ :=
  if k = 0 then 1 else if k = 2 then -1 else 0

def delta (a b z : Bool) : ZMod 4 :=
  (if a ^^ z then 1 else 0) - (if b ^^ z then 1 else 0)

theorem delta_exchange : ∀ a b x y : Bool,
    delta a b x = delta (if x ^^ y then b else a) (if x ^^ y then a else b) y := by
  decide

variable [Fintype ι]

/-- Kernel of the interlacement matrix over the two-element field
after placing the state d on its diagonal. -/
def inKernel (A : ι → ι → Bool) (d : ι → Bool) (v : ι → ZMod 2) : Prop :=
  ∀ i, (∑ j, bit (A i j) * v j) + bit (d i) * v i = 0

def regular (A : ι → ι → Bool) (d : ι → Bool) : Prop :=
  ∀ v : ι → ZMod 2, inKernel A d v → ∀ i, v i = 0

variable {A : ι → ι → Bool} {m x y : ι → Bool}

/-- Restrict a kernel vector to a union of components. Outside that region
the target diagonal may change arbitrarily. -/
theorem kernel_restrict (hm : Blockwise A m) (b : Bool)
    {d e : ι → Bool} (hd : ∀ i, m i = b → d i = e i)
    {v : ι → ZMod 2} (hv : inKernel A d v) :
    inKernel A e (fun i => if m i = b then v i else 0) := by
  intro i
  have sums : (∑ j, bit (A i j) * (if m j = b then v j else 0)) =
      ∑ j, bit (A i j) * (if m i = b then v j else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    cases h : A i j with
    | false => simp [bit]
    | true => rw [hm i j h]
  rw [sums]
  by_cases hi : m i = b
  · simpa [hi, ← hd i hi] using hv i
  · simp [hi]

theorem regular_paste (hm : Blockwise A m)
    {d e : ι → Bool} (hd : regular A d) (he : regular A e) :
    regular A (fun i => if m i then e i else d i) := by
  intro v hv i
  cases hi : m i with
  | false =>
    have k := kernel_restrict hm false (e := d) (fun j hj => by simp [hj]) hv
    simpa [hi] using hd _ k i
  | true =>
    have k := kernel_restrict hm true (e := e) (fun j hj => by simp [hj]) hv
    simpa [hi] using he _ k i

/-- Both old states survive if and only if both new states survive. -/
theorem regular_exchange (hm : Blockwise A m) (p : (ι → Bool) × (ι → Bool)) :
    (regular A p.1 ∧ regular A p.2) ↔
    (regular A (exchange m p).1 ∧ regular A (exchange m p).2) := by
  have step : ∀ q : (ι → Bool) × (ι → Bool), regular A q.1 ∧ regular A q.2 →
      regular A (exchange m q).1 ∧ regular A (exchange m q).2 :=
    fun _ h => ⟨regular_paste hm h.1 h.2, regular_paste hm h.2 h.1⟩
  exact ⟨step p, fun h => by simpa only [exchange_twice] using step _ h⟩

variable [DecidableEq ι]

instance regularDecidable (A : ι → ι → Bool) (d : ι → Bool) : Decidable (regular A d) := by
  unfold regular inKernel
  infer_instance

def contribution (A : ι → ι → Bool) (x : ι → Bool) (p : (ι → Bool) × (ι → Bool)) : ℤ :=
  if regular A p.1 ∧ regular A p.2 then realPhase (∑ i, delta (p.1 i) (p.2 i) (x i)) else 0

def squared (A : ι → ι → Bool) (x : ι → Bool) : ℤ :=
  ∑ p : (ι → Bool) × (ι → Bool), contribution A x p

theorem squared_invariant (hm : Blockwise A (fun i => x i ^^ y i)) :
    squared A x = squared A y := by
  apply Fintype.sum_equiv (exchangeEquiv (fun i => x i ^^ y i))
  intro p
  change contribution A x p = contribution A y (exchange _ p)
  unfold contribution
  have e := regular_exchange hm p
  split
  next ok =>
    rw [ite_eq_left (e.mp ok)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => delta_exchange (p.1 i) (p.2 i) (x i) (y i)
  next bad =>
    rw [ite_eq_right (mt e.mpr bad)]

def switched (x : ι → Bool) (s : Finset ι) : ι → Bool :=
  fun i => x i ^^ decide (i ∈ s)

theorem switched_invariant (hm : Blockwise A (fun i => x i ^^ y i)) (s : Finset ι) :
    squared A (switched x s) = squared A (switched y s) := by
  apply squared_invariant
  intro i j h
  have cancel : ∀ a b t : Bool, ((a ^^ t) ^^ (b ^^ t)) = (a ^^ b) := by decide
  simp only [switched, cancel]
  exact hm i j h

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

theorem table_eq (v : Represents A x D) (w : Represents A y E)
    (hm : Blockwise A (fun i => x i ^^ y i)) : D = E := by
  funext s
  have e := (v.bracket s).trans ((switched_invariant hm s).trans (w.bracket s).symm)
  apply (Nat.pow_left_inj (n := 2) (by decide)).mp
  apply Int.ofNat_inj.mp
  simpa only [Nat.cast_pow] using e

/-- Any two represented tables agreeing in the abbreviated four-way probes
agree in all integer magnitudes, including switches through the omitted site. -/
theorem reconstruct (v : Represents A x D) (w : Represents B y E)
    (a : Pairs.Agree r (code ∘ D) (code ∘ E)) : D = E := by
  obtain ⟨_,ab,hm⟩ := Pairs.recover v.valid w.valid a
  subst B
  exact table_eq v w hm

/-- Complete ambiguity criterion, independent of whether the vertex type is empty. -/
theorem table_eq_iff (v : Represents A x D) (w : Represents A y E) :
    D = E ↔ ∀ i j, A i j = true → (x i ^^ y i) = (x j ^^ y j) := by
  refine ⟨?_, table_eq v w⟩
  intro eq
  subst E
  intro i j
  have agree : Pairs.Agree i (code ∘ D) (code ∘ D) :=
    ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  exact (Pairs.recover v.valid w.valid agree).2.2 i j

end Knot.Bracket
