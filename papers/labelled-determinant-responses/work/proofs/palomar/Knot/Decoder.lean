module

public import Knot.Conway
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section


/-!
# Explicit finite decoder

This is a reference algorithm for exact inputs. It enumerates sign vectors and
bracket states, so its purpose is a clear correctness proof, not efficiency.
Its only data are the site type, a distinguished site, and quaternary readings
at the empty set, singletons and unordered pairs avoiding that site.
-/

namespace Knot.Decoder

open Knot.Bracket

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Set every unprobed entry to zero before reconstruction. -/
def restrict (r : ι) (h : Finset ι → ZMod 4) (s : Finset ι) : ZMod 4 :=
  if r ∉ s ∧ s.card ≤ 2 then h s else 0

omit [Fintype ι] in
theorem restrict_agrees (r : ι) (h : Finset ι → ZMod 4) :
    Pairs.Agree r (restrict r h) h := by
  constructor
  · simp [restrict]
  · intro i hi
    simp [restrict, Ne.symm hi]
  · intro i j hi hj ne
    simp [restrict, Ne.symm hi, Ne.symm hj, Finset.card_pair ne]

def graph (c : ι → ι → ZMod 4) (i j : ι) : Bool := decide (c i j ≠ 0)

omit [Fintype ι] [DecidableEq ι] in
theorem graph_coeff (A : ι → ι → Bool) (x : ι → Bool) :
    graph (Pairs.coeff A x) = A := by
  funext i j
  exact (show ∀ a u v : Bool, decide (Pairs.weight a u v ≠ 0) = a by decide)
    (A i j) (x i) (x j)

/-- Return the largest magnitude among all consistent sign assignments.
All give the same answer for promised data, and at least one exists. -/
def fromCoeff (c : ι → ι → ZMod 4) (s : Finset ι) : ℕ :=
  let a := graph c
  let candidates := Finset.univ.filter (fun x : ι → Bool => Pairs.coeff a x = c)
  candidates.sup (fun x => (squared a (switched x s)).toNat.sqrt)

def decode (r : ι) (h : Finset ι → ZMod 4) : Finset ι → ℕ :=
  fromCoeff (Pairs.reconstruct r h)

/-- Even if passed a larger table, the decoder uses only the abbreviated probes. -/
theorem depends_only {r : ι} {h g : Finset ι → ZMod 4} (a : Pairs.Agree r h g) :
    decode r h = decode r g :=
  congrArg fromCoeff (Pairs.reconstruct_congr a)

variable {A : ι → ι → Bool} {x : ι → Bool} {D : Finset ι → ℕ}

theorem fromCoeff_correct (v : Represents A x D) (s : Finset ι) :
    fromCoeff (Pairs.coeff A x) s = D s := by
  unfold fromCoeff
  rw [graph_coeff]
  let f : (ι → Bool) → ℕ := fun y => (squared A (switched y s)).toNat.sqrt
  let S := Finset.univ.filter (fun y : ι → Bool => Pairs.coeff A y = Pairs.coeff A x)
  change S.sup f = D s
  have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have same (y : ι → Bool) (hy : y ∈ S) : f y = D s := by
    have e := (Finset.mem_filter.mp hy).2
    have hm : Blockwise A (fun i => y i ^^ x i) := by
      intro i j a
      exact (Pairs.weight_inj _ _ _ _ _ _ (congrFun (congrFun e i) j)).2 a
    unfold f
    rw [switched_invariant hm, ← v.bracket, ← Nat.cast_pow, Int.toNat_natCast, pow_two,
      Nat.sqrt_eq]
  apply le_antisymm
  · exact Finset.sup_le_iff.mpr fun y hy => (same y hy).le
  · exact (same x hx).ge.trans (Finset.le_sup hx)

/-- A finite algorithm for every integer determinant under the two input laws. -/
theorem correct (v : Represents A x D) (r : ι) :
    decode r (restrict r (code ∘ D)) = D := by
  rw [depends_only (restrict_agrees r (code ∘ D))]
  unfold decode
  rw [Pairs.reconstruct_eq v.valid]
  exact funext (fromCoeff_correct v)

/-- The explicit decoder with integer skein data and the bracket evaluation as inputs. -/
theorem conway_correct (r : ι) (v : Conway.Data A x D)
    (vd : ∀ s, (↑(D s) : ℤ)^2 = squared A (switched x s)) :
    decode r (restrict r (code ∘ D)) = D :=
  correct ⟨Conway.valid v, vd⟩ r

end Knot.Decoder
