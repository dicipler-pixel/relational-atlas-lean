module
public import RecordSolution
public import Contrast

@[expose] public section
noncomputable section
namespace Knot.Atlas
open Knot.Count KnotRecord
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem odd_int (z : ℤ) (h : Cut.red (z : Cut.Four) = 1) : z.natAbs % 2 = 1 := by
  rw [map_intCast] at h
  have h' : (z.natAbs : ZMod 2) = 1 := by
    by_cases e : 0 ≤ z
    · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg e,h]
    · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg (lt_of_not_ge e),Int.cast_neg,h]
      decide
  rw [← ZMod.val_natCast,h']
  decide

theorem odd_table (r : ι) (D : Finset ι → ℕ) (h : IsTable r D) (s : Finset ι) :
    D s % 2 = 1 := by
  obtain ⟨g,v,rfl⟩ := (raw_iff _ _).mp h
  exact odd_int _ (g.odd (fun i => v i ^^ decide (i ∈ s)))

def contrast (D : Finset ι → ℕ) (i j : ι) :=
  H (D ∅ * D {i,j}) (D {i} * D {j})

open Classical in
def extractBit (h : ℚ) : F := if Negative h then 1 else 0

theorem bit_extra (r : ι) (D : Finset ι → ℕ) (h : IsTable r D) (i j : ι) (hij : i ≠ j) :
    extractBit (contrast D i j) = OffRoot.extra D i j := by
  have o := odd_table r D h
  have oo (s t) : D s * D t % 2 = 1 := by rw [Nat.mul_mod, o s,o t]
  unfold extractBit contrast OffRoot.extra Pairs.readPair
  rw [ite_eq_right hij,negative_iff _ _ (oo _ _) (oo _ _),product_code _ _ (o _) (o _),
    product_code _ _ (o _) (o _),sub_add_eq_sub_sub]
  simp only [Function.comp_apply]
  split <;> simp_all only

def observe {A : ι → ι → F} {r : ι} (e : Fin (cost A) → Protocol.Edge A r)
    (t : Finset ι → ℕ) : Fin (cost A) → F :=
  fun k => extractBit (contrast t (e k).val.1 (e k).val.2)

/-- A fixed list of off-root pairs works simultaneously for every baseline of g.
On each low-bit fiber the extracted bits are both sufficient and optimal. -/
theorem optimal (g : Drawing ι) (r : ι) :
    cost g.A ≤ Fintype.card ι - 3 ∧
    ∃ e : Fin (cost g.A) → Protocol.Edge g.A r, ∀ v,
      Set.InjOn (observe e) (alternatives r (g.table v)) ∧
      ∀ l : ℕ, Nonempty (↥(alternatives r (g.table v)) ↪ (Fin l → F)) ↔ cost g.A ≤ l := by
  refine ⟨bound g.A g.symm g.loopless,?_⟩
  obtain ⟨e,he⟩ := g.select r
  refine ⟨e, fun v => ⟨?_,?_⟩⟩
  · have transfer (t) (ht : t ∈ alternatives r (g.table v)) :
        observe e t = Protocol.observe e t := by
      funext k
      apply bit_extra r t ht.1
      intro eq
      have bad := (e k).property.2.2
      rw [eq,g.loopless] at bad
      exact zero_ne_one bad
    intro t ht u hu eq
    rw [transfer t ht,transfer u hu] at eq
    rw [fiber] at ht hu
    exact he v ht hu eq
  · intro l
    rw [fiber, Components.cost_eq]
    exact g.minimum v r l

/-- Raw statement independent of the underlying labelled visit word. -/
theorem from_raw (r : ι) (D : Finset ι → ℕ) (h : IsTable r D) :
    ∃ k ≤ Fintype.card ι - 3, ∃ f : Fin k → ι × ι,
      (∀ l, (f l).1 ≠ r ∧ (f l).2 ≠ r ∧ (f l).1 ≠ (f l).2) ∧
      Set.InjOn (fun t l => extractBit (contrast t (f l).1 (f l).2)) (alternatives r D) ∧
      ∀ l, Nonempty (↥(alternatives r D) ↪ (Fin l → F)) ↔ k ≤ l := by
  obtain ⟨g,v,rfl⟩ := (raw_iff _ _).mp h
  obtain ⟨b,e,he⟩ := optimal g r
  refine ⟨_,b,fun l => (e l).val,?_,(he v).1,(he v).2⟩
  intro l
  refine ⟨(e l).property.1,(e l).property.2.1,?_⟩
  intro eq
  have bad := (e l).property.2.2
  rw [eq,g.loopless] at bad
  exact zero_ne_one bad

end Knot.Atlas
