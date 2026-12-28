module

public import Knot.World
public import Knot.ColorBridge

@[expose] public section
noncomputable section
namespace KnotRecord
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The signed quarter of the distance to 1 modulo 16. For an odd
magnitude choose its sign to give residue 1 modulo 4, then subtract 1,
divide by 4 and reduce modulo 4. -/
def reading (D : ℕ) : ZMod 4 :=
  if D % 4 = 1 then ↑((D - 1) / 4) else -↑((D + 1) / 4)

/-- The two positions of each label form a double occurrence word.
An idempotent diagonal completion of its binary interlacement matrix
is required. At each switch set, u and o are the under and over times.
The arc entering time k is labelled by the last preceding underpass,
wrapping at the cut. The absolute determinant deletes row and column r
from the Fox matrix, with repeated coefficients added. -/
def IsTable (r : ι) (D : Finset ι → ℕ) : Prop :=
  ∃ (L R : ι → ℕ) (d : ι → ZMod 2) (v : ι → Bool),
    (∀ i, L i < R i) ∧
    Function.Injective (fun x : ι × Bool => if x.2 then R x.1 else L x.1) ∧
    (let between := fun i k => decide (L i < k ∧ k < R i)
     let A := fun i j => if between i (L j) ^^ between i (R j) then (1 : ZMod 2) else 0
     ∀ i j, (∑ k, A i k * A k j) = A i j + A i j * d j + d i * A i j) ∧
    ∀ s : Finset ι,
      let w := fun i => v i ^^ decide (i ∈ s)
      let u := fun i => if w i then R i else L i
      let o := fun i => if w i then L i else R i
      ∃ a : ℕ → ι,
        (∀ k, (u (a k) < k ∧ ∀ j, u j < k → u j ≤ u (a k)) ∨
          ((∀ j, k ≤ u j) ∧ ∀ j, u j ≤ u (a k))) ∧
        let e := fun i j : ι => if i = j then (1 : ℤ) else 0
        D s = (Matrix.of fun i j : {i : ι // i ≠ r} =>
          e (a (o i)) j + e (a (o i)) j - e (a (u i)) j - e i j).det.natAbs

/-- All distinct determinant tables matching the low bit on the empty
set, singles and pairs avoiding r. The underlying word can vary. -/
def alternatives (r : ι) (D : Finset ι → ℕ) : Set (Finset ι → ℕ) :=
  {E | IsTable r E ∧ ∀ s, r ∉ s → s.card ≤ 2 →
    ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (reading (E s)) =
    ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (reading (D s))}

open Knot

theorem raw_iff (r : ι) (D : Finset ι → ℕ) :
    IsTable r D ↔ ∃ (g : Drawing ι) (v : ι → Bool), g.table v = D := by
  constructor
  · rintro ⟨L,R,d,v,lt,inj,h,q⟩
    let p : Conway.Visits ι := ⟨L,R,lt,inj⟩
    obtain ⟨o,ho⟩ := (Drawing.realizable_iff p).mpr ⟨d,h⟩
    let g : Drawing ι := ⟨p,o,ho⟩
    refine ⟨g,v,?_⟩
    funext s
    let w := fun i => v i ^^ decide (i ∈ s)
    obtain ⟨a,hp,eq⟩ := q s
    have ha : a = Wir.arc p w r := funext fun k =>
      Wir.previous_unique p w (hp k) (Wir.previous p w r k)
    rw [ha] at eq
    refine (Dehn.three g w r r).1.trans ?_
    simp only [Wir.fox,Wir.column,Equiv.swap_self,Equiv.refl_apply]
    exact eq.symm
  rintro ⟨g,v,rfl⟩
  refine ⟨g.visits.left,g.visits.right,g.p,v,g.visits.ordered,g.visits.distinct,g.completion,?_⟩
  intro s
  let w := fun i => v i ^^ decide (i ∈ s)
  refine ⟨Wir.arc g.visits w r,Wir.previous g.visits w r,?_⟩
  have e := (Dehn.three g w r r).1
  simp only [Wir.fox,Wir.column,Equiv.swap_self,Equiv.refl_apply] at e
  exact e

theorem fiber (r : ι) (g : Drawing ι) (v : ι → Bool) :
    alternatives r (g.table v) = Drawing.possible r (g.bits v) := by
  ext E
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨f,w,rfl⟩ := (raw_iff r E).mp a
    exact ⟨f,w,h,rfl⟩
  rintro ⟨f,w,h,rfl⟩
  exact ⟨(raw_iff _ _).mpr ⟨f,w,rfl⟩,h⟩

/-- The short four-valued record determines the entire table across words. -/
theorem reconstruct (r : ι) (D E : Finset ι → ℕ) (h : IsTable r D) (k : IsTable r E)
    (same : ∀ s, r ∉ s → s.card ≤ 2 → reading (D s) = reading (E s)) : D = E := by
  obtain ⟨g,v,rfl⟩ := (raw_iff _ _).mp h
  obtain ⟨f,w,rfl⟩ := (raw_iff _ _).mp k
  have e : Decoder.restrict r (Bracket.code ∘ g.table v) =
      Decoder.restrict r (Bracket.code ∘ f.table w) := by
    funext s
    unfold Decoder.restrict
    split
    · next a => exact same s a.1 a.2
    · rfl
  exact (g.reconstruction v r).symm.trans
    ((congrArg (Decoder.decode r) e).trans (f.reconstruction w r))

/-- One bit per short reading leaves at most two to the n−3 distinct tables. -/
theorem upper (r : ι) (D : Finset ι → ℕ) (h : IsTable r D) :
    Nat.card (alternatives r D) ≤ 2 ^ (Fintype.card ι - 3) := by
  obtain ⟨g,v,rfl⟩ := (raw_iff _ _).mp h
  rw [fiber]
  exact g.upper v r

/-- Every size m+3 attains the bound, for any choice of the omitted label.
Two extra labels are added to Fin (m+1) via Option. -/
theorem sharp (m : ℕ) (r : Option (Option (Fin (m+1)))) :
    ∃ D, IsTable r D ∧ Nat.card (alternatives r D) = 2 ^ m ∧
      ∀ l : ℕ, Nonempty (↥(alternatives r D) ↪ (Fin l → ZMod 2)) ↔ m ≤ l := by
  let v : Option (Option (Fin (m+1))) → Bool := fun _ => false
  refine ⟨(Drawing.extremal m).table v,(raw_iff _ _).mpr ⟨_,v,rfl⟩,?_⟩
  rw [fiber]
  exact (Drawing.sharp m v r).2

end KnotRecord
