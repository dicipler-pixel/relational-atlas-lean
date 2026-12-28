module

public import Knot.Count
public import Knot.Readings
public import Knot.Bracket

@[expose] public section


/-! Link the four-way and binary records to the dimension count. -/
noncomputable section
namespace Knot.Response
open Count Readings

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def full (D : (ι → F) → ℕ) (x : ι → F) (s : Finset ι) := D (x + mask s)
def low (D : (ι → F) → ℕ) (x : ι → F) (s : Finset ι) :=
  Cut.red (Bracket.code (full D x s))

def graph (A : ι → ι → F) := fun i j => decide (A i j = 1)
def sign (x : ι → F) := fun i => decide (x i = 1)

/-- A single classical shadow supplies the ambient data for all choices of signs.
The equations required of that input are explicit in Bracket.Represents. -/
def Presented (A : ι → ι → F) (D : (ι → F) → ℕ) : Prop :=
  ∀ x, Bracket.Represents (graph A) (sign x) (full D x)

def Identified (A : ι → ι → F) (D : (ι → F) → ℕ) : Prop :=
  ∀ x y, full D x = full D y ↔ edges A x = edges A y

omit [Fintype ι] [DecidableEq ι] in
theorem edge_iff (A : ι → ι → F) (x y : ι → F) :
    (∀ i j, graph A i j = true → (sign x i ^^ sign y i) = (sign x j ^^ sign y j)) ↔
      edges A x = edges A y := by
  have point : ∀ a b c d e : ZMod 2,
      (decide (a = 1) = true → (decide (b = 1) ^^ decide (c = 1)) =
        (decide (d = 1) ^^ decide (e = 1))) ↔ a * (b - d) = a * (c - e) := by decide
  constructor
  · intro h
    funext i j
    exact (point (A i j) (x i) (y i) (x j) (y j)).mp (h i j)
  · intro h i j
    exact (point _ _ _ _ _).mpr (congrFun (congrFun h i) j)

theorem identified_of_presented {D : (ι → F) → ℕ} {A : ι → ι → F}
    (hd : Presented A D) : Identified A D := by
  intro x y
  exact (Bracket.table_eq_iff (hd x) (hd y)).trans (edge_iff A x y)

theorem valid_of_presented {D : (ι → F) → ℕ} {A : ι → ι → F}
    (hd : Presented A D) : Valid A (Bracket.code ∘ D) := fun x => (hd x).valid

theorem edges_of_full {A : ι → ι → F} {D : (ι → F) → ℕ}
    (hv : Valid A (Bracket.code ∘ D)) (x y : ι → F)
    (e : full D x = full D y) : edges A x = edges A y := by
  apply (edge_iff _ _ _).mp
  intro i j
  have a : Pairs.Agree i (Bracket.code ∘ full D x) (Bracket.code ∘ full D y) := by
    rw [e]
    exact ⟨rfl,fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  exact (Pairs.recover (hv x) (hv y) a).2.2 i j

theorem low_iff (A : ι → ι → F) (p : ι → F) (D : (ι → F) → ℕ)
    (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (hp : Cut.Completion A p)
    (hv : Valid A (Bracket.code ∘ D)) (x y : ι → F) :
    low D x = low D y ↔ adj A x = adj A y := by
  have h := readings_iff A p (Bracket.code ∘ D) hs hz hp hv x y
  have chk : (∀ t, Cut.red (Bracket.code (D (x + t))) =
      Cut.red (Bracket.code (D (y + t)))) ↔ low D x = low D y := by
    constructor
    · intro a; funext s; exact a (mask s)
    · intro e t
      let s := Finset.univ.filter (fun i => t i = 1)
      have em : mask s = t := by
        funext i
        simp only [mask, s, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (show ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a by decide) _
      rw [← em]
      exact congrFun e s
  rw [← chk, show (∀ t, Cut.red (Bracket.code (D (x + t))) =
      Cut.red (Bracket.code (D (y + t)))) ↔ Cut.Kernel A (x + y) from h]
  have hsub : x + y = x - y := by
    funext i
    simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  rw [hsub, ← LinearMap.sub_mem_ker_iff, LinearMap.mem_ker]
  exact ⟨fun a => funext a, fun a i => congrFun a i⟩

theorem count_from_laws (A : ι → ι → F) (p : ι → F) (D : (ι → F) → ℕ)
    (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (hp : Cut.Completion A p)
    (hv : Valid A (Bracket.code ∘ D)) (hid : Identified A D) (x : ι → F) :
    Nat.card (compatible (full D) (low D) x) = 2 ^ cost A := by
  apply exact_count A _ _ hid (low_iff A p D hs hz hp hv)
  intro a b e
  funext s
  exact congrArg (fun k => Cut.red (Bracket.code k)) (congrFun e s)

/-- Count all distinct determinant tables over an attainable low-bit record. -/
theorem count (A : ι → ι → F) (p : ι → F) (D : (ι → F) → ℕ)
    (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (hp : Cut.Completion A p)
    (hd : Presented A D) (x : ι → F) :
    Nat.card (compatible (full D) (low D) x) = 2 ^ cost A :=
  count_from_laws A p D hs hz hp (valid_of_presented hd) (identified_of_presented hd) x

/-- Universal upper bound. Natural subtraction handles one and two vertices. -/
theorem upper (A : ι → ι → F) (p : ι → F) (D : (ι → F) → ℕ)
    (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (hp : Cut.Completion A p)
    (hd : Presented A D) (x : ι → F) :
    Nat.card (compatible (full D) (low D) x) ≤ 2 ^ (Fintype.card ι - 3) := by
  rw [count A p D hs hz hp hd]
  exact Nat.pow_le_pow_right (by decide) (bound A hs hz)

end Knot.Response
