module

public import Knot.Conway
public import Knot.PlaneBase

@[expose] public section


/-!
# Smoothing a double occurrence word

Gaps in the numbering are allowed. Index k is the arc immediately before
position k. Arc k+1 is immediately after it. We glue consecutive arcs at an
unused position, close the final arc back to arc zero, and pair the four ends
at each crossing in the chosen smoothing. The quotient by these local gluings
defines the set of state circles independently of matrix nullity.

A coloring of the circles gives the color of the initial arc and one binary
jump per crossing, since the jumps at the two visits agree. The inverse map
integrates these jumps in word order.
-/

noncomputable section
namespace Knot.Arcs
open Knot.Count Knot.Bracket Knot.Conway Finset

variable {ι : Type} (p : Visits ι) (d : ι → Bool)

/-- Equal colors across the two smoothing connections. False is the
orientation-preserving smoothing and true pairs the two incoming ends. -/
def pair (b : Bool) (l l' r r' : F) : Prop :=
  if b then l = r ∧ l' = r' else l = r' ∧ l' = r

def Gap (k : ℕ) : Prop := ∀ i, p.left i ≠ k ∧ p.right i ≠ k
def Past (k : ℕ) : Prop := ∀ i, p.right i < k

inductive Link : ℕ → ℕ → Prop
  | gap (k : ℕ) (h : Gap p k) : Link k (k+1)
  | close (k : ℕ) (h : Past p k) : Link k 0
  | first (i : ι) : Link (p.left i) (if d i then p.right i else p.right i + 1)
  | second (i : ι) : Link (p.left i + 1) (if d i then p.right i + 1 else p.right i)

def connected : Setoid ℕ := Relation.EqvGen.setoid (Link p d)
abbrev Component := Quotient (connected p d)
def circles := Nat.card (Component p d)

def Coloring (c : ℕ → F) : Prop := ∀ k l, Link p d k l → c k = c l

theorem pair_eq {c : ℕ → F} (h : Coloring p d c) (i : ι) :
    pair (d i) (c (p.left i)) (c (p.left i + 1)) (c (p.right i)) (c (p.right i + 1)) := by
  have a := h _ _ (.first i)
  have b := h _ _ (.second i)
  cases e : d i <;> simp [pair,e] at a b ⊢ <;> exact ⟨a,b⟩

theorem coloring_iff (c : ℕ → F) :
    Coloring p d c ↔ (∀ k, Gap p k → c k = c (k+1)) ∧
    (∀ k, Past p k → c k = c 0) ∧
    ∀ i, pair (d i) (c (p.left i)) (c (p.left i + 1)) (c (p.right i)) (c (p.right i + 1)) := by
  constructor
  · exact fun h => ⟨fun k e => h _ _ (.gap k e), fun k e => h _ _ (.close k e), pair_eq p d h⟩
  · rintro ⟨g,z,s⟩ _ _ h
    cases h with
    | gap k e => exact g _ e
    | close k e => exact z _ e
    | first i =>
      have a := s i
      cases e : d i <;> simp [pair,e] at a ⊢ <;> exact a.1
    | second i =>
      have a := s i
      cases e : d i <;> simp [pair,e] at a ⊢ <;> exact a.2

theorem transfer {c : ℕ → F} (h : Coloring p d c) (i j : ℕ)
    (e : (connected p d).r i j) : c i = c j := by
  change Relation.EqvGen (Link p d) i j at e
  induction e with
  | rel _ _ e => exact h _ _ e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

def componentEquiv : {c // Coloring p d c} ≃ (Component p d → F) where
  toFun c := Quotient.lift c.val (transfer p d c.property)
  invFun f := ⟨fun i => f (Quotient.mk (connected p d) i),
    fun i j h => congrArg f (Quotient.sound (Relation.EqvGen.rel (r := Link p d) i j h))⟩
  left_inv _ := rfl
  right_inv f := by funext q; exact Quotient.inductionOn q (fun _ => rfl)

variable [Fintype ι]

theorem finite_components : Finite (Component p d) := by
  let n := univ.sup p.right
  let q := Quotient.mk (connected p d)
  have onto : Function.Surjective (fun k : Fin (n+1) => q k) := by
    intro z
    refine Quotient.inductionOn z ?_
    intro k
    by_cases e : k < n+1
    · exact ⟨⟨k,e⟩,rfl⟩
    · have hi (i : ι) : p.right i ≤ n := le_sup (f := p.right) (mem_univ i)
      have g : Past p k := fun i => lt_of_le_of_lt (hi i) (by omega)
      exact ⟨⟨0,by omega⟩,(Quotient.sound
        (Relation.EqvGen.rel (r := Link p d) k 0 (.close k g))).symm⟩
  exact Finite.of_surjective _ onto

/-- The binary change accumulated just before position k. -/
def before (v : ι → F) (k : ℕ) : F :=
  ∑ i, ((if p.left i < k then 1 else 0) + (if p.right i < k then 1 else 0)) * v i

def paint (a : F) (v : ι → F) (k : ℕ) : F := a + before p v k

theorem paint_zero (a : F) (v : ι → F) : paint p a v 0 = a := by simp [paint,before]

theorem paint_past (a : F) (v : ι → F) (k : ℕ) (h : Past p k) :
    paint p a v k = paint p a v 0 := by
  have l (i : ι) := (p.ordered i).trans (h i)
  have two : (1:F) + 1 = 0 := by decide
  rw [paint_zero, paint]
  simp [before,l,show ∀ i, p.right i < k from h,two]

theorem indicator (l k : ℕ) :
    (if l < k+1 then (1 : F) else 0) - (if l < k then 1 else 0) =
      if l = k then 1 else 0 := by
  rcases lt_trichotomy l k with a|a|a
  · simp [a,ne_of_lt a,show l < k+1 by omega]
  · simp [a]
  · simp [not_lt.mpr a.le,show ¬l < k+1 by omega,ne_of_gt a]

theorem step (a : F) (v : ι → F) (k : ℕ) :
    paint p a v (k+1) - paint p a v k =
      ∑ i, ((if p.left i = k then 1 else 0) + (if p.right i = k then 1 else 0)) * v i := by
  simp only [paint, before, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sub_mul, add_sub_add_comm,indicator,indicator]


omit [Fintype ι] in
theorem apart (i j : ι) (h : i ≠ j) :
    p.left i ≠ p.left j ∧ p.left i ≠ p.right j ∧
    p.right i ≠ p.left j ∧ p.right i ≠ p.right j := by
  exact ⟨fun e => h (congrArg Prod.fst (p.distinct (a₁ := (i,false)) (a₂ := (j,false)) e)),
    fun e => h (congrArg Prod.fst (p.distinct (a₁ := (i,false)) (a₂ := (j,true)) e)),
    fun e => h (congrArg Prod.fst (p.distinct (a₁ := (i,true)) (a₂ := (j,false)) e)),
    fun e => h (congrArg Prod.fst (p.distinct (a₁ := (i,true)) (a₂ := (j,true)) e))⟩

def mat (i j : ι) : F := bit (p.alternate i j)

omit [Fintype ι] in
theorem graph_eq : Response.graph (mat p) = p.alternate := by
  funext i j
  exact (show ∀ a : Bool, decide (bit a = 1) = a by decide) _

omit [Fintype ι] in
theorem symmetric (i j : ι) : mat p i j = mat p j i := by
  by_cases h : i = j
  · subst j; rfl
  obtain ⟨a,b,c,f⟩ := apart p i j h
  have hi := p.ordered i
  have hj := p.ordered j
  unfold mat
  apply congrArg bit
  apply Bool.eq_iff_iff.mpr
  have xor : ∀ b c : Bool, (b ^^ c) = true ↔ (b = true ∧ c = false) ∨ (b = false ∧ c = true) := by decide
  simp only [Visits.alternate,Visits.arc,xor,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem step_visit (a : F) (v : ι → F) (i : ι) (k : ℕ)
    (h : p.left i = k ∨ p.right i = k) :
    paint p a v (k+1) - paint p a v k = v i := by
  rw [step, sum_eq_single i]
  · have hl := p.ordered i
    rcases h with rfl|rfl
    · simp [ne_of_gt hl]
    · simp [ne_of_lt hl]
  · intro j _ hj
    obtain ⟨a,b,c,f⟩ := apart p j i hj
    rcases h with rfl|rfl
    · simp [a,c]
    · simp [b,f]
  · simp

theorem step_gap (a : F) (v : ι → F) (k : ℕ) (g : Gap p k) :
    paint p a v k = paint p a v (k+1) := by
  symm
  apply sub_eq_zero.mp
  rw [step]
  exact sum_eq_zero fun i _ => by simp [(g i).1,(g i).2]

/-- The arc strictly between the visits to i feels one jump exactly once
from each chord alternating with i. -/
theorem inside (a : F) (v : ι → F) (i : ι) :
    paint p a v (p.right i) - paint p a v (p.left i + 1) =
      ∑ j, bit (p.alternate i j) * v j := by
  have ind (k : ℕ) :
      (if k < p.right i then (1:F) else 0) - (if k < p.left i+1 then 1 else 0) =
        bit (p.arc i k) := by
    have hr := p.ordered i
    simp [bit, Visits.arc]
    split_ifs <;> first | omega | decide
  have xorBit : ∀ b c : Bool, bit b + bit c = bit (b ^^ c) := by decide
  simp only [paint, before, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  rw [← sub_mul, add_sub_add_comm,ind,ind,xorBit]
  rfl

def jumps (c : ℕ → F) (i : ι) : F := c (p.left i+1) - c (p.left i)

theorem jumps_paint (a : F) (v : ι → F) : jumps p (paint p a v) = v :=
  funext fun i => step_visit p a v i _ (.inl rfl)

theorem paint_jumps {c : ℕ → F} (h : Coloring p d c) : paint p (c 0) (jumps p c) = c := by
  have eq : ∀ (b : Bool) (x y z w : F), pair b x y z w → w - z = y - x := by
    unfold pair; decide
  funext k
  induction k with
  | zero => exact paint_zero _ _ _
  | succ k ih =>
    by_cases g : Gap p k
    · exact ((step_gap p _ _ _ g).symm.trans ih).trans (h _ _ (.gap k g))
    unfold Gap at g
    push Not at g
    obtain ⟨i,e⟩ := g
    have hit : p.left i = k ∨ p.right i = k := or_iff_not_imp_left.mpr e
    have z := step_visit p (c 0) (jumps p c) i k hit
    rw [ih] at z
    apply sub_left_inj.mp
    exact z.trans (by
      rcases hit with rfl|rfl
      · rfl
      · exact (eq _ _ _ _ _ (pair_eq p d h i)).symm)


theorem paint_iff (a : F) (v : ι → F) :
    Coloring p d (paint p a v) ↔ inKernel p.alternate d v := by
  have eq : ∀ b : Bool, ∀ x y z w t : F, y - x = t → w - z = t →
      (pair b x y z w ↔ (z - y) + bit b * t = 0) := by
    unfold pair
    decide
  rw [coloring_iff, and_iff_right (step_gap p a v), and_iff_right (paint_past p a v)]
  apply forall_congr'
  intro i
  exact (eq _ _ _ _ _ (v i) (step_visit p a v i _ (.inl rfl))
    (step_visit p a v i _ (.inr rfl))).trans (by rw [inside])

theorem ker_iff (v : ι → F) :
    v ∈ (Plane.op (mat p) (bit ∘ d)).ker ↔ inKernel p.alternate d v := by
  rw [← Plane.inKernel,graph_eq]

/-- A choice of initial color and kernel change vector is equivalent
to arbitrary binary colors on the smoothed arcs respecting every gluing. -/
def paintEquiv : F × (Plane.op (mat p) (bit ∘ d)).ker ≃ {c // Coloring p d c} where
  toFun y := ⟨paint p y.1 y.2.val,(paint_iff p d _ _).mpr ((ker_iff p d _).mp y.2.property)⟩
  invFun c := (c.val 0,⟨jumps p c.val,(ker_iff p d _).mpr ((paint_iff p d (c.val 0) (jumps p c.val)).mp
    (by rw [paint_jumps p d c.property]; exact c.property))⟩)
  left_inv y := Prod.ext (paint_zero _ _ _) (Subtype.ext (jumps_paint _ _ _))
  right_inv c := Subtype.ext (paint_jumps p d c.property)


/-- Circuit-nullity for an arbitrary double occurrence word, independent
of planarity. The extra one is the free color on the initial arc. -/
theorem circuit_nullity :
    circles p d = 1 + Module.finrank F (Plane.op (mat p) (bit ∘ d)).ker := by
  have : Finite (Component p d) := finite_components p d
  have e := Nat.card_congr ((paintEquiv p d).trans (componentEquiv p d))
  have two : Nat.card F = 2 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2
  rw [Nat.card_prod, Nat.card_fun, Count.size (Plane.op (mat p) (bit ∘ d)).ker, two] at e
  apply Nat.pow_right_injective (a := 2) (by decide)
  simp only [pow_add, pow_one]
  exact e.symm

/-- The precise single-circle condition at the determinant evaluation. -/
theorem one_iff : circles p d = 1 ↔ regular p.alternate d := by
  rw [circuit_nullity, show ∀ n : ℕ, 1 + n = 1 ↔ n = 0 from by omega,
    Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  constructor
  · intro h v hv i
    exact congrFun (h v ((ker_iff p d _).mpr hv)) i
  · intro h v hv
    exact funext (h v ((ker_iff p d _).mp hv))

theorem euler_iff :
    circles p d + circles p (fun i => !d i) = Fintype.card ι + 2 ↔
      Plane.Euler (mat p) (bit ∘ d) := by
  have e : bit ∘ (fun i => !d i) = 1 + (bit ∘ d) := by
    funext i
    exact (show ∀ b : Bool, bit (!b) = 1 + bit b by decide) (d i)
  rw [circuit_nullity,circuit_nullity,e,Plane.Euler]
  omega

end Knot.Arcs

