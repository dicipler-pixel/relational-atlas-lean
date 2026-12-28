module

public import Knot.Family
public import Knot.Bracket

@[expose] public section


/-! Invertible diagonal states of the rank-two extremal family. -/
namespace Knot.States

open Knot.Cut Knot.Bracket Finset

def pair {ι : Type} [DecidableEq ι] (i j k : ι) : Bool :=
  !decide (k = i ∨ k = j)

abbrev V (ι : Type) := Option (Option ι)

variable (ι : Type) [Fintype ι]

def graph (i j : V ι) := decide (Family.A ι i j = 1)

def coord (a b : Bit) (w : ι → Bit) : V ι → Bit
  | none => a
  | some none => b
  | some (some i) => w i

theorem ker (d : V ι → Bool) (v : V ι → Bit) :
    inKernel (graph ι) d v ↔
    ((Fintype.card ι : Bit) * v (some none) + (∑ i, v (some (some i))) +
      bit (d none) * v none = 0) ∧
    ((Fintype.card ι : Bit) * v none + (∑ i, v (some (some i))) +
      bit (d (some none)) * v (some none) = 0) ∧
    (∀ i, v none + v (some none) + bit (d (some (some i))) * v (some (some i)) = 0) := by
  have hb : ∀ a : Bit, bit (decide (a = 1)) = a := by decide
  simp only [inKernel, graph, hb, Fintype.sum_option]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [Family.A] using h none
    · simpa [Family.A] using h (some none)
    · intro i; simpa [Family.A] using h (some (some i))
  · rintro ⟨p,q,r⟩ (_|(_|i))
    · simpa [Family.A] using p
    · simpa [Family.A] using q
    · simpa [Family.A] using r i

private theorem all_criterion : ∀ (m : Bit) (d e : Bool),
    (∀ x y : Bit, m * y + m * (x+y) + bit d * x = 0 →
      m * x + m * (x+y) + bit e * y = 0 → x = 0 ∧ y = 0) ↔
    ((d = true ∧ e = true ∧ m = 0) ∨ (d = false ∧ e = false ∧ m = 1)) := by decide

private theorem reg_all (d : V ι → Bool) (h : ∀ i, d (some (some i)) = true) :
    regular (graph ι) d ↔
    ((d none = true ∧ d (some none) = true ∧ (Fintype.card ι : Bit) = 0) ∨
      (d none = false ∧ d (some none) = false ∧ (Fintype.card ι : Bit) = 1)) := by
  rw [← all_criterion]
  constructor
  · intro r x y hx hy
    have hk : inKernel (graph ι) d (coord ι x y (fun _ => x+y)) := by
      rw [ker]
      simp only [coord, sum_const, card_univ, nsmul_eq_mul, h, hx, hy, show bit true = 1 by rfl,
        one_mul, bit_add, and_self, implies_true]
    exact ⟨r _ hk none, r _ hk (some none)⟩
  · intro r v hv
    obtain ⟨p,q,t⟩ := (ker ι d v).mp hv
    have ev : ∀ i, v (some (some i)) = v none + v (some none) := by
      intro i
      have e := t i
      rw [h, show bit true = 1 by rfl, one_mul] at e
      exact (show ∀ x y : Bit, x + y = 0 → y = x by decide) _ _ e
    simp only [ev, sum_const, card_univ, nsmul_eq_mul] at p q
    obtain ⟨a,b⟩ := r _ _ p q
    rintro (_|(_|i))
    · exact a
    · exact b
    · simp [ev, a, b]

variable [DecidableEq ι]

private theorem two_zeros (d : V ι → Bool) (r : regular (graph ι) d)
    (i j : ι) (hi : d (some (some i)) = false) (hj : d (some (some j)) = false) : i = j := by
  by_contra h
  let w : ι → Bit := fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)
  have s : (∑ k, w k) = 0 := by simp only [w, sum_add_distrib, Fintype.sum_ite_eq', bit_add]
  have e : ∀ k, bit (d (some (some k))) * w k = 0 := by
    intro k
    by_cases hki : k = i
    · subst k; simp [hi, bit]
    by_cases hkj : k = j
    · subst k; simp [hj, bit]
    simp [w, hki, hkj]
  have hk : inKernel (graph ι) d (coord ι 0 0 w) := by
    rw [ker]
    simp [coord, s, e]
  have z := r _ hk (some (some i))
  simp [coord, w, h] at z

private theorem reg_zero (d : V ι → Bool) (i : ι) (hi : d (some (some i)) = false)
    (h : ∀ j, j ≠ i → d (some (some j)) = true) :
    regular (graph ι) d ↔ d none ≠ d (some none) := by
  constructor
  · intro r eq
    let b := (Fintype.card ι : Bit) + bit (d none)
    let w : ι → Bit := fun k => if k = i then b else 0
    have s : (∑ k, w k) = b := Fintype.sum_ite_eq' i (fun _ => b)
    have e : ∀ k, bit (d (some (some k))) * w k = 0 := by
      intro k
      by_cases hk : k = i
      · subst k; simp [hi, bit]
      simp [w, hk]
    have hk : inKernel (graph ι) d (coord ι 1 1 w) := by
      rw [ker]
      simp only [coord, s, e, mul_one, bit_add, zero_add, implies_true, and_true, ← eq, and_self]
      exact (show ∀ m d : Bit, m + (m + d) + d = 0 by decide) _ _
    exact one_ne_zero (r _ hk none : (1 : Bit) = 0)
  · intro ne v hv
    obtain ⟨p,q,t⟩ := (ker ι d v).mp hv
    have eq := t i
    rw [hi, show bit false = 0 by rfl, zero_mul, add_zero] at eq
    have za : ∀ (a b : Bool) (m x y z : Bit), a ≠ b →
        x + y = 0 → m*y+z+bit a*x = 0 → m*x+z+bit b*y = 0 →
        x = 0 ∧ y = 0 ∧ z = 0 := by decide
    obtain ⟨u,w,z⟩ := za _ _ _ _ _ _ ne eq p q
    have other : ∀ j, j ≠ i → v (some (some j)) = 0 := by
      intro j hj
      have e := t j
      simpa only [eq, zero_add, h j hj, show bit true = 1 by rfl, one_mul] using e
    rw [Fintype.sum_eq_single i other] at z
    rintro (_|(_|j))
    · exact u
    · exact w
    by_cases hj : j = i
    · subst j; exact z
    exact other j hj

theorem regular_iff (d : V ι → Bool) :
    regular (fun i j => decide (Family.A ι i j = 1)) d ↔
    (d = (fun _ => true) ∧ (Fintype.card ι : Bit) = 0) ∨
    ∃ i j, Family.A ι i j = 1 ∧ d = pair i j := by
  change regular (graph ι) d ↔ _
  constructor
  · intro r
    by_cases h0 : ∃ i, d (some (some i)) = false
    · obtain ⟨i,hi⟩ := h0
      have rest : ∀ j, j ≠ i → d (some (some j)) = true := by
        intro j hj
        cases h : d (some (some j)) with
        | true => rfl
        | false => exact False.elim (hj (two_zeros ι d r _ _ h hi))
      have ne := (reg_zero ι d i hi rest).mp r
      have e : (d none = false ∧ d (some none) = true) ∨
          (d none = true ∧ d (some none) = false) := by
        cases a : d none <;> cases b : d (some none) <;> simp_all
      right
      rcases e with ⟨a,b⟩|⟨a,b⟩
      · refine ⟨none,some (some i),rfl,?_⟩
        funext j; rcases j with _|(_|j)
        · simp [pair,a]
        · simp [pair,b]
        · by_cases e : j = i
          · subst j; simp [pair,hi]
          simp [pair,e,rest j e]
      · refine ⟨some none,some (some i),rfl,?_⟩
        funext j; rcases j with _|(_|j)
        · simp [pair,a]
        · simp [pair,b]
        · by_cases e : j = i
          · subst j; simp [pair,hi]
          simp [pair,e,rest j e]
    · have h : ∀ i, d (some (some i)) = true := by simpa using h0
      rcases (reg_all ι d h).mp r with ⟨a,b,m⟩|⟨a,b,m⟩
      · left
        exact ⟨by funext j; rcases j with _|(_|j) <;> simp [a,b,h], m⟩
      · right
        exact ⟨none, some none, m, by funext j; rcases j with _|(_|j) <;> simp [a,b,h,pair]⟩
  · rintro (⟨rfl,m⟩|⟨i,j,edge,rfl⟩)
    · exact (reg_all ι _ (fun _ => rfl)).mpr (Or.inl ⟨rfl,rfl,m⟩)
    · rcases i with _|(_|i) <;> rcases j with _|(_|j) <;> simp only [Family.A] at edge
      · contradiction
      · apply (reg_all ι _ (by simp [pair])).mpr
        exact Or.inr ⟨by simp [pair],by simp [pair],edge⟩
      · apply (reg_zero ι _ j (by simp [pair]) (by intro k hk; simp [pair,hk])).mpr
        simp [pair]
      · apply (reg_all ι _ (by simp [pair])).mpr
        exact Or.inr ⟨by simp [pair],by simp [pair],edge⟩
      · contradiction
      · apply (reg_zero ι _ j (by simp [pair]) (by intro k hk; simp [pair,hk])).mpr
        simp [pair]
      · apply (reg_zero ι _ i (by simp [pair]) (by intro k hk; simp [pair,hk])).mpr
        simp [pair]
      · apply (reg_zero ι _ i (by simp [pair]) (by intro k hk; simp [pair,hk])).mpr
        simp [pair]
      · contradiction

end Knot.States
