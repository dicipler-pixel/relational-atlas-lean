module

public import Knot.Drawing
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! A binary winding integral for continuous real plane curves. The integral uses
the change in the vertical comparison bit in a right half-plane, and zero on
the other three open half-planes. Overlaps give identical changes. -/
noncomputable section
namespace Knot.Winding
open Count Set Filter Topology

abbrev Pt := ℝ × ℝ

/-- Subdivide a real interval into locally admissible pieces. -/
theorem paste {a b : ℝ} (hab : a ≤ b) (P : ℝ → ℝ → Prop)
    (localP : ∀ t ∈ Icc a b, ∃ l u, l < t ∧ t < u ∧
      ∀ x y : ℝ, l < x → y < u → x ≤ y → P x y)
    (join : ∀ x y z : ℝ, x ≤ y → y ≤ z → P x y → P y z → P x z) : P a b := by
  let Q (x y : ℝ) := ∀ i j : ℝ, min x y ≤ i → j ≤ max x y → i ≤ j → P i j
  have near (t : ℝ) (ht : t ∈ Icc a b) : ∀ᶠ y in 𝓝[Icc a b] t, Q t y := by
    obtain ⟨l,u,hl,hu,h⟩ := localP t ht
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hl hu)] with y hy
    intro i j hi hj hij
    exact h i j (lt_of_lt_of_le (lt_min hl hy.1) hi)
      (lt_of_le_of_lt hj (max_lt hu hy.2)) hij
  have trans (x y z : ℝ) (_ : x ∈ Icc a b) (_ : y ∈ Icc a b) (_ : z ∈ Icc a b)
      (h : Q x y) (k : Q y z) : Q x z := by
    intro i j hi hj hij
    rcases le_total x z with h₁|h₁
    · rw [min_eq_left h₁] at hi
      rw [max_eq_right h₁] at hj
      by_cases e : j ≤ y
      · exact h i j (le_trans (min_le_left _ _) hi) (le_trans e (le_max_right _ _)) hij
      by_cases g : y ≤ i
      · exact k i j (le_trans (min_le_left _ _) g) (le_trans hj (le_max_right _ _)) hij
      exact join i y j (le_of_not_ge g) (le_of_not_ge e)
        (h i y (le_trans (min_le_left _ _) hi) (le_max_right _ _) (le_of_not_ge g))
        (k y j (min_le_left _ _) (le_trans hj (le_max_right _ _)) (le_of_not_ge e))
    · rw [min_eq_right h₁] at hi
      rw [max_eq_left h₁] at hj
      by_cases e : j ≤ y
      · exact k i j (le_trans (min_le_right _ _) hi) (le_trans e (le_max_left _ _)) hij
      by_cases g : y ≤ i
      · exact h i j (le_trans (min_le_right _ _) g) (le_trans hj (le_max_left _ _)) hij
      exact join i y j (le_of_not_ge g) (le_of_not_ge e)
        (k i y (le_trans (min_le_right _ _) hi) (le_max_left _ _) (le_of_not_ge g))
        (h y j (min_le_right _ _) (le_trans hj (le_max_left _ _)) (le_of_not_ge e))
  have sym (x y : ℝ) (_ : x ∈ Icc a b) (_ : y ∈ Icc a b) (h : Q x y) : Q y x := by
    unfold Q
    rw [min_comm,max_comm]
    exact h
  exact isPreconnected_Icc.induction₂ Q near trans sym (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab) a b (min_le_left _ _) (le_max_right _ _) hab

def Chart (f : ℝ → Pt) (p : Pt) (a b : ℝ) : Prop :=
  (∀ t ∈ Icc a b, p.1 < (f t).1) ∨ (∀ t ∈ Icc a b, (f t).1 < p.1) ∨
  (∀ t ∈ Icc a b, p.2 < (f t).2) ∨ (∀ t ∈ Icc a b, (f t).2 < p.2)

def tag (p x : Pt) : F := if p.2 < x.2 then 1 else 0
def cut (p x y : Pt) : F := if p.1 < x.1 then tag p y - tag p x else 0

theorem subchart {f : ℝ → Pt} {p : Pt} {a b x y : ℝ}
    (c : Chart f p a b) (hx : a ≤ x) (hy : y ≤ b) : Chart f p x y := by
  have s := Icc_subset_Icc hx hy
  rcases c with h|h|h|h
  · exact Or.inl fun t ht => h t (s ht)
  · exact Or.inr (Or.inl fun t ht => h t (s ht))
  · exact Or.inr (Or.inr (Or.inl fun t ht => h t (s ht)))
  · exact Or.inr (Or.inr (Or.inr fun t ht => h t (s ht)))

def Joint (f : ℝ → Pt) (p q : Pt) (a b : ℝ) : Prop :=
  (∀ t ∈ Icc a b, p.1 < (f t).1 ∧ q.1 < (f t).1) ∨
  (∀ t ∈ Icc a b, (f t).1 < p.1 ∧ (f t).1 < q.1) ∨
  (∀ t ∈ Icc a b, p.2 < (f t).2 ∧ q.2 < (f t).2) ∨
  (∀ t ∈ Icc a b, (f t).2 < p.2 ∧ (f t).2 < q.2)

theorem Joint.charts {f : ℝ → Pt} {p q : Pt} {a b : ℝ}
    (h : Joint f p q a b) : Chart f p a b ∧ Chart f q a b := by
  rcases h with h|h|h|h
  · exact ⟨.inl fun t ht => (h t ht).1,.inl fun t ht => (h t ht).2⟩
  · exact ⟨.inr (.inl fun t ht => (h t ht).1),.inr (.inl fun t ht => (h t ht).2)⟩
  · exact ⟨.inr (.inr (.inl fun t ht => (h t ht).1)),.inr (.inr (.inl fun t ht => (h t ht).2))⟩
  · exact ⟨.inr (.inr (.inr fun t ht => (h t ht).1)),.inr (.inr (.inr fun t ht => (h t ht).2))⟩

theorem local_chart (f : ℝ → Pt) (hf : Continuous f) (p : Pt) (t : ℝ) (hne : f t ≠ p) :
    ∃ l u, l < t ∧ t < u ∧ ∀ a b : ℝ, l < a → b < u → a ≤ b →
      ∀ᶠ q in 𝓝 p, Joint f p q a b := by
  have aux (g : Pt → ℝ) (hg : Continuous g) (h : g p < g (f t))
      (hc : ∀ a b q, (∀ x ∈ Icc a b, g p < g (f x) ∧ g q < g (f x)) → Joint f p q a b) :
      ∃ l u, l < t ∧ t < u ∧ ∀ a b : ℝ, l < a → b < u → a ≤ b →
        ∀ᶠ q in 𝓝 p, Joint f p q a b := by
    obtain ⟨r,hr,hr'⟩ := exists_between h
    have e : ∀ᶠ x in 𝓝 t, r < g (f x) :=
      continuousAt_const.eventually_lt (hg.comp hf).continuousAt hr'
    obtain ⟨l,u,hl,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp e
    refine ⟨l,u,hl.1,hl.2,fun a b ha hb _ => ?_⟩
    filter_upwards [hg.continuousAt.eventually_lt continuousAt_const hr] with q hq
    apply hc
    intro x hx
    have hx' : r < g (f x) := hu (show x ∈ Ioo l u from
      ⟨lt_of_lt_of_le ha hx.1,lt_of_le_of_lt hx.2 hb⟩)
    exact ⟨lt_trans hr hx',lt_trans hq hx'⟩
  rcases lt_trichotomy p.1 (f t).1 with h|h|h
  · exact aux Prod.fst continuous_fst h fun _ _ _ e => Or.inl e
  · rcases lt_trichotomy p.2 (f t).2 with k|k|k
    · exact aux Prod.snd continuous_snd k fun _ _ _ e => Or.inr (Or.inr (Or.inl e))
    · exact (hne (Prod.ext h.symm k.symm)).elim
    · exact aux (fun z => -z.2) continuous_snd.neg (neg_lt_neg k)
        fun _ _ _ e => Or.inr (Or.inr (Or.inr fun x hx => ⟨neg_lt_neg_iff.mp (e x hx).1,neg_lt_neg_iff.mp (e x hx).2⟩))
  · exact aux (fun z => -z.1) continuous_fst.neg (neg_lt_neg h)
      fun _ _ _ e => Or.inr (Or.inl fun x hx => ⟨neg_lt_neg_iff.mp (e x hx).1,neg_lt_neg_iff.mp (e x hx).2⟩)

def Lift (f : ℝ → Pt) (p : Pt) (a b : ℝ) (g : ℝ → F) : Prop :=
  ∀ x y, a ≤ x → y ≤ b → x ≤ y → Chart f p x y → g y - g x = cut p (f x) (f y)

variable {f : ℝ → Pt} {p q : Pt} {a b c : ℝ}

theorem cut_add (h : Chart f p a c) (hab : a ≤ b) (hbc : b ≤ c) :
    cut p (f a) (f b) + cut p (f b) (f c) = cut p (f a) (f c) := by
  have ha := left_mem_Icc.mpr (le_trans hab hbc)
  have hb : b ∈ Icc a c := ⟨hab,hbc⟩
  have hc := right_mem_Icc.mpr (le_trans hab hbc)
  rcases h with h|h|h|h
  · simp only [cut, h a ha, h b hb, ite_true]; abel
  · simp [cut,not_lt.mpr (h a ha).le,not_lt.mpr (h b hb).le]
  · simp [cut,tag,h a ha,h b hb,h c hc]
  · simp [cut,tag,not_lt.mpr (h a ha).le,not_lt.mpr (h b hb).le,not_lt.mpr (h c hc).le]

theorem lift_chart (h : Chart f p a b) : Lift f p a b (fun x => cut p (f a) (f x)) := by
  intro x y ha hb hxy _
  dsimp only
  rw [← cut_add (subchart h le_rfl hb) ha hxy,add_sub_cancel_left]

theorem merge {g h : ℝ → F} (u : Lift f p a b g) (v : Lift f p b c h) :
    ∃ k, Lift f p a c k ∧ (∀ x, x ≤ b → k x = g x) ∧ (∀ x, b ≤ x → k x = h x - h b + g b) := by
  let k := fun x => if x ≤ b then g x else h x - h b + g b
  have kl : ∀ x, x ≤ b → k x = g x := fun x hx => ite_eq_left hx
  have kr : ∀ x, b ≤ x → k x = h x - h b + g b := by
    intro x hx
    rcases hx.eq_or_lt with e|e
    · subst x; simp [k]
    · exact ite_eq_right (not_le.mpr e)
  refine ⟨k,?_,kl,kr⟩
  intro x y hx hy hxy ch
  by_cases le : y ≤ b
  · rw [kl x (le_trans hxy le), kl y le,u x y hx le hxy ch]
  by_cases ge : b ≤ x
  · rw [kr x ge,kr y (le_trans ge hxy),← v x y ge hy hxy ch]; abel
  have xb := le_of_not_ge ge
  have by' := le_of_not_ge le
  rw [kl x xb,kr y by',← cut_add ch xb by',
    ← u x b hx le_rfl xb (subchart ch le_rfl by'),← v b y le_rfl hy by' (subchart ch xb le_rfl)]
  abel

end Knot.Winding
