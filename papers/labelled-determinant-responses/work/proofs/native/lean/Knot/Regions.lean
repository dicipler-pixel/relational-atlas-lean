module

public import Knot.RegionsBase

@[expose] public section


/-!
# The checkerboard is forced by spherical Euler characteristic

For any face coloring, record its two values on the initial arc and the
first jump of the two-side sum at each crossing. The same jump occurs at
the other visit. If all the records vanish, the two sides of every arc have
the same value, which then propagates unchanged through each crossing.
This proves injectivity. Equality in the resulting face bound lets us set
the two initial bits to opposite colors and all jumps to zero.
-/
noncomputable section
namespace Knot.Regions
open Knot.Count Knot.Conway

variable {ι : Type} (p : Visits ι) (o : ι → Bool)

def side (c : ℕ × Bool → F) (k : ℕ) : F := c (k,true) + c (k,false)

theorem side_order (c : ℕ × Bool → F) (k : ℕ) (b : Bool) :
    side c k = c (k,b) + c (k,!b) := by
  cases b <;> simp [side,add_comm]

theorem same_jump {c : ℕ × Bool → F} (h : Coloring p o c) (i : ι) :
    side c (p.right i+1) - side c (p.right i) = Arcs.jumps p (side c) i := by
  unfold Arcs.jumps
  rw [side_order c (p.left i+1) (o i),side_order c (p.left i) (o i),
    h _ _ (.nw i), h _ _ (.sw i), h _ _ (.ne i), h _ _ (.se i),
    side_order c (p.right i+1) (o i), side_order c (p.right i) (o i)]
  exact (show ∀ x y z w : F, (x+y)-(z+w)=(y+w)-(x+z) by decide) _ _ _ _

theorem side_constant {c : ℕ × Bool → F} (h : Coloring p o c)
    (e : Arcs.jumps p (side c) = 0) (k : ℕ) : side c k = side c 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Eq.trans ?_ ih
    by_cases g : Arcs.Gap p k
    · unfold side
      rw [h _ _ (.gap k true g),h _ _ (.gap k false g)]
    unfold Arcs.Gap at g
    push Not at g
    obtain ⟨i,q⟩ := g
    have hit : p.left i = k ∨ p.right i = k := or_iff_not_imp_left.mpr q
    apply sub_eq_zero.mp
    rcases hit with rfl|rfl
    · exact congrFun e i
    · exact (same_jump p o h i).trans (congrFun e i)

theorem propagate {c : ℕ × Bool → F} (h : Coloring p o c)
    (e : ∀ k, c (k,true) = c (k,false)) (k : ℕ) (b : Bool) : c (k,b) = c (0,b) := by
  have any (k : ℕ) (x y : Bool) : c (k,x) = c (k,y) := by
    cases x <;> cases y <;> simp [e]
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Eq.trans ?_ ih
    by_cases g : Arcs.Gap p k
    · exact (h _ _ (.gap k b g)).symm
    unfold Arcs.Gap at g
    push Not at g
    obtain ⟨i,q⟩ := g
    have hit : p.left i = k ∨ p.right i = k := or_iff_not_imp_left.mpr q
    rcases hit with rfl|rfl
    · rw [any (p.left i+1) b (o i), any (p.left i) b (o i), h _ _ (.ne i), h _ _ (.nw i)]
      exact any _ _ _
    · rw [any (p.right i+1) b (o i), any (p.right i) b (o i), ← h _ _ (.nw i), ← h _ _ (.sw i)]
      exact any _ _ _

theorem zero_of_zero {c : ℕ × Bool → F} (h : Coloring p o c)
    (a : c (0,true) = 0) (b : c (0,false) = 0) (v : Arcs.jumps p (side c) = 0) :
    c = 0 := by
  have e (k : ℕ) : c (k,true) = c (k,false) := by
    have z := side_constant p o h v k
    simp only [side,a,b,add_zero] at z
    exact (show ∀ a b : F, a+b=0 → a=b by decide) _ _ z
  funext x
  obtain ⟨k,t⟩ := x
  rw [propagate p o h e k t]
  cases t
  · exact b
  · exact a

def record (c : {c // Coloring p o c}) : F × F × (ι → F) :=
  (c.val (0,true),c.val (0,false),Arcs.jumps p (side c.val))

theorem injective : Function.Injective (record p o) := by
  rintro ⟨c,hc⟩ ⟨f,hf⟩ e
  change (c (0,true),c (0,false),Arcs.jumps p (side c)) =
    (f (0,true),f (0,false),Arcs.jumps p (side f)) at e
  simp only [Prod.mk.injEq] at e
  have h : Coloring p o (c-f) := by
    intro x y g
    simp only [Pi.sub_apply,hc x y g,hf x y g]
  have v : Arcs.jumps p (side (c-f)) = 0 := by
    funext i
    have q := congrFun e.2.2 i
    simp only [Arcs.jumps,side,Pi.sub_apply,Pi.zero_apply] at q ⊢
    rw [← add_sub_add_comm,← add_sub_add_comm,sub_sub_sub_comm,q,sub_self]
  exact Subtype.ext (sub_eq_zero.mp (zero_of_zero p o h (sub_eq_zero.mpr e.1)
    (sub_eq_zero.mpr e.2.1) v))


variable [Fintype ι]

theorem color_count : Nat.card {c // Coloring p o c} = 2 ^ faces p o := by
  have : Finite (Face p o) := finite_faces p o
  have two : Nat.card F = 2 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2
  rw [Nat.card_congr (faceEquiv p o),Nat.card_fun,two,faces]

theorem record_count :
    Nat.card (F × F × (ι → F)) = 2 ^ (Fintype.card ι + 2) := by
  have two : Nat.card F = 2 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,two,Nat.card_eq_fintype_card,pow_add]
  ring

theorem face_bound : faces p o ≤ Fintype.card ι + 2 := by
  have h := Nat.card_le_card_of_injective _ (injective p o)
  rw [color_count,record_count] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h

theorem bijective (h : faces p o = Fintype.card ι + 2) :
    Function.Bijective (record p o) := by
  classical
  have : Finite {c // Coloring p o c} := Finite.of_injective _ (injective p o)
  let _ := Fintype.ofFinite {c // Coloring p o c}
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨injective p o,?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, color_count,record_count,h]

theorem checkerboard (h : faces p o = Fintype.card ι + 2) :
    ∃ c, Coloring p o c ∧ ∀ k, c (k,true) ≠ c (k,false) := by
  obtain ⟨⟨c,hc⟩,e⟩ := (bijective p o h).2 (1,0,0)
  change (c (0,true),c (0,false),Arcs.jumps p (side c)) = (1,0,0) at e
  simp only [Prod.mk.injEq] at e
  refine ⟨c,hc,fun k => ?_⟩
  have s := side_constant p o hc e.2.2 k
  simp only [side,e.1,e.2.1,add_zero] at s
  exact (show ∀ a b : F, a+b=1 → a ≠ b by decide) _ _ s

end Knot.Regions

