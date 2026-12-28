module

public import Knot.Dehn

@[expose] public section


/-! Equality of Fox arc colorings with signed pairs of region potentials. -/
noncomputable section
namespace Knot.Dehn
open Conway Arcs Plane FoxColor
open scoped Plane
variable {ι : Type} [Fintype ι] (p : Visits ι) (d : ι → Bool) {R : Type} [CommRing R]

theorem row_size :
    Nat.card (Row p d) + 1 = circles p d := by
  classical
  rw [Nat.card_eq_fintype_card,show circles p d = Fintype.card (Component p d) from
    Nat.card_eq_fintype_card]
  have e := Fintype.card_subtype_compl (fun x : Component p d => x = vertex p d 0)
  rw [Fintype.card_subtype_eq] at e
  have h := Fintype.card_pos_iff.mpr (show Nonempty (Component p d) from ⟨vertex p d 0⟩)
  exact e ▸ (by omega : Fintype.card (Component p d) - 1 + 1 = Fintype.card (Component p d))

def choice (g : Drawing ι) := g.smooth g.shade

theorem sizes (g : Drawing ι) :
    Nat.card (Row g.visits (choice g)) + Nat.card (Row g.visits (dual (choice g))) =
      Nat.card ι := by
  have t : Fintype.card ι + 2 = circles g.visits (choice g) +
      circles g.visits (dual (choice g)) :=
    g.sphere.symm.trans (Split.count _ _ _ g.shade_ok g.opposite)
  rw [← row_size,← row_size] at t
  rw [Nat.card_eq_fintype_card (α := ι)]
  omega

theorem both_size (g : Drawing ι) (R : Type) [Finite R] :
    Nat.card (Both g.visits (choice g) R) = Nat.card (ι → R) := by
  unfold Both Pot
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fun,← pow_add,sizes]

variable (g : Drawing ι)

theorem lift_arc [Finite R] {z : ℕ → R} (hz : Balanced g.visits z) :
    ∃ t : Both g.visits (choice g) R, addArcs g.visits (choice g) t = z := by
  classical
  let _ := Fintype.ofFinite R
  let f : Both g.visits (choice g) R → ι → R := record g.visits ∘ addArcs g.visits (choice g)
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun a b e => add_inj _ _ (unique _ (balanced _ _ a) (balanced _ _ b) e),?_⟩
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,both_size]
  obtain ⟨t,ht⟩ := hf.2 (record g.visits z)
  exact ⟨t,unique _ (balanced _ _ t) hz ht⟩

omit [Fintype ι] in
theorem local_iff (u v : Bool) (a b c f : R) :
    localRule v (a+c) (b+f) ((if u then a else b) + (if !u then c else f))
      ((if u then b else a) + (if !u then f else c)) ↔
      f - c = if v then -(b-a) else b-a := by
  have h₁ : a + c = b + f ↔ f - c = -(b - a) := by
    rw [neg_sub, sub_eq_sub_iff_add_eq_add]
    constructor <;> intro h <;> exact (by first | simpa only [add_comm] using h | simpa only [add_comm] using h.symm)
  have h₂ : a + f = b + c ↔ f - c = b - a := by
    rw [sub_eq_sub_iff_add_eq_add]
    constructor <;> intro h <;> exact (by simpa only [add_comm] using h)
  cases u <;> cases v <;> simp only [localRule,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true,← h₁,← h₂] <;>
    constructor
  all_goals
    first
    | exact fun e => e.1
    | exact fun e => e.1.symm
    | intro e; refine ⟨by first | exact e | exact e.symm,?_⟩
  · rw [show a+c+(b+f) = a+f+(b+c) by abel,e]
  · rw [show b+c+(a+f) = a+c+(b+f) by abel,e]
  · rw [show a+c+(b+f) = a+f+(b+c) by abel,← e]
  · rw [show a+f+(b+c) = a+c+(b+f) by abel,e]

def obey (v : ι → Bool) (x : ι → R) (i : ι) := if v i then -(x i) else x i

omit [Fintype ι] in
theorem valid_iff (v : ι → Bool) (t : Both p d R) :
    Valid p v (addArcs p d t) ↔ jump p (dual d) t.2 = obey v (jump p d t.1) := by
  have e (i : ι) : localRule (v i) (addArcs p d t (p.left i))
      (addArcs p d t (p.left i+1)) (addArcs p d t (p.right i))
      (addArcs p d t (p.right i+1)) ↔
      jump p (dual d) t.2 i = obey v (jump p d t.1) i := by
    obtain ⟨a,b⟩ := pair_arc p d t.1 i
    obtain ⟨c,f⟩ := pair_arc p (dual d) t.2 i
    simp only [addArcs,Pi.add_apply,a,b,c,f]
    exact local_iff (d i) (v i) _ _ _ _
  constructor
  · exact fun h => funext fun i => (e i).mp (h.cross i)
  · intro h
    have a := balanced p d t
    refine ⟨a.zero,a.gap,fun k w => ?_,fun i => (e i).mpr (congrFun h i)⟩
    exact congrArg₂ (· + ·) (linked p d t.1 (.close k w)) (linked p (dual d) t.2 (.close k w))

abbrev Pairs (p : Visits ι) (d v : ι → Bool) (R : Type) [CommRing R] :=
  {t : Both p d R // jump p (dual d) t.2 = obey v (jump p d t.1)}

theorem color_count (v : ι → Bool) (R : Type) [CommRing R] [Finite R] :
    Nat.card (Pairs g.visits (choice g) v R) = Nat.card (Colors g.visits v R) := by
  let f : Pairs g.visits (choice g) v R → Colors g.visits v R :=
    fun t => ⟨addArcs _ _ t.val,(valid_iff _ _ v _).mpr t.property⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · exact fun _ _ e => Subtype.ext (add_inj _ _ (congrArg Subtype.val e))
  · rintro ⟨z,hz⟩
    obtain ⟨t,rfl⟩ := lift_arc g (fox_balanced _ hz)
    exact ⟨⟨t,(valid_iff _ _ v _).mp hz⟩,rfl⟩
end Knot.Dehn
