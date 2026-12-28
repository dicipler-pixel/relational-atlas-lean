module

public import Knot.Orthogonal
public import Knot.Index
public import Knot.Wir

@[expose] public section


/-! A proof for the three independently defined diagram determinants. -/
noncomputable section
namespace Knot.Dehn
open Conway Arcs Plane FoxColor Matrix
open scoped Plane
variable {ι : Type} [Fintype ι] (g : Drawing ι) {R : Type} [CommRing R]

def flow (R : Type) [CommRing R] :=
  {y : ι → R // (incidence g.visits (choice g)).map (fun z : ℤ => (z : R)) *ᵥ y = 0}

theorem signed_inj (p : Visits ι) : Function.Injective (signed p (R:=R)) := by
  intro x y e
  funext i
  have t := congrFun e i
  simp only [signed,alt] at t
  split_ifs at t <;> simpa using t

theorem exhaust [Finite R] (w : ι → R) :
    (incidence g.visits (choice g)).map (fun z : ℤ => (z : R)) *ᵥ signed g.visits w = 0 ↔
      ∃ y : Pot g.visits (dual (choice g)) R, jump _ _ y = w := by
  classical
  let f : Pot g.visits (dual (choice g)) R → flow g R := fun y =>
    ⟨signed g.visits (jump _ _ y),dual_kernel g y⟩
  have size : Nat.card (flow g R) = Nat.card (Pot g.visits (dual (choice g)) R) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:= Pot g.visits (choice g) R))
    have a := both_size g R
    unfold Both at a
    rw [Nat.card_prod,mul_comm] at a
    exact (Index.kernel_size g.visits (choice g) R).trans a.symm
  have hf : Function.Bijective f := by
    let _ := Fintype.ofFinite R
    let _ : Fintype (flow g R) := by unfold flow; exact Fintype.ofFinite _
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun _ _ e => jump_inj _ _ (signed_inj g.visits (congrArg Subtype.val e)),?_⟩
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact size.symm
  constructor
  · intro h
    obtain ⟨y,e⟩ := hf.2 ⟨signed g.visits w,h⟩
    exact ⟨y,signed_inj g.visits (congrArg Subtype.val e)⟩
  · rintro ⟨y,rfl⟩
    exact dual_kernel g y

theorem weight (v : ι → Bool) (z : ι → R) (i : ι) :
    (g.weights g.shade v i : R) * z i = signed g.visits (obey v z) i := by
  have a : (g.weights g.shade v i : R) =
      if v i then alt g.visits R (g.visits.left i) else alt g.visits R (g.visits.right i) := by
    cases h : v i <;> simp [Drawing.weights,Drawing.shade,alt,h,apply_ite Int.cast]
  rw [a,opp g i]
  cases h : v i <;> simp [signed,obey,h]

variable [DecidableEq ι] (v : ι → Bool)

theorem gram_iff [Finite R] (x : Pot g.visits (choice g) R) :
    (g.goeritz g.shade v).map (fun z : ℤ => (z : R)) *ᵥ x = 0 ↔
      ∃ y : Pot g.visits (dual (choice g)) R, jump _ _ y = obey v (jump _ _ x) := by
  rw [← exhaust]
  let B := incidence g.visits (choice g)
  let f := Int.castRingHom R
  change (B * diagonal (g.weights g.shade v) * Bᵀ).map f *ᵥ x = 0 ↔ _
  rw [Matrix.map_mul,Matrix.map_mul,transpose_map,diagonal_map (map_zero f),
    ← mulVec_mulVec,← mulVec_mulVec]
  have b : (B.map f)ᵀ *ᵥ x = jump g.visits (choice g) x := incidence_jump _ _ _
  rw [b]
  have q : diagonal (fun i => f (g.weights g.shade v i)) *ᵥ jump g.visits (choice g) x =
      signed g.visits (obey v (jump g.visits (choice g) x)) := by
    funext i
    rw [mulVec_diagonal]
    exact weight g v _ i
  rw [q]
  rfl

theorem goeritz_card (R : Type) [CommRing R] [Finite R] :
    Nat.card {x : Pot g.visits (choice g) R //
      (g.goeritz g.shade v).map (fun z : ℤ => (z : R)) *ᵥ x = 0} =
    Nat.card (Colors g.visits v R) := by
  rw [← color_count g v R]
  symm
  let f : Pairs g.visits (choice g) v R → {x : Pot g.visits (choice g) R //
      (g.goeritz g.shade v).map (fun z : ℤ => (z : R)) *ᵥ x = 0} := fun t =>
    ⟨t.val.1,(gram_iff g v _).mpr ⟨t.val.2,t.property⟩⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro x y eq
    have h : x.val.1 = y.val.1 := congrArg Subtype.val eq
    apply Subtype.ext
    refine Prod.ext h (jump_inj _ _ ?_)
    rw [x.property,y.property,h]
  · rintro ⟨x,hx⟩
    obtain ⟨y,e⟩ := (gram_iff g v _).mp hx
    exact ⟨⟨(x,y),e⟩,rfl⟩

theorem goeritz_fox (r c : ι) :
    g.determinant v = (Wir.fox g.visits v r c).det.natAbs := by
  apply Index.det_eq
  intro m hm
  exact (goeritz_card g v (ZMod m)).trans (Wir.kernel_card g v r c (ZMod m)).symm

theorem three (r c : ι) :
    g.determinant v = (Wir.fox g.visits v r c).det.natAbs ∧
    g.determinant v = (Polynomial.eval (-1 : ℤ) (Wir.alexander g v r c)).natAbs := by
  rw [Wir.specialize]
  exact ⟨goeritz_fox g v r c,goeritz_fox g v r c⟩

end Knot.Dehn
