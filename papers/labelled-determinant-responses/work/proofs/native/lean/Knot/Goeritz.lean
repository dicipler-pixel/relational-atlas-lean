module

public import Knot.Incidence

@[expose] public section


/-!
# Integer Goeritz determinant as a signed sum

Restricting an incidence column to rows leaves at most two nonzero entries,
of opposite sign when there are two. Expansion along a sparse column, or the
all-ones row dependence if there is none, bounds each integer minor by one.
Hence its square counts a binary coordinate basis exactly.
-/
noncomputable section
namespace Knot.Goeritz
open Knot.Cut Matrix Finset Function

variable {V ι r : Type}

/-- Either a column contains a single nonzero entry, or every column sums to zero. -/
def Shape (C : Matrix r ι ℤ) : Prop :=
  (∀ i j, (C i j).natAbs ≤ 1) ∧
  ∀ i k j, i ≠ k → C i j ≠ 0 → C k j ≠ 0 → C i j = -C k j

theorem subshape {C : Matrix r ι ℤ} (h : Shape C) {u v : Type}
    (f : u → r) (g : v → ι) (hf : Injective f) :
    Shape (C.submatrix f g) :=
  ⟨fun _ _ => h.1 _ _,fun _ _ _ ne hi hk => h.2 _ _ _ (hf.ne ne) hi hk⟩

theorem incidence_shape [DecidableEq V] (o : V) (a b : ι → V) :
    Shape (incidence o a b) := by
  constructor
  · intro i j
    simp only [incidence, of_apply]
    split_ifs <;> decide
  · intro i k j h hi hk
    have ne : i.val ≠ k.val := fun he => h (Subtype.ext he)
    simp only [incidence,of_apply] at hi hk ⊢
    split_ifs at * <;> first | omega | grind

private theorem column_zero [Fintype r] [DecidableEq r] {C : Matrix r ι ℤ}
    (h : Shape C) (j : ι)
    (ha : ∀ i, C i j ≠ 0 → ∃ k, k ≠ i ∧ C k j ≠ 0) :
    ∑ i, C i j = 0 := by
  by_cases ex : ∃ i, C i j ≠ 0
  · obtain ⟨i,hi⟩ := ex
    obtain ⟨k,ne,hk⟩ := ha i hi
    have ho := h.2 _ _ _ (Ne.symm ne) hi hk
    rw [← add_sum_erase _ _ (mem_univ i),sum_eq_single k]
    · omega
    · intro l hl lk
      by_contra hn
      have h1 := h.2 _ _ _ lk hn hk
      have h2 := h.2 _ _ _ (mem_erase.mp hl).1 hn hi
      omega
    · exact fun e => (e (mem_erase.mpr ⟨ne,mem_univ _⟩)).elim
  · push Not at ex
    exact sum_eq_zero fun i _ => ex i

private theorem det_fin_bound (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ)
    (h : Shape C) : C.det.natAbs ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases sp : ∃ j i, C i j ≠ 0 ∧ ∀ k, k ≠ i → C k j = 0
    · obtain ⟨j,i,hi,hs⟩ := sp
      rw [det_succ_column C j,sum_eq_single i]
      · rw [Int.natAbs_mul, Int.natAbs_mul,Int.natAbs_pow]
        have m := ih _ (subshape h i.succAbove j.succAbove Fin.succAbove_right_injective)
        simpa using Nat.mul_le_mul (h.1 i j) m
      · intro k _ ne
        rw [hs k ne,mul_zero,zero_mul]
      · simp
    · push Not at sp
      have dep : (fun _ => (1 : ℤ)) ᵥ* C = 0 := by
        funext j
        simpa [vecMul,dotProduct] using column_zero h j (sp j)
      have eq := congrArg (fun y => y ᵥ* C.adjugate) dep
      simp only [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one,zero_vecMul] at eq
      have z : C.det = 0 := by simpa using congrFun eq 0
      simp [z]

variable [Fintype r] [DecidableEq r] [Fintype ι] [DecidableEq ι]

theorem det_bound {C : Matrix r r ℤ} (h : Shape C) : C.det.natAbs ≤ 1 := by
  let e := (Equiv.symm (Fintype.equivFin r))
  rw [← det_submatrix_equiv_self e C]
  exact det_fin_bound _ _ (subshape h _ _ e.injective)

theorem squared_minor (B : Matrix r ι ℤ) (h : Shape B) (s : ι → Bool)
    (e : r ≃ Binet.Part s) :
    (B.submatrix id (fun i => (e i).val)).det ^ 2 =
    if Binet.isBase (B.map (fun z => (z : Bit))) s then 1 else 0 := by
  let f := fun i => (e i).val
  let X := B.submatrix id f
  let U := (B.map (fun z => (z : Bit))).submatrix id f
  let g := fun x : r → Bit => fun i : Binet.Part s => ((B.map (fun z => (z : Bit)))ᵀ *ᵥ x) i.val
  have inj : Injective g ↔ Injective Uᵀ.mulVec := by
    constructor
    · intro a x y he
      apply a
      funext i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact congrFun he j
    · intro a x y he
      apply a
      exact funext fun i => congrFun he (e i)
  have c : Fintype.card (r → Bit) = Fintype.card (Binet.Part s → Bit) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_congr e]
  have iff : Binet.isBase (B.map (fun z => (z : Bit))) s ↔ (X.det : Bit) ≠ 0 := by
    change Bijective g ↔ (Int.castRingHom Bit) X.det ≠ 0
    rw [Fintype.bijective_iff_injective_and_card, and_iff_left c, inj, mulVec_injective_iff_isUnit,
      isUnit_iff_isUnit_det, det_transpose, isUnit_iff_ne_zero, RingHom.map_det]
    rfl
  have bound : X.det.natAbs ≤ 1 := det_bound (subshape h id f injective_id)
  rw [if_congr iff rfl rfl]
  change X.det ^ 2 = _
  rcases (show X.det = -1 ∨ X.det = 0 ∨ X.det = 1 from by omega) with eq|eq|eq <;>
    rw [eq] <;> decide

theorem weighted (B : Matrix r ι ℤ) (h : Shape B) (w : ι → ℤ) :
    (B * diagonal w * Bᵀ).det = Trees.total (Binet.isBase (B.map (fun z => (z : Bit)))) w := by
  unfold Trees.total
  rw [Binet.expand, ← Fintype.sum_fiberwise (Binet.support (r := r) (ι := ι))]
  apply sum_congr (by congr 1; exact Subsingleton.elim _ _)
  intro s _
  by_cases hc : Fintype.card r = Fintype.card (Binet.Part s)
  · let e := Fintype.equivOfCardEq hc
    rw [Binet.fiber B w s e,squared_minor B h s e]
    by_cases bs : Binet.isBase (B.map (fun z => (z : Bit))) s <;> simp [bs]
  · rw [Binet.zero_fiber B w s hc]
    have no : ¬ Binet.isBase (B.map (fun z => (z : Bit))) s := mt Binet.card_of_base hc
    simp [no]

theorem gram [Fintype V] [DecidableEq V] (o : V) (a b : ι → V) (w : ι → ℤ) :
    ((incidence o a b) * diagonal w * (incidence o a b)ᵀ).det =
      Trees.total (Binet.isBase ((incidence o a b).map (fun z : ℤ => (z : Bit)))) w :=
  weighted _ (incidence_shape o a b) w

end Knot.Goeritz
