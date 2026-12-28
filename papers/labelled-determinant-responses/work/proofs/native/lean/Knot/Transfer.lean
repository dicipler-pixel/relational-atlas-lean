module

public import Knot.PlaneBracket
public import Knot.Rank
public import Knot.Binet

@[expose] public section


/-! Binary data determine the parity of each deletion and the square
of the transfer term. Lift any basis representation, without assuming
a totally unimodular integer realization. -/
noncomputable section
namespace Knot.Transfer
open Matrix Count Cut Trees Rank
variable {ι r : Type} [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r]

def repr (B : Matrix r ι F) : Matrix r ι Four := B.map lift
def mod4 (v : ι → ℤ) (i : ι) : Four := (v i : Four)
def response (B : Matrix r ι F) (v : ι → ℤ) := total (Binet.isBase B) v

omit [Fintype ι] [Fintype r] [DecidableEq ι] [DecidableEq r] in
theorem binary (B : Matrix r ι F) : (repr B).map red = B := by
  ext; simp [repr]

theorem evaluation (B : Matrix r ι F) (v : ι → ℤ) :
    (response B v : Four) = (gram (repr B) (mod4 v)).det := by
  classical
  rw [gram,Binet.weighted]
  rw [binary,response,Plane.total_expand]
  simp only [Int.cast_sum,Int.cast_ite,Int.cast_prod,
    Int.cast_one,Int.cast_zero,mod4]

omit [Fintype ι] [DecidableEq r] [Fintype r] in
theorem drop_eq (v : ι → ℤ) (i : ι) : mod4 (dropAt v i) = dropAt (mod4 v) i := by
  funext j; simp [dropAt,mod4]

variable (B : Matrix r ι F) (p x : ι → F)
local notation "G" => gram (repr B) (mod4 (weight p x))
local notation "T" => transfer (repr B) (mod4 (weight p x))

omit [DecidableEq r] [Fintype r] in
theorem gram_red : (G).map red = B * Bᵀ := by
  ext i j
  have h (k : ι) : red (mod4 (weight p x) k) = 1 := by
    unfold mod4 weight
    split <;> decide
  rw [Matrix.map_apply, gram_apply,map_sum,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp [h,repr]

theorem odd (hu : IsUnit (B * Bᵀ).det) : red (G).det = 1 := by
  rw [RingHom.map_det]
  change ((G).map red).det = 1
  rw [gram_red]
  exact (show ∀ a : F, a ≠ 0 → a = 1 by decide) _ hu.ne_zero

theorem unit (hu : IsUnit (B * Bᵀ).det) : IsUnit (G).det := by
  rw [isUnit_iff_exists_inv]
  exact ⟨(G).det,(show ∀ a : Four, red a = 1 → a*a = 1 by decide) _ (odd B p x hu)⟩

theorem transfer_red (hu : IsUnit (B * Bᵀ).det) :
    (T).map red = Bᵀ * (B * Bᵀ)⁻¹ * B := by
  have eq : (G⁻¹).map red = (B*Bᵀ)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← gram_red B p x, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ (unit B p x hu)]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have tr : (repr B)ᵀ.map red = Bᵀ := by ext; simp [repr]
  unfold transfer
  rw [Matrix.map_mul, Matrix.map_mul, tr,eq,binary]

theorem avoid (hu : IsUnit (B * Bᵀ).det) (i : ι)
    (hi : (Bᵀ * (B*Bᵀ)⁻¹ * B) i i = 1 + p i) :
    red (response B (dropAt (weight p x) i) : Four) = p i := by
  have t : red (T i i) = 1 + p i := by
    exact (congrArg (fun X : Matrix ι ι F => X i i) (transfer_red B p x hu)).trans hi
  have w : red (mod4 (weight p x) i) = 1 := by
    unfold mod4 weight; split <;> decide
  rw [evaluation,drop_eq,Rank.one _ _ (unit B p x hu),map_mul,map_sub,map_one,map_mul,
      w, t, odd B p x hu]
  exact (show ∀ b : F, 1 * (1 - 1 * (1 + b)) = b by decide) _

theorem product (hu : IsUnit (B * Bᵀ).det) (i j : ι) (ne : i ≠ j)
    (a : F) (hij : (Bᵀ * (B*Bᵀ)⁻¹ * B) i j = a) :
    (response B (dropAt (weight p x) i) : Four) * response B (dropAt (weight p x) j) -
    (response B (weight p x) : Four) * response B (dropAt (dropAt (weight p x) i) j) =
    mod4 (weight p x) i * mod4 (weight p x) j * lift a := by
  have t : red (T i j) = a := by
    exact (congrArg (fun X : Matrix ι ι F => X i j) (transfer_red B p x hu)).trans hij
  have h₁ : (G).det ^ 2 = 1 :=
    (show ∀ z : Four, red z = 1 → z^2 = 1 by decide) _ (odd B p x hu)
  have h₂ : (T i j)^2 = lift a := by
    rw [← t]
    exact (show ∀ z : Four, z^2 = lift (red z) by decide) _
  simp only [evaluation,drop_eq]
  rw [Rank.cross _ _ (unit B p x hu) i j ne,h₁,h₂,one_mul]

end Knot.Transfer
