module

public import Knot.Wir
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public section


/-! Derive the Alexander cofactor from actual free-group relators.
For column j, a generator a acts by z ↦ δ(a,j) + Tz. The constant
term of the affine action (its value at zero) is the abelianized
Fox derivative. We prove the derivative rule for every group word
and evaluate it on the conjugation relators b a b⁻¹ d⁻¹. -/
noncomputable section
namespace Knot.Wir
open LaurentPolynomial

variable {ι : Type} [DecidableEq ι]

def generator (j a : ι) : Equiv.Perm (LaurentPolynomial ℤ) where
  toFun z := C (ind a j) + T 1 * z
  invFun z := T (-1) * (z - C (ind a j))
  left_inv z := by dsimp only; rw [add_sub_cancel_left,← mul_assoc,← T_add,neg_add_cancel,T_zero,one_mul]
  right_inv z := by dsimp only; rw [← mul_assoc,← T_add,add_neg_cancel,T_zero,one_mul,add_sub_cancel]

def action (j : ι) := FreeGroup.lift (generator j)

def exponent (w : FreeGroup ι) : ℤ :=
  (FreeGroup.lift (fun _ : ι => Multiplicative.ofAdd (1 : ℤ)) w).toAdd

def derivative (j : ι) (w : FreeGroup ι) : LaurentPolynomial ℤ := action j w 0

theorem derivative_of (j i : ι) : derivative j (FreeGroup.of i) = C (ind i j) := by
  unfold derivative action
  rw [FreeGroup.lift_apply_of]
  change C (ind i j) + T 1 * (0 : LaurentPolynomial ℤ) = _
  rw [mul_zero,add_zero]

theorem affine (j : ι) (u : FreeGroup ι) (z : LaurentPolynomial ℤ) :
    action j u z = derivative j u + T (exponent u) * z := by
  unfold derivative
  induction u using FreeGroup.induction_on generalizing z with
  | one => simp [exponent]
  | of i =>
    simp only [action,exponent,FreeGroup.lift_apply_of]
    change C (ind i j) + T 1 * z = C (ind i j) + T 1 * 0 + T 1 * z
    rw [mul_zero,add_zero]
  | inv_of i _ =>
    simp only [action,exponent,map_inv,FreeGroup.lift_apply_of]
    change T (-1) * (z - C (ind i j)) =
      T (-1) * (0 - C (ind i j)) + T (-1) * z
    rw [mul_sub,mul_sub,mul_zero]
    abel
  | mul x y hx hy =>
    have h : exponent (x*y) = exponent x + exponent y := by simp [exponent]
    rw [map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hx,hx (action j y 0),hy,h,T_add]
    ring

theorem derivative_mul (j : ι) (u v : FreeGroup ι) :
    derivative j (u * v) = derivative j u + T (exponent u) * derivative j v := by
  unfold derivative
  rw [map_mul,Equiv.Perm.mul_apply]
  exact affine _ _ _

def conjugation (b a d : ι) : FreeGroup ι :=
  FreeGroup.of b * FreeGroup.of a * (FreeGroup.of b)⁻¹ * (FreeGroup.of d)⁻¹

theorem derivative_inv (j a : ι) :
    derivative j (FreeGroup.of a)⁻¹ = -(T (-1) * C (ind a j)) := by
  unfold derivative action
  rw [map_inv,FreeGroup.lift_apply_of]
  change T (-1) * (0 - C (ind a j)) = _
  rw [zero_sub,mul_neg]

theorem derivative_relator (j b a d : ι) :
    derivative j (conjugation b a d) =
      T 1 * C (ind a j) + (1 - T 1) * C (ind b j) - C (ind d j) := by
  have e₁ : exponent (FreeGroup.of b) = 1 := by simp [exponent]
  have e₂ : exponent (FreeGroup.of b * FreeGroup.of a) = 1 + 1 := by simp [exponent]
  have e₃ : exponent (FreeGroup.of b * FreeGroup.of a * (FreeGroup.of b)⁻¹) = 1 := by
    simp [exponent]
  have cancel : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add,add_neg_cancel,T_zero]
  unfold conjugation
  rw [derivative_mul,derivative_mul,derivative_mul,derivative_of,derivative_of,
    derivative_inv,derivative_inv,e₁,e₂,e₃,T_add]
  rw [mul_neg,mul_neg,← mul_assoc (T 1 * T 1),← mul_assoc (T 1) (T (-1)),
    mul_assoc (T 1) (T 1) (T (-1)),cancel]
  ring

variable [Fintype ι] (g : Drawing ι) (v : ι → Bool) (r c : ι)

/-- The overpassing generator conjugates one underpassing generator
to the other. The conjugation direction comes from the tangent order
and the overpass choice. -/
def relator (i : ι) : FreeGroup ι :=
  let a := incoming g.visits v r i
  let b := upper g.visits v r i
  let s := g.turn i ^^ v i
  conjugation b (if s then a else i) (if s then i else a)

def jacobian : Matrix (Key r) (Key r) (LaurentPolynomial ℤ) :=
  Matrix.of fun i j => derivative (column r c j) (relator g v r i.val)

theorem jacobian_eq :
    jacobian g v r c = Polynomial.toLaurent.mapMatrix (alexanderMatrix v r c g) := by
  ext i j : 1
  simp only [jacobian,relator,Matrix.of_apply,derivative_relator, RingHom.mapMatrix_apply,
    Matrix.map_apply,alexanderMatrix,alexanderRow,map_sub,map_add,map_mul,
    Polynomial.toLaurent_X,Polynomial.toLaurent_C,map_one]

theorem jacobian_det : (jacobian g v r c).det = Polynomial.toLaurent (alexander g v r c) := by
  rw [jacobian_eq,alexander, RingHom.map_det]

theorem jacobian_specialize :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (jacobian g v r c).det =
      (fox g.visits v r c).det := by
  rw [jacobian_det,eval₂_toLaurent]
  exact specialize g v r c

end Knot.Wir
