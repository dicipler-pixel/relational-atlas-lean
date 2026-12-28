module

public import Move.Recovery

@[expose] public section


/-! Recover a nonzero determinant up to Laurent units. No UFD
hypothesis on a presentation module, normalization oracle or bounds on
degree or coefficient height are inputs. -/
noncomputable section
namespace Knot.Cyclic
open Polynomial Matrix Index
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def Same (p q : ℤ[X]) : Prop :=
  ∃ a b : ℕ, X^a * p = X^b * q ∨ X^a * p = -(X^b * q)

theorem coprime_eval {p : ℤ[X]} {t : ℤ} (h : IsCoprime t (eval 0 p)) :
    IsCoprime t (eval t p) := by
  have d : t ∣ eval t p - eval 0 p := by
    simpa using (eval_dvd (x:=t) (X_sub_C_dvd_sub_C_eval (p:=p) (a:=0)))
  obtain ⟨q,hq⟩ := d
  rw [sub_eq_iff_eq_add'.mp hq]
  exact h.add_mul_left_right q

def specialize (A : Matrix ι ι ℤ[X]) (t : ℤ) := (evalRingHom t).mapMatrix A

theorem specialize_det (A : Matrix ι ι ℤ[X]) (t : ℤ) :
    (specialize A t).det = eval t A.det := (RingHom.map_det (evalRingHom t) A).symm

theorem strip (P : ℤ[X]) (h : P ≠ 0) : ∃ (a : ℕ) (p : ℤ[X]),
    P = X^a * p ∧ eval 0 p ≠ 0 := by
  obtain ⟨q,a,b⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h 0
  exact ⟨_,q,by simpa using a,fun he => b (dvd_iff_isRoot.mpr he)⟩

theorem read_at (A : Matrix ι ι ℤ[X]) {a : ℕ} {p : ℤ[X]} (d : A.det = X ^ a * p)
    (t : ℤ) (ht : t ≠ 0) (m : ℕ) [NeZero m]
    (h : m.Coprime t.natAbs) (u : (eval t p).natAbs ∣ m) :
    count (specialize A t) m = (eval t p).natAbs := by
  let : NeZero (t.natAbs ^ a) := ⟨pow_ne_zero _ (Int.natAbs_ne_zero.mpr ht)⟩
  apply coprime_part _ _ _ _ (h.pow_right a) u
  rw [specialize_det,d,eval_mul,eval_pow,eval_X,Int.natAbs_mul,Int.natAbs_pow]

theorem unit_mod {t z : ℤ} (e : IsCoprime t z) : IsUnit (t : ZMod z.natAbs) := by
  have h := e.map (Int.castRingHom (ZMod z.natAbs))
  have h0 : (z : ZMod z.natAbs) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact isCoprime_zero_right.mp (by simpa only [Int.coe_castRingHom,h0] using h)

theorem recover (A : Matrix ι ι ℤ[X]) (B : Matrix κ κ ℤ[X]) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (h : ∀ (m : ℕ) [NeZero m] (t : ℤ), IsUnit (t : ZMod m) →
      count (specialize A t) m = count (specialize B t) m) :
    Same A.det B.det := by
  obtain ⟨a,p,dp,hp⟩ := strip _ ha
  obtain ⟨b,q,dq,hq⟩ := strip _ hb
  let c := eval 0 (p*q)
  have hc : c ≠ 0 := by rw [show c = _ from eval_mul]; exact mul_ne_zero hp hq
  have inf := Set.infinite_range_of_injective
    (show Function.Injective (fun x : ℤ => 1 + x * c) from
      fun _ _ eq => mul_right_cancel₀ hc (add_left_cancel eq))
  have non : p*q ≠ 0 := fun he => hc (by unfold c; rw [he,eval_zero])
  have sq : p^2 = q^2 := by
    apply eq_of_infinite_eval_eq
    apply (((inf.sdiff (finite_setOfPred_isRoot non)).sdiff (Set.finite_singleton (0:ℤ)))).mono
    rintro t ⟨⟨⟨x,hx⟩,h0⟩,ht⟩
    have ht' : t ≠ 0 := ht
    have e : IsCoprime t (eval t (p*q)) := by
      apply coprime_eval
      rw [← hx]
      exact isCoprime_one_left.add_mul_right_left x
    let m := (eval t (p*q)).natAbs
    let : NeZero m := ⟨Int.natAbs_ne_zero.mpr h0⟩
    have cp : m.Coprime t.natAbs := by
      rw [Nat.coprime_iff_gcd_eq_one,← Int.gcd_eq_natAbs,← Int.isCoprime_iff_gcd_eq_one]
      exact e.symm
    have cm : m = (eval t p).natAbs * (eval t q).natAbs := by
      simp only [m,eval_mul,Int.natAbs_mul]
    have vals := h m t (unit_mod e)
    rw [read_at _ dp t ht' m cp (by rw [cm]; exact dvd_mul_right _ _),
      read_at _ dq t ht' m cp (by rw [cm]; exact dvd_mul_left _ _)] at vals
    change eval t _ = eval t _
    rw [eval_pow,eval_pow,sq_eq_sq_iff_eq_or_eq_neg]
    exact Int.natAbs_eq_natAbs_iff.mp vals
  refine ⟨b,a,?_⟩
  rw [dp,dq,← mul_assoc,← mul_assoc,mul_comm (X ^ b) (X ^ a)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
  · exact Or.inl (by rw [e])
  · exact Or.inr (by rw [e,mul_neg])

theorem at_minus_one {p q : ℤ[X]} (h : Same p q) :
    (eval (-1) p).natAbs = (eval (-1) q).natAbs := by
  obtain ⟨a,b,h⟩ := h
  rcases h with e|e <;>
    simpa [Int.natAbs_mul,Int.natAbs_pow] using
      congrArg (fun f : ℤ[X] => (eval (-1) f).natAbs) e
end Knot.Cyclic
