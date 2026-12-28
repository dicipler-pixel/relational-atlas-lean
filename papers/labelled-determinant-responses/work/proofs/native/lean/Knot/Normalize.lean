module

public import Knot.Conway
public import Knot.Cut

@[expose] public section


/-!
# Normalizing the four switched totals

At each vertex of the two-switch square, choose the signed lift congruent
to one modulo four. The factors relating these choices are dictated just
by the parity of the two deletion totals. Multiplying diagonally first lets
us cancel four in the integers, before reducing modulo four.
-/
namespace Knot.Normalize
open Knot.Cut Knot.Bracket

def base (a : Four) : ℤ := if a = 1 then 1 else -1
def sw (u : Bit) : ℤ := if u = 1 then 1 else -1

private theorem lift_code (z e : ℤ) (he : e.natAbs = 1) (h : (↑(e*z) : Four) = 1) :
    ∃ k : ℤ, e*z = 1+4*k ∧ code z.natAbs = (k : Four) := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (e*z) 4).mp
    (by rw [Int.cast_one]; exact h.symm)
  have eq : e*z = 1+4*k := by omega
  have c := Conway.normalize (e*z) (-k) 0 (by omega)
  refine ⟨k,eq,?_⟩
  simpa only [Int.natAbs_mul,he,one_mul,Int.cast_neg,neg_neg] using c

private theorem signs (a b c d : Four) (ha : red a = 1) :
    ((base a : Four)*a = 1) ∧
    ((base a : Four)*sw (red b)*(2*b-a) = 1) ∧
    ((base a : Four)*sw (red c)*(2*c-a) = 1) ∧
    ((base a : Four)*sw (red b)*sw (red c)*(4*d-2*c-2*b+a) = 1) := by
  have q : ∀ x y : Four, red x = 1 →
      (base x : Four) * x = 1 ∧ (base x : Four) * sw (red y) * (2*y-x) = 1 := by decide
  have p : ∀ x y z : Four, red x = 1 →
      (base x : Four) * sw (red y) * sw (red z) * (0 - 2*z-2*y+x) = 1 := by decide
  rw [show (4 : Four) = 0 by decide,zero_mul]
  exact ⟨(q a b ha).1,(q a b ha).2,(q a c ha).2,p a b c ha⟩

/-- a is the baseline, b and c delete either site, and d deletes both. -/
theorem mixed (a b c d : ℤ) (u v : Bit) (ha : red (a : Four) = 1)
    (hb : red (b : Four) = u) (hc : red (c : Four) = v) :
    code (2*b-a).natAbs + code (2*c-a).natAbs - code a.natAbs -
      code (4*d-2*c-2*b+a).natAbs =
      (if u = v then (1 : Four) else -1) * ((b : Four)*c - (a : Four)*d) := by
  have H := signs a b c d ha
  rw [hb,hc] at H
  obtain ⟨h₀,h₁,h₂,h₃⟩ := H
  let g := base a
  have g1 : g.natAbs = 1 := by unfold g base; split <;> decide
  have g2 : g^2 = 1 := by unfold g base; split <;> decide
  have s1 : ∀ t : Bit, (sw t).natAbs = 1 := by decide
  obtain ⟨z₀,e₀,c₀⟩ := lift_code a g g1 (by rw [Int.cast_mul]; exact h₀)
  obtain ⟨z₁,e₁,c₁⟩ := lift_code (2*b-a) (g*sw u) (by simp only [Int.natAbs_mul,g1,s1,one_mul])
    (by push_cast; exact h₁)
  obtain ⟨z₂,e₂,c₂⟩ := lift_code (2*c-a) (g*sw v) (by simp only [Int.natAbs_mul,g1,s1,one_mul])
    (by push_cast; exact h₂)
  obtain ⟨z₃,e₃,c₃⟩ := lift_code (4*d-2*c-2*b+a) (g*sw u*sw v) (by simp only [Int.natAbs_mul,g1,s1,one_mul])
    (by push_cast; exact h₃)
  have eq : z₁ + z₂ - z₀ - z₃ + 4*(z₁*z₂-z₀*z₃) = sw u * sw v * (b*c-a*d) := by
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    calc
      _ = (1+4*z₁)*(1+4*z₂)-(1+4*z₀)*(1+4*z₃) := by ring
      _ = 4 * (sw u * sw v * (b*c-a*d)) := by
        rw [← e₀,← e₁,← e₂,← e₃]
        calc
          _ = 4 * g^2 * (sw u * sw v * (b*c-a*d)) := by ring
          _ = _ := by rw [g2,mul_one]
  have e := congrArg (fun t : ℤ => (t : Four)) eq
  push_cast at e
  have sg : ∀ x y : Bit, (sw x : Four) * sw y = if x = y then 1 else -1 := by decide
  rw [show (4:Four) = 0 by decide,zero_mul,add_zero,sg] at e
  rw [c₀,c₁,c₂,c₃]
  exact e

end Knot.Normalize
