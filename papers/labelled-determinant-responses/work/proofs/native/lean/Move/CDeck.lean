module

public import Move.CCover

@[expose] public section

/-! The actual translation of the cyclic cover intertwines the
conjugation action downstairs. Mathlib uses right-to-left loop
multiplication. A return path from n +ᵥ a to a has degree -n. -/
noncomputable section
namespace Knot.Alex.Cover
open FundamentalGroup
variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
  [AddAction ℤ E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ) (a : E)
  (n : ℤ) (q : Path (n +ᵥ a) a)

abbrev translation (hp : IsAddQuotientCoveringMap p ℤ) (n : ℤ) : E ≃ₜ E :=
  let _ : ContinuousConstVAdd ℤ E := hp.toContinuousConstVAdd
  Homeomorph.vadd n

def circuit (hp : IsAddQuotientCoveringMap p ℤ) (q : Path (n +ᵥ a) a) :
    Path (p a) (p a) :=
  (q.map hp.continuous).cast (hp.map_vadd n).symm rfl

def around (hp : IsAddQuotientCoveringMap p ℤ) (q : Path (n +ᵥ a) a) :
    FundamentalGroup X (p a) := fromPath (.mk (circuit a n hp q))

def turn (hp : IsAddQuotientCoveringMap p ℤ) (q : Path (n +ᵥ a) a) :
    FundamentalGroup E a ≃* FundamentalGroup E a :=
  (piIso (translation hp n) (x:=a) (y:=n +ᵥ a) rfl).trans (fundamentalGroupMulEquivOfPath q)

theorem circuit_number :
    number hp a (around a n hp q) = Multiplicative.ofAdd (-n) := by
  let b : p ⁻¹' {p a} := ⟨n +ᵥ a,hp.map_vadd n⟩
  let c : p ⁻¹' {p a} := ⟨a,rfl⟩
  change (hp.fundamentalGroupToMulOpposite c (around a n hp q)).unop = _
  rw [hp.fundamentalGroupToMulOpposite_eq c b]
  have h : hp.fundamentalGroupToMulOpposite b (around a n hp q) =
      MulOpposite.op (Multiplicative.ofAdd (-n)) := by
    apply hp.fundamentalGroupToMulOpposite_apply_mk_eq (Γ:=q.toContinuousMap)
    · rfl
    · exact q.source
    · change q 1 = -n +ᵥ (n +ᵥ a)
      rw [q.target,neg_vadd_vadd]
  rw [h]
  rfl

theorem translated_path (u : Path a a) :
    ((q.symm.trans ((u.map (translation hp n).continuous).trans q)).map hp.continuous) =
    (circuit a n hp q).symm.trans ((u.map hp.continuous).trans (circuit a n hp q)) := by
  erw [Path.map_trans,Path.map_trans]
  apply Path.ext
  funext t
  simp only [Path.trans_apply]
  split_ifs
  · rfl
  · exact hp.map_vadd n
  · rfl

theorem projected (w : FundamentalGroup E a) :
    down hp a (turn a n hp q w) =
      around a n hp q * down hp a w * (around a n hp q)⁻¹ := by
  suffices h : (down hp a (turn a n hp q w)).toPath =
      (around a n hp q * down hp a w * (around a n hp q)⁻¹).toPath from
    congrArg (fun z : Path.Homotopic.Quotient (p a) (p a) => fromPath z) h
  change (down hp a (turn a n hp q w)).toPath =
    (around a n hp q).toPath.symm.trans
      ((down hp a w).toPath.trans (around a n hp q).toPath)
  rw [down_path,down_path]
  have e : (turn a n hp q w).toPath =
      (Path.Homotopic.Quotient.mk q).symm.trans
        ((w.toPath.map (continuousMap (translation hp n))).trans (Path.Homotopic.Quotient.mk q)) := by
    change (Path.Homotopic.Quotient.mk q).symm.trans
      (((mapOfEq (continuousMap (translation hp n)) (x:=a) rfl) w).toPath.trans
      (Path.Homotopic.Quotient.mk q)) = _
    rw [mapOfEq_apply]
    simp only [FundamentalGroup.toPath,FundamentalGroup.toArrow,
      Path.Homotopic.Quotient.cast_rfl_rfl]
  rw [e]
  generalize w.toPath = z
  induction z using Path.Homotopic.Quotient.ind with
  | mk u => exact congrArg Path.Homotopic.Quotient.mk (translated_path hp a n q u)

variable [PathConnectedSpace E]
theorem deck_compatibility (e : Abelianization (FundamentalGroup X (p a)) ≃* Multiplicative ℤ)
    (u : Abelianization (FundamentalGroup E a)) :
    module hp a e (MulEquiv.abelianizationCongr (turn a n hp q) u) =
      shift (around a n hp q) (module hp a e u) := by
  induction u using QuotientGroup.induction_on with
  | _ w =>
    change Abelianization.of (loops hp a e (turn a n hp q w)) =
      Abelianization.of (MulAut.conjNormal (around a n hp q) (loops hp a e w))
    apply congrArg
    apply Subtype.ext
    rw [loops_apply,MulAut.conjNormal_apply,loops_apply,projected]

end Knot.Alex.Cover
