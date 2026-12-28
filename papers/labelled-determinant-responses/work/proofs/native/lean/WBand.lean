module
public import WHom

@[expose] public section
noncomputable section
namespace Knot.Stem.Trace
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Relay Set unitInterval Real
variable {C : ClassicalProjection} {k : C.KnotLift} {h : ℝ} (w : High C k h)
variable (p : Domain C)

def Band (x : Pt × ℝ) := ∃ d : ℝ, x.1 = C.f p.val.1 + d • normal C p.val.1 ∧ |d| ≤ p.val.2

theorem band_segment {x y : Pt × ℝ} (a : Band p x) (b : Band p y) (s : I) :
    Band p (Path.segment x y s) := by
  obtain ⟨d,e,f⟩ := a
  obtain ⟨d',e',f'⟩ := b
  refine ⟨(1-(s:ℝ))*d+s*d',?_,?_⟩
  · rw [Path.segment_apply,AffineMap.lineMap_apply_module,Prod.fst_add,
      Prod.smul_fst,Prod.smul_fst,e,e',smul_add,smul_add,add_add_add_comm,
      ← add_smul,sub_add_cancel,one_smul,add_smul,mul_smul,mul_smul]
  · exact abs_le.mpr (convex_Icc (-p.val.2) p.val.2 (abs_le.mp f) (abs_le.mp f')
      (one_sub_nonneg s) (nonneg s) (sub_add_cancel _ _))

theorem safe_low {x : Pt × ℝ} (a : Band p x) (l : x.2 < k.height p.val.1) :
    x ∈ missing C k := by
  obtain ⟨d,e,b⟩ := a
  have u := disk_off C k p.property (d,x.2 - k.height p.val.1) b
    (fun h => (sub_ne_zero.mpr l.ne) (congrArg Prod.snd h))
  simpa [plane,←e] using u

theorem low_segment {x y : Pt × ℝ} (a : x.2 ≤ k.height p.val.1)
    (b : y.2 < k.height p.val.1) (s : I) (t : 0 < (s:ℝ)) :
    (Path.segment x y s).2 < k.height p.val.1 := by
  simp only [Path.segment_apply,AffineMap.lineMap_apply_module,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  nlinarith [mul_lt_mul_of_pos_left b t,mul_le_mul_of_nonneg_left a (one_sub_nonneg s)]

def lower := (loop C k p).subpath halfTime 1

theorem lower_band (s : I) : Band p (lower (k:=k) p s).val ∧
    (lower (k:=k) p s).val.2 ≤ k.height p.val.1 := by
  have hi : lower (k:=k) p s ∈ range ((loop C k p).subpath halfTime 1) := ⟨_,rfl⟩
  rw [Path.range_subpath_of_le _ _ _ (show halfTime ≤ (1 : I) from halfTime.property.2)] at hi
  obtain ⟨u,hu,e⟩ := hi
  rw [← e,loop_val]
  constructor
  · refine ⟨(circlePoint p.val.2 u).1,rfl,?_⟩
    simp only [circlePoint,abs_mul,abs_of_pos p.property.2.1]
    exact mul_le_of_le_one_right p.property.2.1.le (abs_cos_le_one _)
  · apply add_le_of_nonpos_right
    apply mul_nonpos_of_nonneg_of_nonpos p.property.2.1.le
    have l : (1/2:ℝ) ≤ u := hu.1
    have g : (u:ℝ) ≤ 1 := u.property.2
    rw [← sin_sub_two_pi]
    apply sin_nonpos_of_nonpos_of_neg_pi_le <;> nlinarith [pi_pos]

theorem start_left : (loop C k p halfTime).val.1 = C.f p.val.1 + (-p.val.2) • normal C p.val.1 := by
  simp [loop_val,plane,circlePoint,halfTime,show 2*π*2⁻¹ = π by ring]

theorem end_right : (loop C k p 1).val.1 = C.f p.val.1 + p.val.2 • normal C p.val.1 := by
  rw [loop_val]
  simp [plane,circlePoint]

end Knot.Stem.Trace
