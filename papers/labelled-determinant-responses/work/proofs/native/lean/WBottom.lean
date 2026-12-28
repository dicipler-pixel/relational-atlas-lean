module
public import WBand

@[expose] public section
noncomputable section
namespace Knot.Stem.Trace
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Relay Set unitInterval Real
variable {C : ClassicalProjection} {k : C.KnotLift} {h : ℝ} (w : High C k h)

/-- Lower the meridian to any prescribed level below the isolated strand.
The two endpoints move down columns that miss the entire projected curve. -/
theorem bottom (p : Domain C) (z : ℝ) (hz : z < k.height p.val.1) :
    ∃ (x y : C.Complement k) (a : Chord C k x y),
    x.val = (C.f p.val.1 + (-p.val.2) • normal C p.val.1,z) ∧
    y.val = (C.f p.val.1 + p.val.2 • normal C p.val.1,z) ∧
    clear C k x ∧ clear C k y ∧ element w p = closed (stems w) (.mk (chord C k a)) := by
  let l := C.f p.val.1 + (-p.val.2) • normal C p.val.1
  let r := C.f p.val.1 + p.val.2 • normal C p.val.1
  have u : |-p.val.2| ≤ p.val.2 := by rw [abs_neg,abs_of_pos p.property.2.1]
  have v : |p.val.2| ≤ p.val.2 := (abs_of_pos p.property.2.1).le
  have a : Band p (l,z) := ⟨_,rfl,u⟩
  have b : Band p (r,z) := ⟨_,rfl,v⟩
  let x : C.Complement k := ⟨(l,z),safe_low p a hz⟩
  let y : C.Complement k := ⟨(r,z),safe_low p b hz⟩
  have dep (i : I) : (Path.segment x.val y.val i).2 = z := by
    rw [Path.segment_apply,AffineMap.lineMap_apply_module,Prod.snd_add,Prod.smul_snd,Prod.smul_snd]
    change (1-(i:ℝ)) • z + (i:ℝ) • z = z
    rw [←add_smul,sub_add_cancel,one_smul]
  have d : Chord C k x y := fun i => safe_low p (band_segment p a b i) ((dep i).trans_lt hz)
  have hx : clear C k x := off_normal p rfl u (neg_ne_zero.mpr p.property.2.1.ne')
  have hy : clear C k y := off_normal p rfl v p.property.2.1.ne'
  refine ⟨x,y,d,rfl,rfl,hx,hy,?_⟩
  let A := lower (k:=k) p
  let B := chord C k d
  have ok (s t : I) : Path.segment (A t).val (B t).val s ∈ missing C k := by
    rcases eq_or_lt_of_le s.property.1 with e|e
    · rw [show s = 0 from Subtype.ext e.symm,Path.source]
      exact (A t).property
    have h := lower_band (k:=k) p t
    exact safe_low p (band_segment p h.1 (band_segment p a b t) s)
      (low_segment p h.2 ((dep t).trans_lt hz) s e)
  let F : A.toContinuousMap.Homotopy B.toContinuousMap := {
    toFun i := ⟨_,ok i.1 i.2⟩
    continuous_toFun := by simp only [Path.segment_apply,AffineMap.lineMap_apply_module]; fun_prop
    map_zero_left t := Subtype.ext (Path.source _)
    map_one_left t := Subtype.ext (Path.target _) }
  have e0 : (A 0).val.1 = x.val.1 := by rw [A.source]; exact start_left p
  have e1 : (A 1).val.1 = y.val.1 := by rw [A.target]; exact end_right p
  have col (t : I) (e : (A t).val.1 = (B t).val.1) (s : I) :
      (F (s,t)).val.1 = (B t).val.1 := by
    change (Path.segment (A t).val (B t).val s).1 = _
    rw [Path.segment_apply,AffineMap.lineMap_apply_module,Prod.fst_add,Prod.smul_fst,Prod.smul_fst,
      e,←add_smul,sub_add_cancel,one_smul]
  rw [split_circle]
  apply move_sky w A B F
    (off_normal p (start_left p) u (neg_ne_zero.mpr p.property.2.1.ne'))
    (off_normal p (end_right p) v p.property.2.1.ne') hx hy
  · intro s q hq eq
    have t := col 0 (by rwa [B.source]) s
    rw [B.source] at t
    exact (hx ⟨q,hq,eq.trans t⟩).elim
  · intro s q hq eq
    have t := col 1 (by rwa [B.target]) s
    rw [B.target] at t
    exact (hy ⟨q,hq,eq.trans t⟩).elim

end Knot.Stem.Trace
