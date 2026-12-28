module
public import WBottom
public import CrossArc

@[expose] public section
noncomputable section
namespace Knot.Sheets.Lanes.Rails
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Relay Knot.Stem.Trace
open Set unitInterval FundamentalGroup

variable {C : ClassicalProjection} {k : C.KnotLift}
variable (T : Rails C k) (w : High C k T.high)

theorem shadow {x : C.Complement k} (cx : clear C k x) : Clear C.f x.val.1 0 1 := by
  intro u h e
  exact cx ⟨_,⟨(u : AddCircle (1:ℝ)),rfl⟩,by rw [C.projection.spaceCurve_apply k h]; exact e⟩

theorem pass_split {x : C.Complement k} (cx : clear C k x) (tail : Path x T.finish)
    (ht : ∀ s, (tail s).val.2 = T.low) :
    Path.Homotopic.Quotient.mk (T.pass (shadow cx)) =
      .mk ((stem w cx).trans tail) := by
  apply pull_unique (shadow cx)
  · unfold pass
    exact pull_walk (shadow cx) _
  · apply Within.join
    · unfold stem
      apply Within.join
      · exact fun _ _ => (T.safe _).1
      · intro t u
        change (mix u x.val.1 x.val.1,_) ∈ missing C k
        rw [fixed_mix]
        exact off (shadow cx) _
    · intro t u
      change (_, (tail t).val.2) ∈ missing C k
      rw [ht]
      exact (T.safe _).2
  · exact fun q => (T.safe q).1
  · exact fun q => (T.safe q).2

theorem chord_pass {x y : C.Complement k} (cx : clear C k x) (cy : clear C k y)
    (hx : x.val.2 = T.low) (hy : y.val.2 = T.low) (a : Chord C k x y) :
    closed (stems w) (.mk (chord C k a)) =
      circuit (.refl T.start) (.mk (T.pass (shadow cx))) (.mk (T.pass (shadow cy))) := by
  let q : Path y T.finish := {
    toFun s := ⟨(Path.segment y.val.1 0 s,T.low),(T.safe _).2⟩
    continuous_toFun := by fun_prop
    source' := by apply Subtype.ext; rw [Path.source]; exact Prod.ext rfl hy.symm
    target' := by apply Subtype.ext; rw [Path.target]; rfl }
  have dep (s : I) : (chord C k a s).val.2 = T.low := by
    change (Path.segment x.val y.val s).2 = _
    rw [Path.segment_apply,AffineMap.lineMap_apply_module,Prod.snd_add,Prod.smul_snd,
      Prod.smul_snd,hx,hy,←add_smul,sub_add_cancel,one_smul]
  have h (s : I) : (((chord C k a).trans q) s).val.2 = T.low := by
    rw [Path.trans_apply]
    split
    · exact dep _
    · rfl
  rw [pass_split T w cx _ h,pass_split T w cy q (fun _ => rfl)]
  erw [
    Path.Homotopic.Quotient.mk_trans (stem w cx) ((chord C k a).trans q),
    Path.Homotopic.Quotient.mk_trans (chord C k a) q,
    Path.Homotopic.Quotient.mk_trans (stem w cy) q,
    ← Path.Homotopic.Quotient.trans_assoc,cancel_tail]
  unfold closed circuit
  erw [stems_eq w cx,stems_eq w cy,Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_assoc,show (Path.Homotopic.Quotient.refl T.start).symm = .refl T.start from rfl,
    Path.Homotopic.Quotient.trans_refl]
  rfl

theorem inverted {X : Type} [TopologicalSpace X] {x y : X} (a b : Q x y) :
    circuit (.refl x) a b = (circuit (.refl x) b a)⁻¹ := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
  unfold circuit
  simp only [Path.Homotopic.Quotient.refl_trans,show (Path.Homotopic.Quotient.refl x).symm = .refl x from rfl,
    Path.Homotopic.Quotient.trans_refl]
  change fromPath _ = fromPath ((Path.Homotopic.Quotient.mk q).trans
    (Path.Homotopic.Quotient.mk p).symm).symm
  rw [← Path.Homotopic.Quotient.mk_symm p,← Path.Homotopic.Quotient.mk_trans q p.symm,
    ← Path.Homotopic.Quotient.mk_symm (q.trans p.symm),Path.trans_symm,Path.symm_symm,
    Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm]

theorem normal_slice (p : Domain C) (d : ℝ) (a : |d| = p.val.2) (b : Bool)
    (sign : if b then 0 < d else d < 0) :
    C.f p.val.1 + d • normal C p.val.1 ∈ slice C.f (deriv C.f) b p.val.1 := by
  constructor
  · rw [add_sub_cancel_left]
    unfold positive
    rw [cross_smul]
    split at sign <;> rename_i e <;> simp only [e,ite_true]
    · exact mul_pos sign (oriented C _)
    · exact neg_pos.mpr (mul_neg_of_neg_of_pos sign (oriented C _))
  · intro u hu
    rw [add_sub_cancel_left,smul_smul]
    apply p.property.2.2
    · rw [abs_mul,a,abs_of_pos hu.1]
      exact mul_le_of_le_one_left p.property.2.1.le hu.2
    · exact mul_ne_zero hu.1.ne' (abs_pos.mp (a.trans_gt p.property.2.1))

theorem slot_time {j : ℕ} (hj : j ≤ Fintype.card C.Site * 2) {t : ℝ}
    (ht : t ∈ C.projection.slot j) : t ∈ Icc (0:ℝ) 1 := by
  change j ≤ Fintype.card C.projection.Site * 2 at hj
  have a : 0 ≤ C.projection.lower j := by
    unfold Projection.lower
    split
    · exact le_rfl
    · exact (C.projection.interior (j-1) (by omega)).1.le
  have b : C.projection.upper j ≤ 1 := by
    unfold Projection.upper
    split
    · exact (C.projection.interior j (by assumption)).2.le
    · exact le_rfl
  exact ⟨a.trans ht.1.le,ht.2.le.trans b⟩

theorem element_loop (j : ℕ) (hj : j ≤ Fintype.card C.Site * 2)
    (p : Domain C) (hp : p.val.1 ∈ C.projection.slot j) :
    element w p = (T.loop j)⁻¹ := by
  obtain ⟨x,y,a,hx,hy,cx,cy,e⟩ := bottom w p T.low (T.height _ (slot_time hj hp)).1
  have z := p.property.2.1
  have l : x.val.1 ∈ slice C.f (deriv C.f) false p.val.1 := by
    rw [hx]
    exact normal_slice p (-p.val.2) (by rw [abs_neg,abs_of_pos z]) false (neg_neg_of_pos z)
  have r : y.val.1 ∈ slice C.f (deriv C.f) true p.val.1 := by
    rw [hy]
    exact normal_slice p p.val.2 (abs_of_pos z) true z
  rw [e,T.chord_pass w cx cy (by rw [hx]) (by rw [hy]),loop,
    T.side_eq hj hp r,T.side_eq hj hp l]
  exact inverted _ _

end Knot.Sheets.Lanes.Rails
