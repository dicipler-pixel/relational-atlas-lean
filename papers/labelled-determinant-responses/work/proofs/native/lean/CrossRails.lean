module
public import CrossShrink

@[expose] public section
noncomputable section
open Set Metric Topology Filter unitInterval FundamentalGroup
namespace Knot.Sheets.Lanes
open Knot.Geometry Knot.Winding

structure Rails (C : ClassicalProjection) (k : C.KnotLift) where
  high : ℝ
  low : ℝ
  height : ∀ t ∈ Icc (0:ℝ) 1, k.height t ∈ Ioo low high

theorem rails (C : ClassicalProjection) (k : C.KnotLift) : Nonempty (Rails C k) := by
  have comp := (show IsCompact (Icc (0:ℝ) 1) from isCompact_Icc).image k.continuous
  obtain ⟨u,hu⟩ := comp.bddAbove
  obtain ⟨l,hl⟩ := comp.bddBelow
  exact ⟨⟨u+1,l-1,fun _ h => ⟨(sub_one_lt _).trans_le (hl (mem_image_of_mem _ h)),
    (hu (mem_image_of_mem _ h)).trans_lt (lt_add_one _)⟩⟩⟩

variable {C : ClassicalProjection} {k : C.KnotLift}
namespace Rails
variable (T : Rails C k)
theorem safe (q : Pt) : (q,T.high) ∈ missing C k ∧ (q,T.low) ∈ missing C k := by
  constructor <;> rintro ⟨t,e⟩ <;> obtain ⟨u,hu,rfl⟩ := AddCircle.eq_coe_Ico t <;>
    rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self hu)] at e <;>
    have h := T.height u (Ico_subset_Icc_self hu)
  · exact h.2.ne (Prod.mk.inj e).2
  exact h.1.ne (Prod.mk.inj e).2.symm

def start : missing C k := ⟨(0,T.high),(T.safe _).1⟩
def finish : missing C k := ⟨(0,T.low),(T.safe _).2⟩
def up (o : Pt) {R : ℝ} (hR : 0 < R) : Layer C k o R :=
  ⟨T.high,hR,fun x _ => (T.safe x).1⟩
def down (o : Pt) {R : ℝ} (hR : 0 < R) : Layer C k o R :=
  ⟨T.low,hR,fun x _ => (T.safe x).2⟩

variable {q : Pt}
def pass (e : Clear C.f q 0 1) : Path T.start T.finish :=
  let p := show (0:ℝ) < ‖q‖+1 by positivity
  walk (T.up 0 p) (T.down 0 p) q ⟨by simp,fun z _ => off e z⟩

theorem move {r : Pt} (e : Clear C.f q 0 1) (f : Clear C.f r 0 1) (g : Route C.f q r) :
    Path.Homotopic.Quotient.mk (T.pass e) = .mk (T.pass f) := by
  obtain ⟨w,cw,ew,fw,hw⟩ := g
  apply Path.Homotopic.Quotient.eq.mpr
  refine ⟨{
    toFun := fun z => T.pass (hw z.1 z.1.property) z.2
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · apply Continuous.subtype_mk
    change Continuous (fun z : I × I => (mix (across z.2) 0 (w z.1),
      (1-drop z.2)*T.high+drop z.2*T.low))
    unfold mix across drop; fun_prop
  · intro t; apply Subtype.ext; simp [pass,walk,route,ew,up,down]; rfl
  · intro t; apply Subtype.ext; simp [pass,walk,route,fw,up,down]; rfl
  · intro a r h
    apply Subtype.ext
    rcases h with h|h
    · subst r; simp
    · rw [mem_singleton_iff] at h; subst r; simp

variable {a b : ℝ}
structure Local (a b : ℝ) where
  S : Levels C k a b
  top : S.hi.z = T.high
  bot : S.lo.z = T.low

theorem local_exists (i : C.Site) : Nonempty (T.Local (over C k i) (under C k i)) := by
  obtain ⟨V⟩ := levels (placed C k i)
  exact ⟨⟨⟨V.radius,T.up _ V.hi.pos,V.mid,T.down _ V.hi.pos,
    (T.height _ (Ioo_subset_Icc_self (C.projection.ends _))).2,V.below,V.above,
    (T.height _ (Ioo_subset_Icc_self (C.projection.ends _))).1⟩,rfl,rfl⟩⟩

end Rails
end Knot.Sheets.Lanes
