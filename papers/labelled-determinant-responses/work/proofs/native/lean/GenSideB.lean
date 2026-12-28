module
public import GenSideA

@[expose] public section
noncomputable section
namespace Knot.Wall.Germ
open Knot.Geometry Knot.Winding Knot.Stem.Trace Knot.Sheets.Relay Set Filter Topology

variable (C : ClassicalProjection) (k : C.KnotLift)

theorem same_sign (a b v w s : Pt) (d e f : ℝ)
    (i : 0 < cross s v) (j : 0 < cross s w) (q : b - a = f • s)
    (r : a + d • v = b + e • w) : (0 < d ↔ 0 < e) := by
  have k' : d * cross s v = e * cross s w := by
    have g := congrArg (cross s) (show b - a = d • v - e • w by
      rw [sub_eq_sub_iff_add_eq_add]; rw [← r,add_comm])
    rw [q,cross_smul,show cross s s = 0 by unfold cross; ring,mul_zero,
      show cross s (d • v - e • w) = cross s (d • v) - cross s (e • w) by
        simp [cross]; ring,cross_smul,cross_smul] at g
    exact sub_eq_zero.mp g.symm
  rw [← mul_pos_iff_of_pos_right i,k',mul_pos_iff_of_pos_right j]

def Compare (u : Set Clock) (v w : Pt) : Prop :=
  ∀ a ∈ u, ∀ b ∈ u, ∀ d e, offset C k v a d = offset C k w b e → (0 < d ↔ 0 < e)

/-- Local consistency for the fixed normal and any neighboring positive direction. -/
theorem compare (a : Clock) (v : Pt) (p : 0 < cross (vel C a) v) :
    ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 v, ∀ w ∈ V, Compare C k U (nrm C a) w := by
  obtain ⟨t,_,rfl⟩ := AddCircle.eq_coe_Ico a
  obtain ⟨S,hs,e,g⟩ := Projection.secant_of_strict
    (C.smooth.hasStrictDerivAt (x:=t) one_ne_zero)
  have l : ∀ᶠ q : Pt × Pt in 𝓝 (vel C (t : Clock),v),
      0 < cross q.1 q.2 ∧ 0 < cross q.1 (nrm C (t : Clock)) := by
    have c : Continuous (fun q : Pt × Pt => cross q.1 (nrm C (t : Clock))) :=
      cross_cont.comp (continuous_fst.prodMk continuous_const)
    exact (continuousAt_const.eventually_lt cross_cont.continuousAt p).and
      (continuousAt_const.eventually_lt c.continuousAt (pos C _))
  obtain ⟨A,ha,B,hb,r⟩ := mem_nhds_prod_iff.mp l
  have w : A ∈ 𝓝 (S (t,t)) := by rw [e]; exact ha
  obtain ⟨X,hx,Y,hy,d⟩ := mem_nhds_prod_iff.mp (hs.preimage_mem_nhds w)
  let q := fun x : ℝ => (x : Clock)
  have op : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  refine ⟨_,op.image_mem_nhds (inter_mem hx hy),_,hb,?_⟩
  rintro y yb _ ⟨t₁,ht₁,rfl⟩ _ ⟨t₂,ht₂,rfl⟩ u z eq
  have a' := r (show (S (t₁,t₂),y) ∈ A ×ˢ B from
    ⟨d (show (t₁,t₂) ∈ X ×ˢ Y from ⟨ht₁.1,ht₂.2⟩),yb⟩)
  apply same_sign _ _ _ _ _ _ _ (t₂-t₁) a'.2 a'.1 _ eq
  unfold q
  rw [foot_coe,foot_coe]
  exact g t₁ t₂

theorem zone_exists (a : Clock) :
    ∃ U ∈ 𝓝 a, Compare C k U (nrm C a) (nrm C a) := by
  obtain ⟨u,hu,_,hn,f⟩ := compare C k a _ (pos C a)
  exact ⟨_,hu,f _ (mem_of_mem_nhds hn)⟩

def zone (a : Clock) := (zone_exists C k a).choose
theorem zone_nh (a : Clock) : zone C k a ∈ 𝓝 a := (zone_exists C k a).choose_spec.1

open Classical in
def side (a : Clock) (y : Pt) : Bool :=
  decide (∃ b ∈ zone C k a, ∃ r > 0, offset C k (nrm C a) b r = y)

theorem read (a b : Clock) (h : b ∈ zone C k a) (r : ℝ) :
    side C k a (offset C k (nrm C a) b r) = decide (0 < r) := by
  unfold side
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨s,hs,d,hd,e⟩
    exact ((zone_exists C k a).choose_spec.2 s hs b h d r e).mp hd
  exact fun hr => ⟨b,h,r,hr,rfl⟩

end Knot.Wall.Germ
