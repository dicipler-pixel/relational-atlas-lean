module

public import Knot.GapPaths
public import Knot.AxisMarker
public import Knot.ContinuousDrawing

@[expose] public section


/-! Recover the actual rotation from the ordered tangent determinant.
All four corner routes, seam routes, markers, and the spherical face
count are consequences of the regular projection conditions. -/
noncomputable section
namespace Knot.Geometry.Projection
open Winding Set Filter Topology Crossing

variable {p : Projection} {w : ℝ} {D : ℝ → Pt}

def orderAt (p : Projection) (D : ℝ → Pt) (i : p.Site) :=
  turn (D i.val.1) (D i.val.2)

theorem double_only (p : Projection) (w : ℝ) (i : p.Site) :
    ∀ t ∈ Icc (0:ℝ) 1, (p.sheared w).f t = (p.sheared w).f i.val.1 →
      t = i.val.1 ∨ t = i.val.2 := by
  intro t ht he
  have e := shear_injective w he
  obtain ⟨h,a,b,c⟩ := i.property
  have left : i.val.1 ∈ Ioo (0:ℝ) 1 := ⟨h,a.trans b⟩
  rcases ht.1.eq_or_lt with e₁|e₁
  · subst t; exact (p.seam _ left e.symm).elim
  rcases ht.2.eq_or_lt with e₂|e₂
  · subst t; exact (p.seam _ left (e.symm.trans p.closed.symm)).elim
  exact or_iff_not_imp_left.mpr fun ne =>
    p.mate _ left _ ⟨e₁,e₂⟩ _ ⟨h.trans a,b⟩ (Ne.symm ne) a.ne e.symm c

theorem corners (H : Frame p w D) (i : p.Site) :
    let l := p.visits.left i
    let r := p.visits.right i
    let o := p.orderAt D i
    Touch p w D l o (r+1) o ∧ Touch p w D l (!o) r o ∧
      Touch p w D (l+1) o (r+1) (!o) ∧ Touch p w D (l+1) (!o) r (!o) := by
  let l := p.visits.left i
  let r := p.visits.right i
  have hr : r < Fintype.card p.Site * 2 := p.trace.bounded i
  have hl : l < Fintype.card p.Site * 2 := lt_trans (p.visits.ordered i) hr
  have a := p.approach_left hl
  have b := p.approach_right hl
  have c := p.approach_left hr
  have d := p.approach_right hr
  have le : p.time l = i.val.1 := p.left_time i
  have re : p.time r = i.val.2 := p.right_time i
  rw [le] at a b
  rw [re] at c d
  have eq : (p.sheared w).f i.val.1 = (p.sheared w).f i.val.2 :=
    congrArg (shear w) i.property.2.2.2
  obtain ⟨a₁,a₂,b₁,b₂⟩ := signs (H.trans i)
  have step {u v : ℝ} {k m : ℕ} {x y : Bool}
      (hu : u ≠ 0) (hv : v ≠ 0)
      (e : ∀ᶠ h in 𝓝[>] (0:ℝ), i.val.1 + u*h ∈ p.slot k)
      (f : ∀ᶠ h in 𝓝[>] (0:ℝ), i.val.2 + v*h ∈ p.slot m)
      (s : positive x (D i.val.1) (v • D i.val.2))
      (t : positive y (D i.val.2) (u • D i.val.1)) : Touch p w D k x m y := by
    have j := shared (p.sheared w).continuous H.cont eq (p.double_only w i)
      (H.sec _) (H.sec _) (H.trans i) hu hv s t
    obtain ⟨_,⟨h₁,h₂⟩,h₃⟩ := ((e.and f).and j).exists
    exact ⟨_,h₁,_,h₂,h₃⟩
  have minus : (-1:ℝ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  exact ⟨step minus one_ne_zero a d a₁ b₁,step minus minus a c a₂ b₁,
    step one_ne_zero one_ne_zero b d a₁ b₂,step one_ne_zero minus b c a₂ b₂⟩

theorem face_count (H : Frame p w D) (s : Samples (p.sheared w))
    (good : ∀ k, k ≤ Fintype.card p.Site * 2 → (D (s.time k)).2 ≠ 0 ∧
      (s.flip k = true ↔ (D (s.time k)).2 < 0)) :
    Regions.faces p.visits (p.orderAt D) = Fintype.card p.Site + 2 := by
  have e : ∀ᶠ ε in 𝓝[>] (0:ℝ), s.Around (p.orderAt D) ε := by
    filter_upwards [s.membership D good] with ε h
    have l (i : p.Site) : p.visits.left i < Fintype.card p.Site * 2 :=
      (p.visits.ordered i).trans (p.trace.bounded i)
    have r (i : p.Site) : p.visits.right i < Fintype.card p.Site * 2 := p.trace.bounded i
    exact ⟨fun b => connect H h le_rfl (Nat.zero_le _) (seam_touch H b),
      fun i => connect H h (l i).le (r i) (corners H i).1,
      fun i => connect H h (l i).le (r i).le (corners H i).2.1,
      fun i => connect H h (l i) (r i) (corners H i).2.2.1,
      fun i => connect H h (l i) (r i).le (corners H i).2.2.2⟩
  obtain ⟨d,eq⟩ := s.atlas _ e
  rw [← eq]
  exact d.sphere

structure RegularData (p : Projection) (D : ℝ → Pt) : Prop where
  cont : Continuous D
  reg : ∀ t, D t ≠ 0
  deriv : ∀ t, HasStrictDerivAt p.f (D t) t
  per : Function.Periodic p.f 1
  dper : Function.Periodic D 1
  trans : ∀ i : p.Site, cross (D i.val.1) (D i.val.2) ≠ 0

theorem regular_sphere (H : RegularData p D) :
    Regions.faces p.visits (p.orderAt D) = Fintype.card p.Site + 2 := by
  obtain ⟨m,s,h⟩ := p.samples_strict D (fun t _ => H.reg t) (fun t _ => H.deriv t)
  let E := shear m ∘ D
  have e (i : p.Site) : cross (E i.val.1) (E i.val.2) =
      cross (D i.val.1) (D i.val.2) := shear_det _ _ _
  have g : Frame p m E :=
    ⟨(shear_continuous m).comp H.cont,fun t => shear_ne_zero m (H.reg t),
      fun t => secant_of_strict (shear_strict m (H.deriv t)),
      fun t => congrArg (shear m) (H.per t),fun t => congrArg (shear m) (H.dper t),
      fun i => by rw [e]; exact H.trans i⟩
  have k : p.orderAt E = p.orderAt D := by
    funext i
    simp only [orderAt,turn,e i]
  rw [← k]
  exact face_count g s h

def toDrawing (H : RegularData p D) : Drawing p.Site :=
  ⟨p.visits,p.orderAt D,regular_sphere H⟩

end Knot.Geometry.Projection
