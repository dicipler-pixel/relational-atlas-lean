module
public import CrossLanes

@[expose] public section
noncomputable section
open Set Metric Topology Filter unitInterval
namespace Knot.Sheets.Lanes
open Knot.Geometry Knot.Winding Knot.Geometry.Crossing
variable (C : ClassicalProjection) (k : C.KnotLift)
variable (i : C.Site)

def over : ℝ := C.projection.atTime (i,!(C.projection.above k i))
def under : ℝ := C.projection.atTime (i,C.projection.above k i)

def orient (a b : ℝ) : Bool := turn (deriv C.f a) (deriv C.f b)
def orderBit : Bool := C.drawing.turn i ^^ C.projection.above k i

structure Placed (a b : ℝ) : Prop where
  equal : C.f a = C.f b
  only : ∀ u ∈ Icc (0:ℝ) 1, C.f u = C.f a → u = a ∨ u = b
  transv : cross (deriv C.f a) (deriv C.f b) ≠ 0
  high : k.height b < k.height a
  geometry : orderBit C k i = !(orient C a b)

theorem placed : Placed C k i (over C k i) (under C k i) := by
  have e : C.f i.val.1 = C.f i.val.2 := i.property.2.2.2
  have n := C.transverse _ i.property
  have ex (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (q : C.f u = C.f i.val.1) :
      u = i.val.1 ∨ u = i.val.2 :=
    C.projection.double_only 0 i u hu (congrArg (Projection.shear 0) q)
  have h := C.projection.separates k i
  have w : C.drawing.turn i = turn (deriv C.f i.val.1) (deriv C.f i.val.2) := rfl
  unfold over under
  by_cases l : k.height i.val.2 < k.height i.val.1
  · have z : C.projection.above k i = true := decide_eq_true l
    rw [z]
    exact ⟨e,ex,n,l,by simp [orderBit,w,z,orient,Projection.atTime]⟩
  · have z : C.projection.above k i = false := decide_eq_false l
    rw [z]
    refine ⟨e.symm,fun u hu q => (ex u hu (q.trans e.symm)).symm,?_,lt_of_le_of_ne
      (le_of_not_gt l) h,?_⟩
    · change cross (deriv C.f i.val.2) (deriv C.f i.val.1) ≠ 0
      rw [anti]
      exact neg_ne_zero.mpr n
    unfold orderBit
    rw [w,z]
    change _ = !turn (deriv C.f i.val.2) (deriv C.f i.val.1)
    unfold turn
    rw [anti (deriv C.f i.val.2) (deriv C.f i.val.1)]
    rcases lt_or_gt_of_ne n with hn|hn
    · simp [hn,not_lt.mpr hn.le]
    · simp [hn,not_lt.mpr hn.le]

def dir (u : Bool) : ℝ := if u then 1 else -1

theorem solo_shift (r : Bool) (u : Bool) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Solo C.f (C.projection.atTime (i,r) + dir u * h) := by
  let j := C.projection.pos (i,r)
  have lim : j.val < Fintype.card C.projection.Site * 2 := j.isLt
  rw [← C.projection.lookup (i,r)]
  cases u
  · exact (C.projection.approach_left lim).mono fun _ z => C.projection.slot_solo _ lim.le z
  · exact (C.projection.approach_right lim).mono fun _ z => C.projection.slot_solo _ lim z

variable {C k i} {a b : ℝ}
theorem level_open (p : Placed C k i a b) (z : ℝ)
    (hz : z ≠ k.height a) (ht : z ≠ k.height b) :
    ∃ R > 0, ∀ x ∈ ball (C.f a) R, (x,z) ∈ missing C k := by
  have clear : (C.f a,z) ∈ missing C k := by
    rintro ⟨t,e⟩
    obtain ⟨u,hu,rfl⟩ := AddCircle.eq_coe_Ico t
    rw [C.projection.spaceCurve_apply k (Ico_subset_Icc_self hu)] at e
    obtain ⟨x,y⟩ := Prod.mk.inj e
    rcases p.only u (Ico_subset_Icc_self hu) x with rfl|rfl
    · exact hz y.symm
    · exact ht y.symm
  have oo : IsOpen {x | (x,z) ∈ missing C k} :=
    (open_missing C k).preimage (show Continuous (fun x : Pt => (x,z)) from
      continuous_id.prodMk continuous_const)
  exact Metric.isOpen_iff.mp oo _ clear

structure Levels (C : ClassicalProjection) (k : C.KnotLift) (a b : ℝ) where
  radius : ℝ
  hi : Layer C k (C.f a) radius
  mid : Layer C k (C.f a) radius
  lo : Layer C k (C.f a) radius
  high : k.height a < hi.z
  below : mid.z < k.height a
  above : k.height b < mid.z
  low : lo.z < k.height b

theorem levels (p : Placed C k i a b) : Nonempty (Levels C k a b) := by
  have e := p.high
  obtain ⟨x,hx,u⟩ := level_open p (k.height a+1) (by linarith) (by linarith)
  obtain ⟨y,hy,v⟩ := level_open p ((k.height a+k.height b)/2) (by linarith) (by linarith)
  obtain ⟨z,hz,w⟩ := level_open p (k.height b-1) (by linarith) (by linarith)
  let R := min x (min y z)
  have pos : 0 < R := lt_min hx (lt_min hy hz)
  refine ⟨⟨R,⟨_,pos,fun q h => u q (ball_subset_ball (min_le_left _ _) h)⟩,
    ⟨_,pos,fun q h => v q (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) h)⟩,
    ⟨_,pos,fun q h => w q (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) h)⟩,
    ?_,?_,?_,?_⟩⟩ <;> dsimp <;> linarith

end Knot.Sheets.Lanes
