module

public import Knot.ContinuousContact

@[expose] public section


/-! Construct side corridors for regular arcs. Any two admissible rays on
one side have accessible endpoints. Slide down the rays and join them
at one common small positive scale, using compactness of the direction
interval. This allows arbitrarily oblique transverse rays. -/
noncomputable section
namespace Knot.Geometry
open Winding Set Filter Topology

variable {f D : ℝ → Pt} {t : ℝ} {v w u p q : Pt} {b : Bool} {I : Set ℝ}

theorem Ray.slide (h : Ray f p q) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    Route f q (p + r • (q - p)) := by
  let a (s : ℝ) := (1-s) + s * r
  have hc : Continuous a := (continuous_const.sub continuous_id).add
    (continuous_id.mul continuous_const)
  refine ⟨fun s => p + a s • (q-p),continuous_const.add (hc.smul continuous_const),
    by simp [a],by simp [a],?_⟩
  intro s hs
  apply h
  have e := mul_le_of_le_one_right hs.1 hr.2
  refine ⟨?_,by unfold a; linarith⟩
  rcases hs.2.eq_or_lt with e|e
  · simp [a,e,hr.1]
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr e) (mul_nonneg hs.1 hr.1.le)

def interp (u w : Pt) (s : ℝ) := (1-s) • u + s • w

theorem interp_continuous (u w : Pt) : Continuous (interp u w) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

theorem positive.interp (hu : positive b v u) (hw : positive b v w)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : positive b v (interp u w s) := by
  have h (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < (1-s)*x + s*y := by
    rcases hs.2.eq_or_lt with e|e
    · simpa [e] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr e) hx) (mul_nonneg hs.1 hy.le)
  cases b
  · change 0 < -cross v u at hu
    change 0 < -cross v w at hw
    change 0 < -cross _ _
    rw [Geometry.interp,cross_add,cross_smul,cross_smul]
    linarith [h _ _ hu hw]
  · change 0 < cross v u at hu
    change 0 < cross v w at hw
    change 0 < cross _ _
    rw [Geometry.interp,cross_add,cross_smul,cross_smul]
    exact h _ _ hu hw

theorem uniform_side (hf : Continuous f) (solo : Solo f t) (sec : Secant f t v)
    (hu : positive b v u) (hw : positive b v w) :
    ∃ δ > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ r ∈ Ioo 0 δ,
      Clear f (f t + r • interp u w s) 0 1 := by
  let P (S : Set ℝ) := ∃ δ > (0:ℝ), ∀ s ∈ S, ∀ r ∈ Ioo 0 δ,
    Clear f (f t + r • interp u w s) 0 1
  refine isCompact_Icc.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1,zero_lt_one,fun _ h => h.elim⟩
  · rintro S T st ⟨r,hr,h⟩
    exact ⟨r,hr,fun s hs => h s (st hs)⟩
  · rintro S T ⟨r,hr,h⟩ ⟨a,ha,k⟩
    refine ⟨min r a,lt_min hr ha,?_⟩
    rintro s (hs|hs) x hx
    · exact h s hs x ⟨hx.1,(lt_min_iff.mp hx.2).1⟩
    · exact k s hs x ⟨hx.1,(lt_min_iff.mp hx.2).2⟩
  · intro s hs
    obtain ⟨U,hU,V,hV,δ,hδ,h⟩ := wedge hf solo sec (hu.interp hw hs)
    exact ⟨(interp u w) ⁻¹' V, (interp_continuous u w).continuousAt.continuousWithinAt hV,
      δ,hδ,fun x hx => h _ (mem_of_mem_nhds hU) _ hx⟩

theorem internal_side (hf : Continuous f) (solo : Solo f t) (sec : Secant f t (D t))
    (hp : p ∈ slice f D b t) (hq : q ∈ slice f D b t) : Route f p q := by
  obtain ⟨δ,hδ,h⟩ := uniform_side hf solo sec hp.1 hq.1
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min zero_lt_one hδ)
  have e : r ∈ Ioc (0:ℝ) 1 := ⟨hr,(lt_min_iff.mp hr').1.le⟩
  refine (hp.2.slide e).trans (Route.trans ?_ (hq.2.slide e).symm)
  let z := interp (p-f t) (q-f t)
  refine ⟨fun x => f t + r • z x,
    continuous_const.add ((continuous_const (y := r)).smul (interp_continuous _ _)),
    by simp [z,interp],by simp [z,interp],fun x hx => h x hx _ ⟨hr,(lt_min_iff.mp hr').2⟩⟩

/-- Regularity and a continuous two-point slope at each point are enough.
No side paths or open covers supplied. -/
def Corridor.regular (hf : Continuous f) (hD : Continuous D) (solo : ∀ t ∈ I, Solo f t)
    (reg : ∀ t ∈ I, D t ≠ 0) (sec : ∀ t ∈ I, Secant f t (D t)) (b : Bool) :
    Corridor f I where
  slice := Geometry.slice f D b
  nonempty t ht := by
    obtain ⟨z,hz⟩ := Geometry.contact hf hD (solo _ ht) (reg _ ht) (sec _ ht) b
    exact ⟨z,hz.self_of_nhds⟩
  internal t ht _ hp _ hq := internal_side hf (solo _ ht) (sec _ ht) hp hq
  contact t ht := by
    obtain ⟨z,hz⟩ := Geometry.contact hf hD (solo _ ht) (reg _ ht) (sec _ ht) b
    filter_upwards [hz.filter_mono nhdsWithin_le_nhds] with u hu
    exact ⟨z,hz.self_of_nhds,hu⟩

end Knot.Geometry
