module

public import Knot.NearCross
public import Knot.ContinuousContact

@[expose] public section


/-! The two corner sides follow from the sign of the ordered tangents. -/
noncomputable section
namespace Knot.Geometry.Crossing
open Winding Filter Set Topology
variable {f D : ℝ → Pt} {a b : ℝ}

theorem side_limit (hD : Continuous D) (sb : Secant f b (D b))
    (u v : ℝ) (side : Bool) (hs : positive side (D a) (v • D b)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), positive side (D (a + u*h)) (f (b + v*h) - f b) := by
  obtain ⟨M,hM,eM,sM⟩ := sb
  have l (x w : ℝ) : Tendsto (fun h => x + w*h) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have e : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x:=x)).add ((tendsto_const_nhds (x:=w)).mul e)
  have m : Tendsto M (𝓝 (b,b)) (𝓝 (D b)) := eM ▸ hM.tendsto
  have q := ((hD.tendsto _).comp (l a u)).prodMk_nhds ((tendsto_const_nhds (x:=v)).smul
    (m.comp (tendsto_const_nhds.prodMk_nhds (l b v))))
  filter_upwards [q.eventually hs.eventually,self_mem_nhdsWithin] with h hh hp
  rw [sM,add_sub_cancel_left,mul_smul,smul_comm v h]
  exact hh.scale hp

theorem shared (hf : Continuous f) (hD : Continuous D) (he : f a = f b)
    (only : ∀ t ∈ Icc (0:ℝ) 1, f t = f a → t = a ∨ t = b)
    (sa : Secant f a (D a)) (sb : Secant f b (D b))
    (hne : cross (D a) (D b) ≠ 0) {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    {i j : Bool} (hi : positive i (D a) (v • D b)) (hj : positive j (D b) (u • D a)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      (slice f D i (a + u*h) ∩ slice f D j (b + v*h)).Nonempty := by
  have hn : cross (D b) (D a) ≠ 0 := by rw [anti]; exact neg_ne_zero.mpr hne
  filter_upwards [rays hf he only sa sb hne hu hv,
    rays hf he.symm (fun t ht e => (only t ht (e.trans he.symm)).symm) sb sa hn hv hu,
    side_limit hD sb u v i hi,side_limit hD sa v u j hj] with h e w left right
  refine ⟨f (a + u*h) + (f (b+v*h) - f b),⟨?_,e⟩,?_⟩
  · rw [add_sub_cancel_left]; exact left
  · rw [show f (a + u*h) + (f (b+v*h) - f b) = f (b+v*h) + (f (a+u*h) - f a) by
      rw [he]; abel]
    exact ⟨by rw [add_sub_cancel_left]; exact right,w⟩

def turn (A B : Pt) := decide (0 < cross A B)

theorem signs {A B : Pt} (hne : cross A B ≠ 0) :
    positive (turn A B) A ((1:ℝ) • B) ∧
    positive (!(turn A B)) A ((-1:ℝ) • B) ∧
    positive (turn A B) B ((-1:ℝ) • A) ∧
    positive (!(turn A B)) B ((1:ℝ) • A) := by
  unfold positive turn
  simp only [cross_smul,anti B A]
  rcases lt_or_gt_of_ne hne with h|h
  · simp [not_lt.mpr h.le,h]
  · simp [h]

end Knot.Geometry.Crossing
