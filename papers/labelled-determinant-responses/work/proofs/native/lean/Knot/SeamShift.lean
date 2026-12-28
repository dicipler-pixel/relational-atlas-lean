module

public import Knot.ContinuousRay
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section


/-! A translated parameter runs through the seam in the interior.
Periodicity identifies both copies of each point and preserves clearance. -/
noncomputable section
namespace Knot.Geometry
open Winding Set Filter Topology
variable {f D : ℝ → Pt}

def halfShift (f : ℝ → Pt) (x : ℝ) := f (x-1/2)

theorem shift_continuous (hf : Continuous f) : Continuous (halfShift f) :=
  hf.comp (continuous_id.sub continuous_const)

theorem shift_secant (sec : Secant f 0 (D 0)) :
    Secant (halfShift f) (1/2) (halfShift D (1/2)) := by
  obtain ⟨S,hS,e,g⟩ := sec
  let u : ℝ × ℝ → ℝ × ℝ := fun a => (a.1-1/2,a.2-1/2)
  have hc : Continuous u := (continuous_fst.sub continuous_const).prodMk
    (continuous_snd.sub continuous_const)
  refine ⟨S ∘ u,?_,?_,?_⟩
  · exact ContinuousAt.comp (f:=u) (by simp [u,hS]) hc.continuousAt
  · simp [u,halfShift,e]
  · intro x y
    simp only [Function.comp_apply,u,halfShift,g,sub_sub_sub_cancel_right]

theorem shift_solo (per : Function.Periodic f 1)
    (clean : ∀ t ∈ Ioo (0:ℝ) 1, f t ≠ f 0) : Solo (halfShift f) (1/2) := by
  rintro x ⟨a,b⟩ e
  simp only [halfShift,sub_self] at e
  rcases lt_trichotomy x (1/2) with lt|eq|gt
  · exact (clean (x-1/2+1) ⟨by linarith,by linarith⟩ ((per _).trans e)).elim
  · exact eq
  · exact (clean (x-1/2) ⟨by linarith,by linarith⟩ e).elim

theorem shift_ray {p z : Pt} (per : Function.Periodic f 1)
    (h : Ray (halfShift f) p z) : Ray f p z := by
  rintro a ha x ⟨hx,hy⟩ ex
  rcases le_total x (1/2) with lo|hi
  · apply h a ha (x+1/2) ⟨by linarith,by linarith⟩
    simpa only [halfShift,add_sub_cancel_right] using ex
  · apply h a ha (x-1/2) ⟨by linarith,by linarith⟩
    rw [halfShift,← per (x-1/2-1/2),show x-1/2-1/2+1=x by ring,ex]

theorem shift_shared {b : Bool} {z : Pt} (per : Function.Periodic f 1)
    (periodD : Function.Periodic D 1)
    (hz : ∀ᶠ x in 𝓝 (1/2:ℝ), z ∈ slice (halfShift f) (halfShift D) b x) :
    (∀ᶠ t in 𝓝 (0:ℝ), z ∈ slice f D b t) ∧ (∀ᶠ u in 𝓝 (1:ℝ), z ∈ slice f D b u) := by
  have a : Tendsto (fun t : ℝ => t+1/2) (𝓝 0) (𝓝 (1/2:ℝ)) := by
    simpa using (show Continuous (fun t : ℝ => t+1/2) from
      continuous_id.add continuous_const).tendsto 0
  have c : Tendsto (fun t : ℝ => t-1/2) (𝓝 1) (𝓝 (1/2:ℝ)) := by
    have e : (1:ℝ)-1/2=1/2 := by ring
    simpa only [e] using (show Continuous (fun t : ℝ => t-1/2) from
      continuous_id.sub continuous_const).tendsto 1
  constructor
  · filter_upwards [a.eventually hz] with t ht
    obtain ⟨hp,hr⟩ := ht
    rw [halfShift,halfShift,add_sub_cancel_right] at hp
    rw [halfShift,add_sub_cancel_right] at hr
    exact ⟨hp,shift_ray per hr⟩
  · filter_upwards [c.eventually hz] with u hu
    obtain ⟨hp,hr⟩ := hu
    have e : u-1/2-1/2+1=u := by ring
    rw [halfShift,halfShift,← periodD (u-1/2-1/2),← per (u-1/2-1/2),e] at hp
    rw [halfShift,← per (u-1/2-1/2),e] at hr
    exact ⟨hp,shift_ray per hr⟩

end Knot.Geometry
