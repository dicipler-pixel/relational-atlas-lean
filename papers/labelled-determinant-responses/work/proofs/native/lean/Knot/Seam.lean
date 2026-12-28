module

public import Knot.SeamShift
public import Knot.ContinuousContact

@[expose] public section


/-! Shared points of both matching side rays across the periodic seam. -/
noncomputable section
namespace Knot.Geometry
open Winding Set Filter Topology

variable {f D : ℝ → Pt}

theorem seam_witness (hf : Continuous f) (hD : Continuous D)
    (per : Function.Periodic f 1) (periodD : Function.Periodic D 1)
    (clean : ∀ t ∈ Ioo (0:ℝ) 1, f t ≠ f 0)
    (reg : D 0 ≠ 0) (sec : Secant f 0 (D 0)) (b : Bool) :
    ∃ z, (∀ᶠ t in 𝓝 (0:ℝ), z ∈ slice f D b t) ∧ (∀ᶠ u in 𝓝 (1:ℝ), z ∈ slice f D b u) := by
  have h : halfShift D (1/2) ≠ 0 := by simpa [halfShift] using reg
  obtain ⟨z,hz⟩ := contact (shift_continuous hf) (shift_continuous hD)
    (shift_solo per clean) h (shift_secant sec) b
  exact ⟨z,shift_shared per periodD hz⟩

theorem seam_contact (hf : Continuous f) (hD : Continuous D)
    (per : Function.Periodic f 1) (periodD : Function.Periodic D 1)
    (clean : ∀ t ∈ Ioo (0:ℝ) 1, f t ≠ f 0)
    (reg : D 0 ≠ 0) (sec : Secant f 0 (D 0)) (b : Bool) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[<] (1:ℝ),
      (slice f D b t ∩ slice f D b u).Nonempty := by
  obtain ⟨z,hz,hz'⟩ := seam_witness hf hD per periodD clean reg sec b
  filter_upwards [hz.filter_mono nhdsWithin_le_nhds] with t ht
  filter_upwards [hz'.filter_mono nhdsWithin_le_nhds] with u hu
  exact ⟨z,ht,hu⟩

end Knot.Geometry
