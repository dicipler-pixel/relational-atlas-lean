module
public import Drift
public import Octahedron

@[expose] public section
noncomputable section
namespace Octahedron
open Knot Knot.Count Knot.Response

/-- Two genuine edges outside the root can fail even though two bits suffice.
The starts differ by switching the last part. Their baseline magnitudes differ. -/
theorem bad_two :
    mat 1 2 = 1 ∧ mat 1 3 = 1 ∧
    ∃ t u : Finset (Fin 6) → ℕ,
      t ∈ Protocol.fits 0 (low mag 0) ∧ u ∈ Protocol.fits 0 (low mag 0) ∧
      t ∅ = 11 ∧ u ∅ = 5 ∧
      OffRoot.extra t 1 2 = OffRoot.extra u 1 2 ∧
      OffRoot.extra t 1 3 = OffRoot.extra u 1 3 := by
  let y : Fin 6 → F := vec 0 0 0 0 1 1
  have eq : low mag y = low mag 0 := by
    rw [Drift.low_iff presented, sub_zero]
    unfold Cut.Kernel y
    decide +kernel
  rw [Protocol.fits_eq presented, Universal.compatible_eq presented]
  refine ⟨by decide, by decide, full mag 0, full mag y, ⟨0,rfl,rfl⟩, ⟨y,eq,rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · unfold y
    decide +kernel
  all_goals rw [OffRoot.extra_eq presented, OffRoot.extra_eq presented]
  all_goals unfold y; decide +kernel

set_option maxHeartbeats 4000000 in
/-- Replacing edge (1,3) by (1,4) separates all compatible tables at every start. -/
theorem good_two :
    mat 1 2 = 1 ∧ mat 1 4 = 1 ∧
    ∀ x, Set.InjOn (fun t => (OffRoot.extra t 1 2, OffRoot.extra t 1 4))
      (Protocol.fits 0 (low mag x)) := by
  refine ⟨by decide, by decide, fun x => ?_⟩
  rw [Protocol.fits_eq presented, Universal.compatible_eq presented]
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ h
  have hc := (Drift.low_iff presented u v).mp (hu.trans hv.symm)
  simp only [OffRoot.extra_eq presented, Prod.mk.injEq] at h
  have a : edges mat (u-v) 1 2 = 0 := by
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, h.1, sub_self]
  have b : edges mat (u-v) 1 4 = 0 := by
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, h.2, sub_self]
  have sep : ∀ i j k l m n : F, let z := vec i j k l m n
      Cut.Kernel mat z ∧ Cut.cut mat z = 0 →
      edges mat z 1 2 = 0 → edges mat z 1 4 = 0 → ∀ p q, edges mat z p q = 0 := by
    unfold Cut.Kernel
    decide +kernel
  apply (identified_of_presented presented u v).mpr
  apply sub_eq_zero.mp
  rw [← map_sub]
  generalize u - v = z at *
  rw [← vec_self z] at hc a b ⊢
  exact funext fun p => funext fun q => sep _ _ _ _ _ _ hc a b p q

end Octahedron
