module
public import GenChart
public import WSpec

@[expose] public section
noncomputable section
namespace Knot.Wall.Germ
open Knot.Geometry Knot.Winding Knot.Stem.Trace Knot.Sheets.Relay Set Filter Topology

variable (C : ClassicalProjection) (k : C.KnotLift)

def vel : Clock → Pt := C.derivative_periodic.lift
def nrm (a : Clock) : Pt := (-(vel C a).2,(vel C a).1)

theorem vel_coe (a : ℝ) : vel C (a : Clock) = deriv C.f a := rfl
theorem nrm_coe (a : ℝ) : nrm C (a : Clock) = normal C a := rfl
theorem foot_coe (a : ℝ) : foot C k (a : Clock) = C.f a :=
  congrArg Prod.fst (pt C k a)
theorem vel_cont : Continuous (vel C) := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨u,_,rfl⟩ := AddCircle.eq_coe_Ico a
  have op : IsOpenMap (fun x : ℝ => (x : Clock)) := QuotientAddGroup.isOpenMap_coe
  intro U hU
  have g : deriv C.f ⁻¹' U ∈ 𝓝 u :=
    (C.smooth.continuous_deriv le_rfl).continuousAt.preimage_mem_nhds hU
  change vel C ⁻¹' U ∈ 𝓝 (u : Clock)
  apply mem_of_superset (op.image_mem_nhds g)
  rintro _ ⟨r,hr,rfl⟩
  exact hr
theorem nrm_cont : Continuous (nrm C) := (vel_cont C).snd.neg.prodMk (vel_cont C).fst

theorem pos (a : Clock) : 0 < cross (vel C a) (nrm C a) := by
  obtain ⟨u,_,rfl⟩ := AddCircle.eq_coe_Ico a
  exact oriented C u

def offset (v : Pt) (a : Clock) (r : ℝ) : Pt := foot C k a + r • v

theorem offset_open (a : Clock) (v : Pt) (h : 0 < cross (vel C a) v) (r : ℝ)
    (S : Set Clock) (hs : S ∈ 𝓝 a) (R : Set ℝ) (hr : R ∈ 𝓝 r) :
    ∀ᶠ y in 𝓝 (offset C k v a r), ∃ b ∈ S, ∃ s ∈ R, offset C k v b s = y := by
  obtain ⟨t,_,rfl⟩ := AddCircle.eq_coe_Ico a
  let U : Pt →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let V : Pt →L[ℝ] Pt := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v
  let j := fun p : Pt => C.f p.1 + p.2 • v
  have hf := (C.smooth.hasStrictDerivAt (x:=U (t,r)) one_ne_zero).hasStrictFDerivAt
  have df := (hf.comp (t,r) U.hasStrictFDerivAt).add V.hasStrictFDerivAt
  have ij : map j (𝓝 (t,r)) = 𝓝 (j (t,r)) := by
    apply df.map_nhds_eq_of_surj
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨u,d,e⟩ := vectors _ _ h y
    exact ⟨(u,d),e⟩
  unfold offset
  rw [foot_coe,show C.f t + r • v = j (t,r) from rfl,← ij,Filter.eventually_map]
  have g : Continuous (fun p : Pt => (p.1 : Clock)) :=
    (AddCircle.continuous_mk' _).comp continuous_fst
  filter_upwards [g.continuousAt.preimage_mem_nhds hs,
    continuous_snd.continuousAt.preimage_mem_nhds hr] with p l u
  exact ⟨_,l,_,u,by rw [foot_coe]⟩

theorem covers (a : Clock) (v : Pt) (h : 0 < cross (vel C a) v)
    (S : Set Clock) (hs : S ∈ 𝓝 a) :
    ∀ᶠ y in 𝓝 (foot C k a), ∃ b ∈ S, ∃ r, offset C k v b r = y := by
  simpa [offset] using offset_open C k a v h 0 S hs Set.univ univ_mem

end Knot.Wall.Germ
