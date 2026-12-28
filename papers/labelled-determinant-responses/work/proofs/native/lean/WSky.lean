module
public import WWord
public import WDense
public import GenRoof

@[expose] public section
noncomputable section
namespace Knot.Wall
open Set Filter Topology unitInterval Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Relay

variable {X B G : Type} [TopologicalSpace X] [Group G]

theorem Atlas.silent (A : Atlas X B G) {x y : X} (p : Path x y)
    (h : ∀ t : I, ∃ i, p t ∈ A.patch i ∧ ∀ᶠ s in 𝓝 t, A.value i (p s) = A.value i (p t)) :
    A.word (.mk p) = 1 := by
  let Γ : C(I,Atlas.Total A) := ⟨fun t => ⟨p t,1⟩,by
    refine continuous_def.mpr fun S o => ?_
    change A.Spread S at o
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨i,m,e⟩ := h t
    have he := o ⟨p t,1⟩ ht i m
    filter_upwards [p.continuous.continuousAt (x:=t) |>.eventually he,e] with s hs es
    change (⟨p s,A.inc i (p t) (p s) * 1⟩ : Atlas.Total A) ∈ S at hs
    simp only [Atlas.inc,es,mul_inv_cancel,one_mul] at hs
    exact hs⟩
  have t := A.quotient.isCoveringMap.monodromy_eq_apply_one (γ:=p) (e:=A.fiber x 1)
    (Γ:=Γ) rfl (by change Atlas.Total.mk (p 0) 1 = (⟨x,1⟩ : Atlas.Total A); rw [p.source])
  exact congrArg Atlas.Total.label t

variable {C : ClassicalProjection} {k : C.KnotLift} {h : ℝ} (w : High C k h)

structure Sky (C : ClassicalProjection) (k : C.KnotLift) (B G : Type) [Group G]
    extends Sample (C.Complement k) B G where
  seen : ∀ x, OpenSky x → test x
  flat : ∀ x, OpenSky x → ∃ i, x ∈ patch i ∧
    ∀ᶠ y in 𝓝 x, OpenSky y → raw i y = raw i x

namespace Sky
variable (D : Sky C k B G)

theorem visible {x : C.Complement k} (hx : clear C k x) : D.test x :=
  D.seen x fun v hv e => (hx ⟨v,hv,e⟩).elim

theorem up {x : C.Complement k} (hx : clear C k x) :
    D.atlas.word (stems w x) = 1 := by
  rw [stems_eq w hx]
  apply D.atlas.silent
  intro t
  have s := sky_stem w hx
  obtain ⟨i,m,e⟩ := D.flat _ (s t)
  refine ⟨i,m,?_⟩
  filter_upwards [(stem w hx).continuous.continuousAt (x:=t) |>.eventually e] with a b
  change D.extend i _ = D.extend i _
  rw [D.on_test i (D.seen _ (s a)),D.on_test i (D.seen _ (s t))]
  exact b (s a)

theorem local_read {x y : C.Complement k} (hx : clear C k x) (hy : clear C k y)
    (i : B) (p : Path x y) (u : Inside (D.patch i) p) :
    D.atlas.read (roof w 0) (closed (stems w) (.mk p)) = D.raw i y * (D.raw i x)⁻¹ := by
  change D.atlas.word ((stems w x).trans ((Path.Homotopic.Quotient.mk p).trans (stems w y).symm)) = _
  rw [Atlas.word_trans,Atlas.word_trans,Atlas.word_symm,D.up w hx,D.up w hy,
    inv_one,one_mul,mul_one,D.atlas.word_local i p u]
  change D.extend i y * (D.extend i x)⁻¹ = _
  rw [D.on_test i (D.visible hy),D.on_test i (D.visible hx)]

end Sky
end Knot.Wall
