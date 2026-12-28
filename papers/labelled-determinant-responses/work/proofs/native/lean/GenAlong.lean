module
public import GenDetour
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section
open Set Topology FundamentalGroup unitInterval
namespace Knot.Sheets.Relay
variable {X : Type} [TopologicalSpace X] {b : X}
variable (P : ∀ x, Q b x) (G : X → Prop) (H : Subgroup (FundamentalGroup X b))

variable (dense : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ z ∈ U, G z)
variable [LocallyPathConnectedSpace X]
include dense in
theorem along {x y : X} (p : Path x y) (h : G x)
    (localTest : ∀ t, ∃ U : Set X, IsOpen U ∧ p t ∈ U ∧ Tested P G H U) : Cert P G H (.mk p) := by
  let A : Set I := {t | Cert P G H (.mk (p.subpath 0 t))}
  have seed : (0 : I) ∈ A := by
    obtain ⟨U,o,e,T⟩ := localTest 0
    change Cert P G H (.mk (p.subpath 0 0))
    rw [Path.subpath_self,Path.Homotopic.Quotient.mk_refl]
    refine ⟨U,o,e,?_⟩
    intro z gz q hq
    rw [Path.Homotopic.Quotient.refl_trans]
    exact T _ z (by rwa [p.source]) gz _ hq
  have fixed (s : I) : ∀ᶠ t in 𝓝 s, s ∈ A ↔ t ∈ A := by
    obtain ⟨U,o,e,T⟩ := localTest s
    filter_upwards [stay p s U o e] with t ht
    have k : Inside U (p.subpath s t) := ht
    have l : Inside U (p.subpath t s) := by
      rw [← Path.symm_subpath]
      exact fun j => ht (unitInterval.symm j)
    constructor
    · intro hs
      have b' := step P G H dense o T _ _ k hs
      rw [Path.Homotopic.mk_subpath_trans_mk_subpath] at b'
      exact b'
    · intro hs
      have b' := step P G H dense o T _ _ l hs
      rw [Path.Homotopic.mk_subpath_trans_mk_subpath] at b'
      exact b'
  have cl : IsClopen A := by
    refine ⟨isOpen_compl_iff.mp ?_,?_⟩
    · rw [isOpen_iff_mem_nhds]
      exact fun s hs => (fixed s).mono (fun _ ht e => hs (ht.mpr e))
    · rw [isOpen_iff_mem_nhds]
      exact fun s hs => (fixed s).mono (fun _ ht => ht.mp hs)
  have last : Cert P G H (.mk (p.subpath 0 1)) :=
    show (1 : I) ∈ A by rw [cl.eq_univ ⟨_,seed⟩]; exact mem_univ _
  rw [Path.subpath_zero_one] at last
  have drop {a d : X} (hx : a = x) (hy : d = y)
      (u : Cert P G H (.mk (p.cast hx hy))) : Cert P G H (.mk p) := by
    subst a; subst d; exact u
  exact drop _ _ last


include dense in
theorem good_along {x y : X} (p : Path x y) (hx : G x) (hy : G y)
    (localTest : ∀ t, ∃ U : Set X, IsOpen U ∧ p t ∈ U ∧ Tested P G H U) :
    closed P (.mk p) ∈ H := by
  obtain ⟨_,_,m,f⟩ := along P G H dense p hx localTest
  have k := f y hy (Path.refl y) (fun _ => m)
  rwa [Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.trans_refl] at k

end Knot.Sheets.Relay
