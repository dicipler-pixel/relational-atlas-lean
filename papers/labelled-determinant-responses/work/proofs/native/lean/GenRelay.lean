module
public import Travel
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section
open Set Topology FundamentalGroup unitInterval
namespace Knot.Sheets.Relay
variable {X : Type} [TopologicalSpace X] {b : X}
variable (P : ∀ x, Q b x) (G : X → Prop) (H : Subgroup (FundamentalGroup X b))

def Inside {x y : X} (U : Set X) (p : Path x y) := ∀ t, p t ∈ U

theorem Inside.trans {U : Set X} {x y z : X} {p : Path x y} {q : Path y z}
    (hp : Inside U p) (hq : Inside U q) : Inside U (p.trans q) := by
  intro t
  have l : p.trans q t ∈ Set.range (p.trans q) := ⟨t,rfl⟩
  rw [Path.trans_range] at l
  exact (union_subset (range_subset_iff.mpr hp) (range_subset_iff.mpr hq)) l

def Tested (U : Set X) : Prop :=
  ∀ x y, G x → G y → ∀ p : Path x y, Inside U p → closed P (.mk p) ∈ H

/-- A controlled tail. Only relays with endpoints satisfying G are observed. -/
def Cert {x y : X} (c : Q x y) : Prop :=
  ∃ V : Set X, IsOpen V ∧ y ∈ V ∧ ∀ z, G z → ∀ q : Path y z, Inside V q →
    closed P (c.trans (.mk q)) ∈ H

variable (dense : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ z ∈ U, G z)
variable (localTest : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Tested P G H U)

section
variable [LocallyPathConnectedSpace X]
include dense in
theorem step {U : Set X} (o : IsOpen U) (test : Tested P G H U)
    {x y w : X} (c : Q x y) (p : Path y w) (hp : Inside U p)
    (h : Cert P G H c) : Cert P G H (c.trans (.mk p)) := by
  obtain ⟨V,v,yv,a⟩ := h
  have u : JoinedIn U y w := ⟨p,hp⟩
  obtain ⟨z,⟨r,hr⟩,gz⟩ := dense y _ (pathComponentIn_mem_nhds
    ((o.inter v).mem_nhds ⟨u.source_mem,yv⟩))
  have e := a z gz r (fun t => (hr t).2)
  refine ⟨U,o,u.target_mem,?_⟩
  intro t gt q hq
  have er : Inside U r.symm := fun j => (hr (unitInterval.symm j)).1
  have b' := test z t gz gt _ (er.trans (hp.trans hq))
  have k := H.mul_mem b' e
  rw [← compose,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.trans_assoc (.mk r),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc] at k
  exact k

include dense localTest in
theorem propagate {x y : X} (p : Path x y) (h : G x) : Cert P G H (.mk p) := by
  let A : Set I := {t | Cert P G H (.mk (p.subpath 0 t))}
  have seed : (0 : I) ∈ A := by
    obtain ⟨U,o,e,T⟩ := localTest (p 0)
    change Cert P G H (.mk (p.subpath 0 0))
    rw [Path.subpath_self,Path.Homotopic.Quotient.mk_refl]
    refine ⟨U,o,e,?_⟩
    intro z gz q hq
    rw [Path.Homotopic.Quotient.refl_trans]
    exact T _ z (by rwa [p.source]) gz _ hq
  have fixed (s : I) : ∀ᶠ t in 𝓝 s, s ∈ A ↔ t ∈ A := by
    obtain ⟨U,o,e,T⟩ := localTest (p s)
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

include dense localTest in
theorem all_good {x y : X} (q : Q x y) (hx : G x) (hy : G y) : closed P q ∈ H := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨_,_,m,f⟩ := propagate P G H dense localTest p hx
  have k := f y hy (Path.refl y) (fun _ => m)
  rwa [Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.trans_refl] at k

/- No finiteness of intersection between the input loop and a dense set is assumed. -/
include dense localTest in
theorem generate : H = ⊤ := by
  obtain ⟨x,_,gx⟩ := dense b _ Filter.univ_mem
  apply top_unique
  intro g _
  have e := all_good P G H dense localTest ((P x).symm.trans (g.toPath.trans (P x))) gx gx
  have k : closed P ((P x).symm.trans (g.toPath.trans (P x))) = g := by
    unfold closed
    rw [← Path.Homotopic.Quotient.trans_assoc (P x).symm g.toPath,
      Path.Homotopic.Quotient.trans_assoc _ (P x) (P x).symm,
      Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.trans_refl,
      ← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  rwa [k] at e
end
end Knot.Sheets.Relay
