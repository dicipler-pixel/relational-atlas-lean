module

public import Knot.ContinuousCut

@[expose] public section


/-! Recover sufficiently small horizontal test segments from a single
regular marked point. The marker can lie on any arc with an isolated
transverse level crossing. Compactness excludes distant returns.
No prior bound on the clearance is an input. -/
noncomputable section
namespace Knot.Winding
open Set Filter Topology

variable {f : ℝ → Pt} {t l r : ℝ}

def Solo (f : ℝ → Pt) (t : ℝ) : Prop :=
  ∀ u ∈ Icc (0 : ℝ) 1, f u = f t → u = t

/-- The second coordinate crosses its level in either direction. -/
def Transverse (f : ℝ → Pt) (t : ℝ) : Prop :=
  (∀ᶠ u in 𝓝 t, (u < t → (f u).2 < (f t).2) ∧ (t < u → (f t).2 < (f u).2)) ∨
  (∀ᶠ u in 𝓝 t, (u < t → (f t).2 < (f u).2) ∧ (t < u → (f u).2 < (f t).2))

theorem near_level (hf : Continuous f) (hs : Solo f t) (ht : Transverse f t) :
    ∃ δ > (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, (f u).2 = (f t).2 → u ≠ t →
      δ ≤ |(f u).1 - (f t).1| := by
  have level : ∀ᶠ u in 𝓝 t, (f u).2 = (f t).2 → u = t := by
    rcases ht with h|h
    · filter_upwards [h] with u hu e
      exact le_antisymm (le_of_not_gt (fun h' => (hu.2 h').ne e.symm))
        (le_of_not_gt (fun h' => (hu.1 h').ne e))
    · filter_upwards [h] with u hu e
      exact le_antisymm (le_of_not_gt (fun h' => (hu.2 h').ne e))
        (le_of_not_gt (fun h' => (hu.1 h').ne e.symm))
  obtain ⟨x,y,hxy,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp level
  let K := Icc (0:ℝ) 1 ∩ (Ioo x y)ᶜ
  have hk : IsCompact K := isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
  have ho : IsOpen ((f '' K)ᶜ) := (hk.image hf).isClosed.isOpen_compl
  have hn : f t ∈ (f '' K)ᶜ := by
    rintro ⟨u,⟨hu,hn⟩,e⟩
    exact hn ((hs u hu e).symm ▸ hxy)
  have line : Continuous (fun a : ℝ => (a,(f t).2)) := continuous_id.prodMk continuous_const
  have hv : (fun a : ℝ => (a,(f t).2)) ⁻¹' (f '' K)ᶜ ∈ 𝓝 (f t).1 :=
    line.continuousAt (ho.mem_nhds hn)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨δ,hδ,?_⟩
  intro u hu e b
  apply le_of_not_gt
  intro h
  have h' : (f u).1 ∈ Metric.ball (f t).1 δ := by rwa [Metric.mem_ball,Real.dist_eq]
  exact hd h' ⟨u,⟨hu,fun q => b (he q e)⟩,Prod.ext rfl e⟩

def marker (p : Pt) (ε : ℝ) (b : Bool) : Pt :=
  (if b then p.1 - ε else p.1 + ε,p.2)

theorem small_cut (hf : Continuous f) (hs : Solo f t) (ht : Transverse f t)
    (hl : 0 ≤ l) (hr : r ≤ 1) (h₁ : l < t) (h₂ : t < r) :
    ∃ δ > (0:ℝ), ∀ ε ∈ Ioo 0 δ, ∃ c : Cut f (marker (f t) ε),
      l < c.a ∧ c.a < t ∧ t < c.b ∧ c.b < r := by
  obtain ⟨δ,hδ,hd⟩ := near_level hf hs ht
  refine ⟨δ,hδ,?_⟩
  rintro ε ⟨hε,hε'⟩
  have hz : ∀ᶠ u in 𝓝 t, (f t).1 - ε < (f u).1 ∧ (f u).1 < (f t).1 + ε := by
    exact hf.fst.continuousAt (Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε))
  let S := {u : ℝ | (u < t → (f u).2 < (f t).2) ∧ (t < u → (f t).2 < (f u).2)}
  let D := {u : ℝ | (u < t → (f t).2 < (f u).2) ∧ (t < u → (f u).2 < (f t).2)}
  obtain ⟨V,hV,eV⟩ : ∃ V ∈ 𝓝 t, V ⊆ S ∨ V ⊆ D := by
    rcases ht with h|h
    · exact ⟨S,h,Or.inl (Subset.rfl)⟩
    · exact ⟨D,h,Or.inr (Subset.rfl)⟩
  obtain ⟨x,y,⟨hx,hy⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhds h₁ h₂) (inter_mem hV hz))
  obtain ⟨a,ha,at'⟩ := exists_between hx
  obtain ⟨b,tb,hb⟩ := exists_between hy
  have ha' := h (show a ∈ Ioo x y from ⟨ha,at'.trans hy⟩)
  have hb' := h (show b ∈ Ioo x y from ⟨hx.trans tb,hb⟩)
  have str : (f a).2 < (f t).2 ∧ (f t).2 < (f b).2 ∨
      (f b).2 < (f t).2 ∧ (f t).2 < (f a).2 := by
    rcases eV with e|e
    · exact .inl ⟨(e ha'.2.1).1 at',(e hb'.2.1).2 tb⟩
    · exact .inr ⟨(e hb'.2.1).2 tb,(e ha'.2.1).1 at'⟩
  have out (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (ho : u ≤ a ∨ b ≤ u)
      (he : (f u).2 = (f t).2) :
      (f u).1 < min ((f t).1 + ε) ((f t).1 - ε) ∨
      max ((f t).1 + ε) ((f t).1 - ε) < (f u).1 := by
    have hne : u ≠ t := by intro eq; subst u; rcases ho with e|e <;> linarith
    have hd' := lt_of_lt_of_le hε' (hd u hu he hne)
    rw [lt_abs] at hd'
    rcases hd' with e|e
    · right; rw [max_lt_iff]; constructor <;> linarith
    · left; rw [lt_min_iff]; constructor <;> linarith
  refine ⟨⟨a,b,hl.trans ha'.1.1.le,(at'.trans tb).le,hb'.1.2.le.trans hr,
    rfl,str,Or.inl ?_,out⟩,ha'.1.1,at',tb,hb'.1.2⟩
  intro u hu
  exact (h (show u ∈ Ioo x y from
    ⟨lt_of_lt_of_le ha hu.1,lt_of_le_of_lt hu.2 hb⟩)).2.2

end Knot.Winding
