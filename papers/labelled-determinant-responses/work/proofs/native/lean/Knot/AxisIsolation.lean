module

public import Knot.AxisSecant
public import Knot.NearCross
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section


/-! Isolate every event directly from nonzero strict derivatives and
transversality. The diagonal uses regularity, and the closed seam
reduces to the same argument after a translation by one period. -/
noncomputable section
namespace Knot.Geometry.Projection
open Set Winding Filter Topology Crossing

variable {f D : ℝ → Pt} {a b : ℝ}

theorem near_injective (reg : D a ≠ 0) (deriv : HasStrictDerivAt f (D a) a) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (a,a), f q.1 = f q.2 → q.1 = q.2 := by
  obtain ⟨S,hS,e,g⟩ := secant_of_strict deriv
  have he : S (a,a) ≠ 0 := e ▸ reg
  filter_upwards [hS.tendsto.eventually_ne he] with q hq
  intro h
  by_contra hne
  exact smul_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) hq
    ((g q.1 q.2).symm.trans (sub_eq_zero.mpr h.symm))

theorem near_transverse (eq : f a = f b)
    (da : HasStrictDerivAt f (D a) a) (db : HasStrictDerivAt f (D b) b)
    (diff : cross (D a) (D b) ≠ 0) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (a,b), f q.1 = f q.2 → q = (a,b) := by
  obtain ⟨S,hS,eS,gS⟩ := secant_of_strict da
  obtain ⟨T,hT,eT,gT⟩ := secant_of_strict db
  have u : Tendsto S (𝓝 (a,a)) (𝓝 (D a)) := eS ▸ hS.tendsto
  have v : Tendsto T (𝓝 (b,b)) (𝓝 (D b)) := eT ▸ hT.tendsto
  have x : Tendsto Prod.fst (𝓝 (a,b)) (𝓝 a) := continuous_fst.tendsto _
  have y : Tendsto Prod.snd (𝓝 (a,b)) (𝓝 b) := continuous_snd.tendsto _
  have h := cross_lim (u.comp ((tendsto_const_nhds (x := a)).prodMk_nhds x))
    (v.comp ((tendsto_const_nhds (x := b)).prodMk_nhds y))
  filter_upwards [h.eventually_ne diff] with q hq
  intro e
  change cross (S (a,q.1)) (T (b,q.2)) ≠ 0 at hq
  have rel : (q.1 - a) • S (a,q.1) = (q.2 - b) • T (b,q.2) := by
    rw [← gS,← gT,eq,e]
  exact Prod.ext (by
      by_contra ne
      exact nonparallel (a:=T (b,q.2)) (b:=S (a,q.1))
        (by rw [anti]; exact neg_ne_zero.mpr hq) (sub_ne_zero.mpr ne) rel.symm)
    (by
      by_contra ne
      exact nonparallel hq (sub_ne_zero.mpr ne) rel)

theorem isolate (per : Function.Periodic f 1)
    (clean : ∀ t ∈ Ioo (0:ℝ) 1, f t ≠ f 0)
    (reg : ∀ t : ℝ, D t ≠ 0) (deriv : ∀ t, HasStrictDerivAt f (D t) t)
    (tr : ∀ q ∈ events f, cross (D q.1) (D q.2) ≠ 0)
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1)
    (e : f a = f b) : ∀ᶠ q in 𝓝 (a,b), q ∈ events f → q = (a,b) := by
  rcases lt_trichotomy a b with lt|eq|gt
  · rcases ha.1.eq_or_lt with z|pos
    · subst a
      rcases hb.2.eq_or_lt with one|small
      · subst b
        have shift : Tendsto (fun q : ℝ × ℝ => (q.1,q.2-1)) (𝓝 (0,1)) (𝓝 (0,0)) := by
          simpa using (show Continuous (fun q : ℝ × ℝ => (q.1,q.2-1)) from
            continuous_fst.prodMk (continuous_snd.sub continuous_const)).tendsto (0,1)
        filter_upwards [shift.eventually (near_injective (reg 0) (deriv 0))] with q hq
        rintro ⟨h₁,_,h₂,he⟩
        have u : q.1 = q.2-1 := hq (he.trans (per.sub_eq _).symm)
        linarith
      exact (clean b ⟨lt,small⟩ e.symm).elim
    rcases hb.2.eq_or_lt with one|small
    · subst b
      exact (clean a ⟨pos,lt⟩ (e.trans per.eq)).elim
    have h : (a,b) ∈ events f := ⟨pos,lt,small,e⟩
    filter_upwards [near_transverse e (deriv a) (deriv b) (tr (a,b) h)] with q hq
    exact fun u => hq u.2.2.2
  · subst b
    filter_upwards [near_injective (reg a) (deriv a)] with q hq
    exact fun u => (u.2.1.ne (hq u.2.2.2)).elim
  · have h : ∀ᶠ q : ℝ × ℝ in 𝓝 (a,b), q.2 < q.1 :=
      (isOpen_lt continuous_snd continuous_fst).mem_nhds gt
    filter_upwards [h] with q hq
    exact fun u => (hq.not_gt u.2.1).elim

def ofRegular (f D : ℝ → Pt) (per : Function.Periodic f 1) (hf : Continuous f)
    (clean : ∀ t ∈ Ioo (0:ℝ) 1, f t ≠ f 0)
    (mate : ∀ a ∈ Ioo (0:ℝ) 1, ∀ b ∈ Ioo (0:ℝ) 1, ∀ c ∈ Ioo (0:ℝ) 1,
      a ≠ b → a ≠ c → f a = f b → f a = f c → b = c)
    (reg : ∀ t : ℝ, D t ≠ 0) (deriv : ∀ t, HasStrictDerivAt f (D t) t)
    (transverse : ∀ q ∈ events f, cross (D q.1) (D q.2) ≠ 0) : Projection where
  f := f
  continuous := hf
  closed := per.eq.symm
  seam := clean
  mate := mate
  isolated := isolate per clean reg deriv transverse

end Knot.Geometry.Projection
