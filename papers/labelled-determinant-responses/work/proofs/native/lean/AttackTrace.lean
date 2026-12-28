module
public import AttackRadius
public import GenRoof

@[expose] public section
noncomputable section
namespace Knot.Stem.Trace
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Relay Set Filter Topology Metric unitInterval

variable (C : ClassicalProjection)

def normal (t : ℝ) : Pt := (-(deriv C.f t).2,(deriv C.f t).1)

theorem normal_cont : Continuous (normal C) :=
  (C.smooth.continuous_deriv le_rfl).snd.neg.prodMk (C.smooth.continuous_deriv le_rfl).fst

theorem oriented (t : ℝ) : 0 < cross (deriv C.f t) (normal C t) := by
  have u : 0 < (deriv C.f t).1^2 + (deriv C.f t).2^2 := by
    by_cases h : (deriv C.f t).1 = 0
    · have q : (deriv C.f t).2 ≠ 0 := fun e => C.regular t (Prod.ext h e)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero q)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  simp only [normal,cross]
  nlinarith

def Safe (t r : ℝ) : Prop := Solo C.f t ∧ 0 < r ∧
  ∀ u : ℝ, |u| ≤ r → u ≠ 0 → Clear C.f (C.f t + u • normal C t) 0 1

theorem near {t : ℝ} (a : Solo C.f t) :
    ∃ δ > (0:ℝ), ∀ᶠ s in 𝓝 t, Solo C.f s → ∀ r ∈ Ioo 0 δ, Safe C s r := by
  have sec := Projection.secant_of_strict (C.smooth.hasStrictDerivAt (x:=t) one_ne_zero)
  have plus : positive true (deriv C.f t) (normal C t) := oriented C t
  have minus : positive false (deriv C.f t) (-normal C t) := by
    change 0 < -cross _ _
    simpa [cross] using oriented C t
  obtain ⟨U,hU,V,hV,δ,hδ,g⟩ := wedge C.smooth.continuous a sec plus
  obtain ⟨P,hP,Q,hQ,ε,hε,f⟩ := wedge C.smooth.continuous a sec minus
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  filter_upwards [hU,hP,(normal_cont C).continuousAt.preimage_mem_nhds hV,
    (normal_cont C).neg.continuousAt.preimage_mem_nhds hQ] with s us ps vs qs
  intro b r hr
  refine ⟨b,hr.1,?_⟩
  intro u hu nu
  rcases lt_or_gt_of_ne nu with z|z
  · rw [abs_of_neg z] at hu
    have w := f s ps _ qs (-u) ⟨neg_pos.mpr z,hu.trans_lt ((lt_min_iff.mp hr.2).2)⟩
    simpa using w
  · rw [abs_of_pos z] at hu
    exact g s us _ vs u ⟨z,hu.trans_lt ((lt_min_iff.mp hr.2).1)⟩

theorem exists_safe {t : ℝ} (a : Solo C.f t) : ∃ r, Safe C t r := by
  obtain ⟨δ,hδ,z⟩ := near C a
  exact ⟨_,z.self_of_nhds a (δ/2) ⟨half_pos hδ,half_lt_self hδ⟩⟩

abbrev Domain := {p : ℝ × ℝ // Safe C p.1 p.2}

theorem radial {t r s : ℝ} (a : Safe C t r) (b : Safe C t s) :
    Joined (⟨(t,r),a⟩ : Domain C) ⟨(t,s),b⟩ := by
  have pass (u : I) : Safe C t (Path.segment r s u) := by
    have q : Path.segment r s u ∈ Ioc 0 (max r s) :=
      (convex_Ioc (0:ℝ) (max r s)).segment_subset ⟨a.2.1,le_max_left _ _⟩
        ⟨b.2.1,le_max_right _ _⟩ (by rw [← Path.range_segment]; exact mem_range_self u)
    refine ⟨a.1,q.1,?_⟩
    intro z hz
    rcases le_max_iff.mp (hz.trans q.2) with e|e
    · exact a.2.2 z e
    · exact b.2.2 z e
  exact ⟨⟨⟨fun u => ⟨(t,Path.segment r s u),pass u⟩,by fun_prop⟩,
    by apply Subtype.ext; simp,by apply Subtype.ext; simp⟩⟩

/-- All valid radius/time pairs on a connected interval of solo visits
are joined by legitimate movements of the actual transverse disk. -/
theorem trace {S : Set ℝ} (connected : IsPreconnected S)
    (solo : ∀ s ∈ S, Solo C.f s) {t u : ℝ} (ht : t ∈ S) (hu : u ∈ S)
    {r s : ℝ} (a : Safe C t r) (b : Safe C u s) :
    Joined (⟨(t,r),a⟩ : Domain C) ⟨(u,s),b⟩ := by
  let P := fun x y => ∀ r s, ∀ (i : Safe C x r) (j : Safe C y s),
    Joined (⟨(x,r),i⟩ : Domain C) ⟨(y,s),j⟩
  refine connected.induction₂ P ?_ ?_ ?_ ht hu r s a b
  · intro x hx
    obtain ⟨δ,hδ,e⟩ := near C (solo x hx)
    obtain ⟨ε,hε,w⟩ := Metric.mem_nhds_iff.mp e
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε),self_mem_nhdsWithin]
      with y hy sy
    have f (z) (hz : z ∈ ball x ε) (sz : z ∈ S) : Safe C z (δ/2) :=
      w hz (solo z sz) _ ⟨half_pos hδ,half_lt_self hδ⟩
    have m (v : I) : Safe C (Path.segment x y v) (δ/2) := by
      have l : Path.segment x y v ∈ segment ℝ x y := by
        rw [← Path.range_segment]; exact mem_range_self v
      exact f _ ((convex_ball x ε).segment_subset (mem_ball_self hε) hy l)
        (connected.ordConnected.convex.segment_subset hx sy l)
    intro r' s' i j
    refine (radial C i (f x (mem_ball_self hε) hx)).trans
      (Joined.trans ?_ (radial C (f y hy sy) j))
    exact ⟨⟨⟨fun v => ⟨(Path.segment x y v,δ/2),m v⟩,by fun_prop⟩,
      by apply Subtype.ext; simp,by apply Subtype.ext; simp⟩⟩
  · intro x y z _ hy _ hxy hyz r' s' i j
    obtain ⟨v,hv⟩ := exists_safe C (solo y hy)
    exact (hxy _ v i hv).trans (hyz v _ hv j)
  · exact fun _ _ _ _ h _ _ i j => (h _ _ j i).symm

end Knot.Stem.Trace
