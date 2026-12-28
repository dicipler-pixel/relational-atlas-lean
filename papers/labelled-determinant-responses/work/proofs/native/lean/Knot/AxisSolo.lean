module

public import Knot.AxisAtlas
public import Knot.Projection

@[expose] public section


/-! A time between consecutive visits cannot have a second preimage.
A coordinate shear preserves every event and rank. -/
noncomputable section
namespace Knot.Geometry.Projection
open Winding Set

variable (p : Projection)

theorem solo (k : ℕ) (_hk : k ≤ Fintype.card p.Site * 2) {t : ℝ}
    (ht : 0 < t) (hu : t < 1) (a : ∀ j, j < k → p.time j < t)
    (b : ∀ j, k ≤ j → j < Fintype.card p.Site * 2 → t < p.time j) : Solo p.f t := by
  have avoid (j : ℕ) (hj : j < Fintype.card p.Site * 2) : p.time j ≠ t := by
    by_cases u : j < k
    · exact (a j u).ne
    exact (b j (by omega) hj).ne'
  rintro u ⟨h₁,h₂⟩ e
  rcases h₁.eq_or_lt with rfl|h₁
  · exact (p.seam t ⟨ht,hu⟩ e.symm).elim
  rcases h₂.eq_or_lt with rfl|h₂
  · exact (p.seam t ⟨ht,hu⟩ (e.symm.trans p.closed.symm)).elim
  rcases lt_trichotomy u t with q|q|q
  · let i : p.Site := ⟨(u,t),h₁,q,hu,e⟩
    exact (avoid (p.visits.right i) (p.trace.bounded i) (p.right_time i)).elim
  · exact q
  · let i : p.Site := ⟨(t,u),ht,q,h₂,e.symm⟩
    exact (avoid (p.visits.left i) ((p.visits.ordered i).trans (p.trace.bounded i))
      (p.left_time i)).elim

def shear (w : ℝ) (z : Pt) : Pt := (z.1,z.2 + w * z.1)

theorem shear_injective (w : ℝ) : Function.Injective (shear w) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ e
  simp only [shear,Prod.mk.injEq] at e
  exact Prod.ext e.1 (add_right_cancel (e.1.symm ▸ e.2 : y + w*x = b+w*x))

def sheared (w : ℝ) : Trace p.Site where
  f := shear w ∘ p.f
  continuous := p.continuous.fst.prodMk
    (p.continuous.snd.add (continuous_const.mul p.continuous.fst))
  closed := congrArg (shear w) p.closed
  visits := p.visits
  time := p.time
  increasing := p.trace.increasing
  bounded := p.trace.bounded
  start := p.trace.start
  finish := p.trace.finish
  same i := congrArg (shear w) (p.trace.same i)

theorem events_shear (w : ℝ) : events (p.sheared w).f = events p.f := by
  ext q
  simp [events,sheared,(shear_injective w).eq_iff]

theorem solo_shear (w : ℝ) {t : ℝ} (h : Solo p.f t) : Solo (p.sheared w).f t :=
  fun u hu e => h u hu (shear_injective w e)

end Knot.Geometry.Projection
