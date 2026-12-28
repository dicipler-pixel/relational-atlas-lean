module

public import Knot.ContinuousAtlas

@[expose] public section


/-!
# Build complement paths from overlapping local slices

A preconnected parameter interval suffices for joining any two marked
points. Only adjacent slices have a contact requirement.
-/
noncomputable section
namespace Knot.Geometry
open Winding Set Filter Topology

variable {f : ℝ → Pt} {p q r : Pt} {I : Set ℝ}

theorem Route.symm (h : Route f p q) : Route f q p := by
  obtain ⟨z,hz,hp,hq,hclear⟩ := h
  refine ⟨fun x => z (1-x),hz.comp (continuous_const.sub continuous_id),?_,?_,?_⟩
  · simpa using hq
  · simpa using hp
  · intro x hx
    exact hclear _ ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

theorem Route.trans (h : Route f p q) (g : Route f q r) : Route f p r := by
  obtain ⟨z,hz,hp,hq,hclear⟩ := h
  obtain ⟨w,hw,hq',hr,hclear'⟩ := g
  let a := fun x : ℝ => x + x
  have ha : Continuous a := continuous_id.add continuous_id
  have he : ∀ x, a x = 1 → z (a x) = w (a x - 1) := by
    intro x hx
    rw [hx,sub_self,hq,hq']
  refine ⟨fun x => if a x ≤ 1 then z (a x) else w (a x - 1),
    (hz.comp ha).if_le (hw.comp (ha.sub continuous_const)) ha continuous_const he,?_,?_,?_⟩
  · simp [a,hp]
  · simp [a,hr]
  · intro x hx
    rcases hx with ⟨lo,hi⟩
    dsimp only
    split
    · next h => exact hclear _ ⟨add_nonneg lo lo,h⟩
    · next h =>
      exact hclear' _ ⟨sub_nonneg.mpr (le_of_not_ge h),
        sub_le_iff_le_add.mpr (add_le_add hi hi)⟩

structure Corridor (f : ℝ → Pt) (I : Set ℝ) where
  slice : ℝ → Set Pt
  nonempty : ∀ t ∈ I, (slice t).Nonempty
  internal : ∀ t ∈ I, ∀ p ∈ slice t, ∀ q ∈ slice t, Route f p q
  contact : ∀ t ∈ I, ∀ᶠ u in 𝓝[I] t, (slice t ∩ slice u).Nonempty

theorem Corridor.join (c : Corridor f I) (hc : IsPreconnected I) {t u : ℝ}
    (ht : t ∈ I) (hu : u ∈ I) {p q : Pt} (hp : p ∈ c.slice t) (hq : q ∈ c.slice u) :
    Route f p q := by
  let P := fun x y => ∀ a ∈ c.slice x, ∀ b ∈ c.slice y, Route f a b
  refine hc.induction₂ P ?_ ?_ ?_ ht hu p hp q hq
  · intro x hx
    filter_upwards [c.contact x hx,self_mem_nhdsWithin] with y e hy
    obtain ⟨w,wx,wy⟩ := e
    exact fun a ha b hb => (c.internal x hx a ha w wx).trans (c.internal y hy w wy b hb)
  · intro x y z _ hy _ hxy hyz a ha b hb
    obtain ⟨w,hw⟩ := c.nonempty y hy
    exact (hxy a ha w hw).trans (hyz w hw b hb)
  · exact fun _ _ _ _ h a ha b hb => (h b hb a ha).symm

end Knot.Geometry
