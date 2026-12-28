module
public import Knot.Classical

@[expose] public section
noncomputable section
namespace Knot.Stem.Trace
open Knot.Geometry Knot.Wir

theorem occupied (p : Projection) (l : ℕ) (hl : l < Fintype.card p.Site * 2) :
    ∃ i, p.visits.left i = l ∨ p.visits.right i = l := by
  have surj : Function.Surjective p.pos :=
    (Fintype.bijective_iff_injective_and_card p.pos).mpr
      ⟨p.pos_inj,by simp⟩ |>.2
  obtain ⟨⟨i,b⟩,e⟩ := surj ⟨l,hl⟩
  cases b
  · exact ⟨i,.inl (congrArg Fin.val e)⟩
  · exact ⟨i,.inr (congrArg Fin.val e)⟩

theorem glued {G : Type} (z : ℕ → G) (C : ClassicalProjection) (k : C.KnotLift)
    (r : C.Site) (seam : z (Fintype.card C.Site * 2) = z 0)
    (overeq : ∀ i, z (Wir.over C.drawing.visits (C.projection.above k) i) =
      z (Wir.over C.drawing.visits (C.projection.above k) i + 1))
    (l : ℕ) (hl : l ≤ Fintype.card C.Site * 2) :
    z (Wir.under C.drawing.visits (C.projection.above k)
      (Wir.arc C.drawing.visits (C.projection.above k) r l) + 1) = z l := by
  let p := C.drawing.visits
  let v := C.projection.above k
  let N := Fintype.card C.Site * 2
  let y := fun j => z (min j N)
  have hr (i : C.Site) : p.right i < N := C.projection.trace.bounded i
  have hu (i : C.Site) : under p v i < N := by
    unfold under; split
    · exact hr i
    · exact (p.ordered i).trans (hr i)
  have h : Along p v y := by
    constructor
    · intro j a
      by_cases u : j < N
      · obtain ⟨i,b|b⟩ := occupied C.projection j u
        · exact ((a i).1 b).elim
        · exact ((a i).2 b).elim
      rw [show y j = z N from congrArg z (min_eq_right (le_of_not_gt u)),
        show y (j+1) = z N from congrArg z (min_eq_right (by omega))]
    · intro j a
      have e : N ≤ j := by
        by_contra! h'
        obtain ⟨i,b|b⟩ := occupied C.projection j h'
        · exact ((p.ordered i).trans (a i)).ne b
        · exact (a i).ne b
      simpa only [y,min_eq_right e,zero_min] using (show y j = z 0 by
        unfold y; rw [min_eq_right e]; exact seam)
    · intro i
      have ho : over p v i < N := by
        unfold over; split
        · exact (p.ordered i).trans (hr i)
        · exact hr i
      unfold y
      rw [min_eq_left ho.le,min_eq_left ho]
      exact overeq i
  have b := along_recover p v r h l
  unfold y at b
  rwa [min_eq_left hl,min_eq_left (hu _)] at b

end Knot.Stem.Trace
