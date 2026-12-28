module

public import Knot.Classical

@[expose] public section


/-! Empty minors, the Fox-only input protocol, and an optimal
set of edge measurements for the space of embedded height choices. -/
noncomputable section
namespace Knot.Geometry.ClassicalProjection
open scoped Plane
open Matrix Knot.Count
variable (C : ClassicalProjection) (k : C.KnotLift)

/-- If there is no crossing, the Goeritz matrix has no row after
pinning. Both other presentations have the empty minor as well. -/
theorem crossing_free [IsEmpty C.Site] (s : Finset C.Site) :
    C.table k s = 1 ∧
    C.table k s = (1 : Matrix (Fin 0) (Fin 0) ℤ).det.natAbs ∧
    C.table k s = (Polynomial.eval (-1 : ℤ)
      (1 : Matrix (Fin 0) (Fin 0) (Polynomial ℤ)).det).natAbs := by
  have z := Dehn.sizes C.drawing
  rw [show Nat.card C.Site = 0 by simp] at z
  have h : IsEmpty (Plane.Row C.drawing.visits (Dehn.choice C.drawing)) := by
    constructor
    intro v
    let : Nonempty (Plane.Row C.drawing.visits (Dehn.choice C.drawing)) := ⟨v⟩
    have hpos := Nat.card_pos (α:=Plane.Row C.drawing.visits (Dehn.choice C.drawing))
    omega
  have t : C.table k s = 1 := by
    change (C.drawing.goeritz C.drawing.shade (C.state k s)).det.natAbs = 1
    have he : IsEmpty (Plane.Row C.drawing.visits (C.drawing.smooth C.drawing.shade)) := h
    rw [Matrix.det_isEmpty]
    rfl
  simp [t]

theorem from_fox (r a b : C.Site) :
    Decoder.decode r (Decoder.restrict r (Bracket.code ∘ fun s =>
      (Wir.fox C.projection.visits (C.state k s) a b).det.natAbs)) =
      C.table k := by
  have e := funext fun s => (C.determinants k s a b).1
  exact (congrArg (fun t => Decoder.decode r (Decoder.restrict r (Bracket.code ∘ t))) e.symm).trans
    (C.reconstruction k r)

theorem select (r : C.Site) :
    ∃ e : Fin (cost C.drawing.A) → Protocol.Edge C.drawing.A r, ∀ j : C.KnotLift,
      Set.InjOn (Protocol.observe e) (C.answers j r) := by
  obtain ⟨e,h⟩ := C.drawing.select r
  exact ⟨e,fun j => by rw [C.candidates]; exact h _⟩

end Knot.Geometry.ClassicalProjection
