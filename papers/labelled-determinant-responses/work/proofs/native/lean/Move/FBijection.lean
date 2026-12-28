module

public import Move.FMoves

@[expose] public section


/-! Every local replacement preserves colors at every exterior segment,
with a unique value for each interior segment on both sides. -/

noncomputable section
namespace Knot.Reid.Action
variable {I T C : Type} {flip : T → T}
variable {A : Action T C flip} {z : C} {E : Net T} {s : Frame I}
    {P Q : Panel I T} {v w u : (I → C) → I → C}

theorem rewrite_inside [Fintype I] (hE : s.Clear E)
    (l : A.Computes P v u) (r : A.Computes Q w u)
    {y : ℕ → C} (h : A.Good z (s.splice flip E P) y) :
    A.Good z (s.splice flip E Q) (s.fill y (w (s.entry y))) := by
  obtain ⟨d,e⟩ := (A.good_splice ..).mp h
  refine (A.good_splice ..).mpr ⟨s.exterior hE A z d _,(r ..).mpr ?_⟩
  rw [s.first,s.last,s.middle]
  exact ⟨rfl,((l ..).mp e).2⟩

theorem cycle_inside (l : A.Computes P v u) (w : (I → C) → I → C)
    {y : ℕ → C} (h : A.Good z (s.splice flip E P) y) :
    s.fill (s.fill y (w (s.entry y))) (v (s.entry (s.fill y (w (s.entry y))))) = y := by
  obtain ⟨_,e⟩ := (A.good_splice ..).mp h
  rw [s.first,← ((l ..).mp e).1,s.reset]

def equiv_inside [Fintype I] (hE : s.Clear E) (z : C)
    (l : A.Computes P v u) (r : A.Computes Q w u) :
    A.Solutions z (s.splice flip E P) ≃ A.Solutions z (s.splice flip E Q) where
  toFun y := ⟨_,rewrite_inside hE l r y.property⟩
  invFun y := ⟨_,rewrite_inside hE r l y.property⟩
  left_inv y := Subtype.ext (cycle_inside l w y.property)
  right_inv y := Subtype.ext (cycle_inside r v y.property)

variable (A z)

theorem step {D D' : Net T} (h : Step flip D D') :
    Nonempty (A.Solutions z D ≃ A.Solutions z D') := by
  cases h with
  | one _ _ t h =>
    let : Nonempty T := ⟨t⟩
    exact ⟨equiv_inside h z A.straight_ok (A.curl_ok t)⟩
  | two _ _ t h =>
    let : Nonempty T := ⟨t⟩
    exact ⟨equiv_inside h z A.straight_ok (A.bigon_ok t)⟩
  | three _ _ t u h =>
    exact ⟨equiv_inside h z (A.triangle_ok t u) (A.slid_ok t u)⟩

theorem reidemeister {D D' : Net T} (h : Relation.EqvGen (Step flip) D D') :
    Nonempty (A.Solutions z D ≃ A.Solutions z D') := by
  induction h with
  | rel _ _ h => exact A.step z h
  | refl => exact ⟨.refl _⟩
  | symm _ _ _ h => exact ⟨h.some.symm⟩
  | trans _ _ _ _ _ h g => exact ⟨h.some.trans g.some⟩

end Knot.Reid.Action
