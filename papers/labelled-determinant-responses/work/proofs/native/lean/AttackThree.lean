module
public import Move.CWir
public import Knot.World

@[expose] public section
noncomputable section
namespace Knot.Stem.Three
open Knot.Wir Knot.Alex

abbrev I := Knot.Site 0
abbrev A : I := none
abbrev B : I := some none
abbrev C : I := some (some 0)

def D : Drawing I := Drawing.extremal 0
def v : I → Bool
  | none => false
  | some none => true
  | some (some _) => false
def before : I → I
  | none => B
  | some none => C
  | some (some _) => A
def above : I → I
  | none => C
  | some none => A
  | some (some _) => B

theorem incoming_eq (i : I) : incoming D.visits v A i = before i := by
  apply previous_unique D.visits v (previous D.visits v A _)
  change Previous (FamilyConway.visits 1) v (under (FamilyConway.visits 1) v i) (before i)
  exact (show ∀ j : I, Previous (FamilyConway.visits 1) v (under (FamilyConway.visits 1) v j)
    (before j) from by unfold Previous; decide +kernel) i

theorem upper_eq (i : I) : top D v A i = above i := by
  apply previous_unique D.visits v (previous D.visits v A _)
  change Previous (FamilyConway.visits 1) v (over (FamilyConway.visits 1) v i) (above i)
  exact (show ∀ j : I, Previous (FamilyConway.visits 1) v (over (FamilyConway.visits 1) v j)
    (above j) from by unfold Previous; decide +kernel) i

abbrev S := Equiv.Perm (Fin 3)
def color : I → S
  | none => Equiv.swap 0 1
  | some none => Equiv.swap 1 2
  | some (some _) => Equiv.swap 0 2

theorem colors (i : I) :
    color (top D v A i) * color (left D v A i) = color (right D v A i) * color (top D v A i) := by
  unfold left right
  rw [upper_eq,incoming_eq]
  apply Equiv.ext
  intro z
  exact (show ∀ j : I, ∀ b : Bool, ∀ u : Fin 3,
    (color (above j) * color (if b then before j else j)) u =
    (color (if b then j else before j) * color (above j)) u by decide +kernel) i (D.turn i ^^ v i) z

abbrev W := Wirtinger D v A
def test : W →* S := lift D v A color colors
abbrev g := gen D v A

theorem eval (i : I) : test (g i) = color i := lift_apply _ _ _ _ _ i

theorem noncomm : g A * g B ≠ g B * g A := by
  intro h
  have e := congrArg test h
  rw [map_mul,map_mul,eval,eval] at e
  exact (show (color A * color B) (0 : Fin 3) ≠ (color B * color A) (0 : Fin 3)
    by decide +kernel) (congrArg (fun w : S => w 0) e)

end Knot.Stem.Three
