module
public import OctahedronData
@[expose] public section
namespace Octahedron
open Knot.Bracket Knot.Response

def vec {α : Type} (a b c d e f : α) (i : Fin 6) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

theorem vec_self {α : Type} (z : Fin 6 → α) : vec (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) = z := by
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl

abbrev State := Fin 6 → Bool

/-- All ones, or exactly one zero in each of two different parts. -/
def good : List State :=
  [ vec true true true false true false,
    vec true true false true true false,
    vec true false true true true false,
    vec false true true true true false,
    vec true true true false false true,
    vec true true false true false true,
    vec true false true true false true,
    vec false true true true false true,
    vec true false true false true true,
    vec false true true false true true,
    vec true false false true true true,
    vec false true false true true true,
    vec true true true true true true ]

theorem good_nodup : good.Nodup := by decide +kernel

def allowed : Finset State := ⟨good,good_nodup⟩

set_option maxHeartbeats 5000000 in
theorem regular_check :
    ∀ a b c d e f : Bool,
      regular (graph mat) (vec a b c d e f) ↔ vec a b c d e f ∈ allowed := by
  decide +kernel

theorem regular_iff (d : State) : regular (graph mat) d ↔ d ∈ allowed := by
  simpa only [vec_self] using regular_check (d 0) (d 1) (d 2) (d 3) (d 4) (d 5)

end Octahedron
