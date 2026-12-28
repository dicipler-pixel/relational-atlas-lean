module
public import DoubleSplit

@[expose] public section
namespace Octahedron.Double
open Knot.Bracket Knot.Response Knot.Pairs
local notation "bits" => Knot.Readings.mask

theorem value (x : Fin 6 → ZMod 2) :
    mag x = 1 ∨ mag x = 3 ∨ mag x = 5 ∨ mag x = 11 := by
  have h : ∀ a b c d e f : ZMod 2, let u := mag (vec a b c d e f)
      u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 11 := by decide +kernel
  simpa only [vec_self] using h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem code_mul (x : Fin 12 → ZMod 2) :
    code (response x) = code (mag (x ∘ L)) + code (mag (x ∘ R)) := by
  unfold response
  rcases value (x ∘ L) with h|h|h|h <;> rcases value (x ∘ R) with e|e|e|e <;>
    rw [h,e] <;> decide

def toggle (x : Fin 12 → ZMod 2) (i j : Fin 12) := if j=i then x j+1 else x j

theorem tLL (x : Fin 12 → ZMod 2) (i : Fin 6) :
    toggle x (L i) ∘ L = flip (x ∘ L) i := by
  funext j
  have h : Function.Injective L := Fin.castAdd_injective _ _
  simp [toggle,flip,h.eq_iff]

theorem tRR (x : Fin 12 → ZMod 2) (i : Fin 6) :
    toggle x (R i) ∘ R = flip (x ∘ R) i := by
  funext j
  have h : Function.Injective R := Fin.natAdd_injective _ _
  simp [toggle,flip,h.eq_iff]

theorem tLR (x : Fin 12 → ZMod 2) (i : Fin 6) : toggle x (L i) ∘ R = x ∘ R := by
  funext j
  simp [toggle,(apart i j).symm]

theorem tRL (x : Fin 12 → ZMod 2) (i : Fin 6) : toggle x (R i) ∘ L = x ∘ L := by
  funext j
  simp [toggle,apart j i]

theorem mixed (x : Fin 12 → ZMod 2) :
    ∀ i j : Fin 12, i ≠ j →
    code (response (toggle x i)) + code (response (toggle x j)) -
      code (response x) - code (response (toggle (toggle x j) i)) =
      coeff (graph joined) (sign x) i j := by
  rw [Fin.forall_fin_add (m:=6) (n:=6)]
  constructor <;> intro i <;> rw [Fin.forall_fin_add (m:=6) (n:=6)] <;> constructor <;> intro j h
  all_goals simp only [show (Fin.castAdd 6 : Fin 6 → Fin 12) = L from rfl,
      show (Fin.natAdd 6 : Fin 6 → Fin 12) = R from rfl] at h ⊢
  all_goals simp only [code_mul,tLL,tRR,tLR,tRL]
  · have ne : i ≠ j := fun e => h (congrArg L e)
    have a : coeff (graph joined) (sign x) (L i) (L j) =
        coeff (graph mat) (sign (x ∘ L)) i j := by simp [coeff,graph,sign,LL]
    rw [a,← Octahedron.mixed _ ne]
    abel
  · simp [coeff,graph,weight,LR]
    abel
  · simp [coeff,graph,weight,RL]
    abel
  · have ne : i ≠ j := fun e => h (congrArg R e)
    have a : coeff (graph joined) (sign x) (R i) (R j) =
        coeff (graph mat) (sign (x ∘ R)) i j := by simp [coeff,graph,sign,RR]
    rw [a,← Octahedron.mixed _ ne]
    abel

theorem insert_toggle (x : Fin 12 → ZMod 2) {s : Finset (Fin 12)} {i : Fin 12} (h : i ∉ s) :
    x + bits (insert i s) = toggle (x + bits s) i := by
  funext j
  by_cases e : j = i <;> simp [e,toggle,Knot.Readings.mask,h]

theorem valid (x : Fin 12 → ZMod 2) :
    Knot.Pairs.Valid (graph joined) (sign x) (code ∘ full response x) := by
  constructor
  · intro i
    simp [graph,joined]
  · intro s
    have eq : x + bits sᶜ = x + bits s + 1 := by
      funext i
      by_cases e : i ∈ s <;> simp [Knot.Readings.mask,e,add_assoc,show (1:ZMod 2)+1=0 by decide]
    have m (y : Fin 12 → ZMod 2) (f : Fin 6 → Fin 12) : (y + 1) ∘ f = y ∘ f + 1 := rfl
    simp only [Function.comp_apply,full,eq,response,m,complement]
  · intro s i j h hi hj
    have hs : i ∉ insert j s := by simp [hi,h]
    simp only [Function.comp_apply,full,insert_toggle x hi,insert_toggle x hs,insert_toggle x hj]
    rw [mixed _ i j h]
    simp [coeff,sign,Knot.Readings.mask,hi,hj]
end Octahedron.Double
