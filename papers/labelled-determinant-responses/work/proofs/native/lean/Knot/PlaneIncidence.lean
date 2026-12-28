module

public import Knot.Plane
public import Knot.Arcs
public import Knot.Incidence

@[expose] public section


/-! The incidence graph has one vertex per circle of the chosen smoothing.
An edge joins the two circles on the first visit to a crossing. A loop is
allowed. Give the vertex containing the initial arc potential zero.
The resulting binary potentials correspond bijectively to color jumps. -/
noncomputable section
namespace Knot.Plane
open Count Arcs Matrix Conway

variable {ι : Type} (u : Visits ι) (d : ι → Bool)

def vertex (k : ℕ) : Component u d := Quotient.mk (connected u d) k
def head (i : ι) := vertex u d (u.left i+1)
def tail (i : ι) := vertex u d (u.left i)
abbrev Row := {v : Component u d // v ≠ vertex u d 0}

scoped instance vertexEq : DecidableEq (Component u d) := Classical.typeDecidableEq _

def incidence : Matrix (Row u d) ι ℤ :=
  Goeritz.incidence (vertex u d 0) (head u d) (tail u d)

def extend (x : Row u d → F) (v : Component u d) : F :=
  if h : v ≠ vertex u d 0 then x ⟨v,h⟩ else 0

theorem extend_zero (x : Row u d → F) : extend u d x (vertex u d 0) = 0 := by
  simp [extend]

theorem extend_row (x : Row u d → F) (i : Row u d) : extend u d x i.val = x i := by
  simp [extend,i.property]

variable [Fintype ι]

scoped instance vertices : Fintype (Component u d) := by
  let _ : Finite (Component u d) := finite_components u d
  exact Fintype.ofFinite _

abbrev changes := (op (mat u) (Bracket.bit ∘ d)).ker

def coord : (Component u d → F) ≃ F × changes u d :=
  (componentEquiv u d).symm.trans (paintEquiv u d).symm

theorem coord_zero (g : Component u d → F) : (coord u d g).1 = g (vertex u d 0) := rfl

/-- Each reduced potential appears exactly once in the change space. -/
def jumpsEquiv : (Row u d → F) ≃ changes u d where
  toFun x := (coord u d (extend u d x)).2
  invFun v i := (coord u d).symm (0,v) i.val
  left_inv x := by
    have e : (0,(coord u d (extend u d x)).2) = coord u d (extend u d x) :=
      Prod.ext (extend_zero u d x).symm rfl
    funext i
    change (coord u d).symm (0,(coord u d (extend u d x)).2) i.val = _
    rw [e,Equiv.symm_apply_apply,extend_row]
  right_inv v := by
    let g := (coord u d).symm (0,v)
    have hz : g (vertex u d 0) = 0 := by
      rw [← coord_zero u d g]
      exact congrArg Prod.fst ((coord u d).apply_symm_apply (0,v))
    have ext : extend u d (fun i => g i.val) = g := by
      funext i
      by_cases h : i = vertex u d 0
      · rw [h,extend_zero,hz]
      · simp [extend,h]
    change (coord u d (extend u d (fun i => g i.val))).2 = _
    rw [ext]
    exact congrArg Prod.snd ((coord u d).apply_symm_apply (0,v))

theorem eval_sum (x : Row u d → F) (v : Component u d) :
    (∑ i : Row u d, (if i.val = v then (1 : F) else 0) * x i) = extend u d x v := by
  by_cases h : v ≠ vertex u d 0
  · rw [Finset.sum_eq_single (⟨v,h⟩ : Row u d)]
    · simp [extend,h]
    · intro i _ ne
      have z : i.val ≠ v := fun e => ne (Subtype.ext e)
      simp [z]
    · simp
  · have e := not_not.mp h
    subst v
    rw [extend_zero]
    exact Finset.sum_eq_zero fun i _ => by simp [i.property]

theorem incidence_jumps (x : Row u d → F) :
    ((incidence u d).map (fun z : ℤ => (z : F)))ᵀ *ᵥ x = (jumpsEquiv u d x).val := by
  funext i
  change _ = extend u d x (head u d i) - extend u d x (tail u d i)
  rw [← eval_sum, ← eval_sum]
  simp only [mulVec,dotProduct,transpose_apply,Matrix.map_apply,incidence,Goeritz.incidence,
    of_apply,Int.cast_sub,apply_ite Int.cast,Int.cast_one,Int.cast_zero,sub_mul,Finset.sum_sub_distrib]

theorem basis_iff (s : ι → Bool) :
    Binet.isBase ((incidence u d).map (fun z : ℤ => (z : F))) s ↔
    Trees.isTree (mat u) (Bracket.bit ∘ d) s := by
  unfold Binet.isBase
  simp only [incidence_jumps]
  exact (jumpsEquiv u d).bijective_comp (project (changes u d) (fun i => s i = true))

end Knot.Plane
