module

public import Knot.Dehn
public import Mathlib.GroupTheory.Index

@[expose] public section


/-!
# The reduced incidence map is onto over every commutative ring

Follow the original traversal from its pinned vertex. The step at the
first visit is a column, and the step at the second visit is that column
or its negative. Thus all coordinate vectors are in the image, even with
gaps, loops and parallel edges. No field or topological premise is used.
-/
noncomputable section
namespace Knot.Index
open Matrix Plane Arcs Conway Dehn
open scoped Plane
variable {ι : Type} (p : Visits ι) (d : ι → Bool) (R : Type) [CommRing R]

def point (c : Component p d) : Pot p d R :=
  fun j => if j.val = c then 1 else 0

def edgeMap := (incidence p d).map (fun z : ℤ => (z : R))

theorem step_col (i : ι) :
    point p d R (vertex p d (p.left i + 1)) - point p d R (vertex p d (p.left i)) =
    (edgeMap p d R).col i := by
  funext j
  simp [point,edgeMap,incidence,Goeritz.incidence,Plane.head,Plane.tail,Matrix.col]
  split_ifs <;> simp_all

theorem same_vertex {k l} (h : Arcs.Link p d k l) : vertex p d k = vertex p d l :=
  Quotient.sound (Relation.EqvGen.rel _ _ h)

variable [Fintype ι]

theorem step_range (k : ℕ) :
    point p d R (vertex p d (k+1)) - point p d R (vertex p d k)
      ∈ (edgeMap p d R).mulVecLin.range := by
  classical
  have col (i : ι) : (edgeMap p d R).col i ∈ (edgeMap p d R).mulVecLin.range :=
    ⟨Pi.single i 1,mulVec_single_one _ _⟩
  rcases visit_or_gap p k with h|⟨i,rfl|rfl⟩
  · rw [← same_vertex p d (.gap k h),sub_self]
    exact Submodule.zero_mem _
  · rw [step_col]
    exact col i
  · have h := same_vertex p d (.first i)
    have j := same_vertex p d (.second i)
    cases z : d i <;> simp [z] at h j
    · rw [← h,← j,← neg_sub,step_col]
      exact Submodule.neg_mem _ (col i)
    · rw [← h,← j,step_col]
      exact col i

theorem point_range (c : Component p d) :
    point p d R c ∈ (edgeMap p d R).mulVecLin.range := by
  refine Quotient.inductionOn c (fun k => ?_)
  change point p d R (vertex p d k) ∈ _
  induction k with
  | zero =>
    have e : point p d R (vertex p d 0) = 0 := by
      funext j
      simp [point,j.property]
    rw [e]
    exact Submodule.zero_mem _
  | succ k ih =>
    have e := Submodule.add_mem _ (step_range p d R k) ih
    rwa [sub_add_cancel] at e

theorem edge_surjective : Function.Surjective (edgeMap p d R).mulVec := by
  intro x
  change x ∈ (edgeMap p d R).mulVecLin.range
  have h : ∑ i : Row p d, x i • point p d R i.val = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [point]
    · intro i _ h
      have ne : j.val ≠ i.val := fun e => h (Subtype.ext e.symm)
      simp [point,ne]
    · simp
  rw [← h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (point_range p d R _)

theorem kernel_size :
    Nat.card {y : ι → R // ((Plane.incidence p d).map (fun z : ℤ => (z : R))) *ᵥ y = 0} *
      Nat.card (Dehn.Pot p d R) = Nat.card (ι → R) :=
  AddSubgroup.card_ker_mul_card_of_surjective
    (f := (edgeMap p d R).mulVecLin.toAddMonoidHom) (edge_surjective p d R)

end Knot.Index
