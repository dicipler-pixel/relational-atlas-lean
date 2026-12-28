module

public import Knot.Transfer
public import Knot.Normalize
public import Knot.PlaneBasis
public import Knot.Evaluation

@[expose] public section


/-! Derivation of both interface laws from a plane binary matrix.
No skein, mixed-difference or graph-evaluation premise is supplied. -/
noncomputable section
namespace Knot.TreeLaw
open Matrix Count Cut Trees Response
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → ι → F} {p : ι → F}

def D (A : ι → ι → F) (p x : ι → F) := (total (isTree A p) (weight p x)).natAbs

theorem square (hs : ∀ i j, A i j = A j i) (he : Plane.Euler A p) (x : ι → F) :
    ((D A p x : ℕ) : ℤ)^2 = Bracket.squared (graph A) (sign x) := by
  rw [Plane.squared_eq hs he,D,Int.natCast_natAbs,sq_abs]

theorem mirror (hs : ∀ i j, A i j = A j i) (he : Plane.Euler A p)
    (x : ι → F) (s : Finset ι) : full (D A p) x sᶜ = full (D A p) x s := by
  let u := x + Readings.mask sᶜ
  let v := x + Readings.mask s
  have flip (i : ι) : (sign u i ^^ sign v i) = true := by
    by_cases e : i ∈ s <;> simp [u,v,sign,Readings.mask,e]
    · exact (show ∀ a : F, ¬(a=1 ↔ a=0) by decide) _
    · exact (show ∀ a : F, ¬(a=0 ↔ a=1) by decide) _
  have h : Bracket.Blockwise (graph A) (fun i => sign u i ^^ sign v i) :=
    fun i j _ => (flip i).trans (flip j).symm
  have q := (square hs he u).trans ((Bracket.squared_invariant h).trans (square hs he v).symm)
  change D A p u = D A p v
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with k|k <;> omega

omit [Fintype ι] in
theorem ins (p x : ι → F) (s : Finset ι) (i : ι) (h : i ∉ s) :
    weight p (x + Readings.mask (insert i s)) = Trees.flip (weight p (x + Readings.mask s)) i := by
  funext k
  by_cases e : k = i
  · subst k
    simp only [weight, Pi.add_apply, Readings.mask, Finset.mem_insert, true_or, h,
      ite_false, ite_true,add_zero,Trees.flip]
    exact (show ∀ a b : F, (if a = b+1 then (1:ℤ) else -1) =
      -(if a=b then 1 else -1) by decide) _ _
  · by_cases hq : k ∈ s <;> simp [weight,Readings.mask,Trees.flip,e,hq]

set_option maxHeartbeats 320000 in
theorem mixed (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (he : Plane.Euler A p)
    (x : ι → F) (s : Finset ι) (i j : ι) (ne : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    Bracket.code (full (D A p) x (insert i s)) + Bracket.code (full (D A p) x (insert j s)) -
      Bracket.code (full (D A p) x s) - Bracket.code (full (D A p) x (insert i (insert j s))) =
    Pairs.coeff (graph A) (sign x) i j := by
  obtain ⟨B,hu,proj,hb⟩ := Plane.exists_basis hs hz he
  have bases : isTree A p = Binet.isBase B := funext fun t => propext (hb t).symm
  let y := x + Readings.mask s
  let w := weight p y
  have h₀ : red (Transfer.response B w : Four) = 1 := by
    rw [Transfer.evaluation]
    exact Transfer.odd B p y hu
  have h₁ (k : ι) : red (Transfer.response B (dropAt w k) : Four) = p k :=
    Transfer.avoid B p y hu k (by simp [proj])
  have h₂ := Transfer.product B p y hu i j ne (A i j) (by simp [proj,ne])
  have law := Normalize.mixed (Transfer.response B w) (Transfer.response B (dropAt w i))
    (Transfer.response B (dropAt w j)) (Transfer.response B (dropAt (dropAt w i) j))
    (p i) (p j) h₀ (h₁ i) (h₁ j)
  have last : (if p i = p j then (1:Four) else -1) *
      (Transfer.mod4 w i * Transfer.mod4 w j * lift (A i j)) =
      Pairs.coeff (graph A) (sign x) i j := by
    have lemma1 : ∀ a b c d e : F,
      (if a=b then (1:Four) else -1) *
      ((if a=c then (1:Four) else -1) * (if b=d then (1:Four) else -1) * lift e)
      = Pairs.weight (decide (e=1)) (decide (c=1)) (decide (d=1)) := by decide
    simp only [Transfer.mod4,w,weight,y,Pi.add_apply,Readings.mask,hi,hj,
      ite_false,add_zero,Int.cast_ite,Int.cast_neg,Int.cast_one]
    exact lemma1 (p i) (p j) (x i) (x j) (A i j)
  have q : i ∉ insert j s := by simp [ne,hi]
  have productLaw := law.trans ((congrArg (fun t : Four => (if p i = p j then 1 else -1)*t)
    h₂).trans last)
  have comm (u : ι → ℤ) : Trees.flip (Trees.flip u j) i = Trees.flip (Trees.flip u i) j := by
    funext k
    by_cases e : k = i <;> by_cases f : k = j <;> simp [Trees.flip,e,f] <;> grind
  unfold full D
  rw [bases,ins p x s i hi,ins p x s j hj,ins p x _ i q,ins p x s j hj,comm,
    Trees.twice,Trees.single,Trees.single]
  exact productLaw

theorem presented (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (he : Plane.Euler A p) :
    Presented A (D A p) := by
  intro x
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i; simp [graph,hz]
  · intro s; exact congrArg Bracket.code (mirror hs he x s)
  · exact mixed hs hz he x
  · intro s
    rw [Evaluation.switched_sign]
    exact square hs he _

theorem odd (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0) (he : Plane.Euler A p)
    (x : ι → F) : red (total (isTree A p) (weight p x) : Four) = 1 := by
  obtain ⟨B,hu,_,hb⟩ := Plane.exists_basis hs hz he
  have bases : isTree A p = Binet.isBase B := funext fun t => propext (hb t).symm
  rw [bases]
  change red (Transfer.response B (weight p x) : Four) = 1
  rw [Transfer.evaluation]
  exact Transfer.odd B p x hu

end Knot.TreeLaw
