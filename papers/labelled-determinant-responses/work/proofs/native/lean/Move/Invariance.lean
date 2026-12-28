module

public import Move.Matrices
public import Move.FRebase
public import Knot.TotalTable

@[expose] public section


/-! Alexander order from test cardinalities. The existence of a square
matrix whose kernel sizes realize the given counts is a certificate,
not a choice of a particular knot or diagram. Any two certificates give
the same polynomial up to sign and powers of X. -/
noncomputable section
namespace Knot.Cyclic
open Polynomial Matrix

abbrev Profile := (m : ℕ) → (ZMod m)ˣ → ℕ

def Represents (F : Profile) (P : ℤ[X]) : Prop :=
  P ≠ 0 ∧ ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (A : Matrix I I ℤ[X]),
    A.det = P ∧ ∀ (m : ℕ) [NeZero m] (t : ℤ) (w : (ZMod m)ˣ),
      w.val = (t : ZMod m) → Index.count (specialize A t) m = F m w

theorem unique {F : Profile} {P Q : ℤ[X]} (p : Represents F P) (q : Represents F Q) :
    Same P Q := by
  obtain ⟨hp,I,fi,di,A,rfl,h⟩ := p
  obtain ⟨hq,J,fj,dj,B,rfl,k⟩ := q
  apply recover A B hp hq
  intro m zm t ht
  obtain ⟨w,hw⟩ := ht
  exact (h m t w hw).trans (k m t w hw).symm

theorem trivial_profile (F : Profile) (h : ∀ m [NeZero m] (w : (ZMod m)ˣ), F m w = 1) :
    Represents F 1 := by
  refine ⟨one_ne_zero,Fin 0,inferInstance,inferInstance,1,det_one,?_⟩
  intro m zm t w _
  rw [h]
  let A := specialize (1 : Matrix (Fin 0) (Fin 0) ℤ[X]) t
  exact Index.count_eq A m (by simp [A,specialize]) |>.trans (by simp [A,specialize])
end Knot.Cyclic

namespace Knot.Palette
open Polynomial Reid Wir Cyclic
variable {ι κ : Type} [Fintype ι] [Fintype κ] (g : Drawing ι) (v : ι → Bool)

def profile : Profile := fun _ T => Nat.card (Paint T g v)
variable [DecidableEq ι]

theorem nonzero (r c : ι) : alexander g v r c ≠ 0 := by
  intro h
  have z := (Dehn.three g v r c).2
  rw [h,eval_zero,Int.natAbs_zero] at z
  have e := Int.natAbs_eq_zero.mp z
  have u := g.odd v
  simp [e] at u

def Representative (p : ℤ[X]) : Prop :=
  (IsEmpty ι ∧ p = 1) ∨ ∃ r c : ι, p = alexander g v r c

omit [DecidableEq ι] in
theorem empty_paint [IsEmpty ι] {R : Type} [CommRing R] (T : Rˣ) :
    Nat.card (Paint T g v) = 1 := by
  have h (y : Paint T g v) (k : ℕ) : y.val k = 0 := by
    obtain ⟨z,a,_⟩ := (paint_iff T g v y.val).mp y.property
    exact (a.close k (fun i => isEmptyElim i)).trans z
  let _ : Subsingleton (Paint T g v) :=
    ⟨fun y z => Subtype.ext (funext fun k => (h y k).trans (h z k).symm)⟩
  let _ : Nonempty (Paint T g v) :=
    ⟨⟨0,(paint_iff T g v _).mpr ⟨rfl,⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩,
      fun i => isEmptyElim i⟩⟩⟩
  exact Nat.card_unique

theorem realize {p : ℤ[X]} (h : Representative g v p) : Represents (profile g v) p := by
  rcases h with ⟨em,rfl⟩|⟨r,c,rfl⟩
  · exact trivial_profile _ (fun _ _ T => empty_paint g v T)
  · exact ⟨nonzero g v r c,Key r,inferInstance,inferInstance,alexanderMatrix v r c g,
      rfl,fun m _ t w e => count g v r c m t w e⟩

theorem exists_rep : ∃ p, Representative g v p := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1,.inl ⟨h,rfl⟩⟩
  | inr h => exact ⟨_,.inr ⟨h.some,h.some,rfl⟩⟩

theorem cofactors (r c a b : ι) :
    Same (alexander g v r c) (alexander g v a b) :=
  Cyclic.unique (realize g v (.inr ⟨r,c,rfl⟩)) (realize g v (.inr ⟨a,b,rfl⟩))

omit [DecidableEq ι] in
theorem subtract {R : Type} [CommRing R] (T : Rˣ) (t : Bool) (b a c : R) :
    (action T).act t (b-c) (a-c) = (action T).act t b a - c := by
  change op T _ _ _ = op T _ _ _ - c
  unfold op
  ring

variable (f : Drawing κ) (w : κ → Bool)
omit [DecidableEq ι] in
theorem profile_moves (h : Moves Bool.not (net g v) (net f w)) :
    profile g v = profile f w := by
  funext m T
  exact Nat.card_congr ((action T).all_moves (subtract T) h).some

variable [DecidableEq κ]

/-- R1, R2, R3, changes of seam and spacing, in either direction.
Also covers a zero-crossing endpoint with polynomial 1. -/
theorem reidemeister (h : Moves Bool.not (net g v) (net f w))
    {p q : ℤ[X]} (a : Representative g v p) (b : Representative f w q) : Same p q := by
  have k := realize g v a
  rw [profile_moves g v f w h] at k
  exact Cyclic.unique k (realize f w b)

theorem polynomial (h : Moves Bool.not (net g v) (net f w))
    (r c : ι) (a b : κ) : Same (alexander g v r c) (alexander f w a b) :=
  reidemeister g v f w h (.inr ⟨r,c,rfl⟩) (.inr ⟨a,b,rfl⟩)

end Knot.Palette
