module

public import Move.Weighted
public import Move.Order
public import Move.CCharacters

@[expose] public section


/-! Convert between reduced matrices, pinned generators of the Alexander
module and pinned diagrams. Coefficients are added for coincident arcs. -/
noncomputable section
namespace Knot.Palette
open Wir Matrix Polynomial Reid
variable {R : Type} [CommRing R] (T : Rˣ)
variable {ι : Type} [Fintype ι] (g : Drawing ι) (v : ι → Bool) (r c : ι)
def net : Net Bool := code g.visits v (fun i => g.turn i ^^ v i)

abbrev Paint := (action T).Solutions 0 (net g v)

theorem paint_iff (y : ℕ → R) :
    (action T).Good 0 (net g v) y ↔
      y 0 = 0 ∧ Along g.visits v y ∧ ∀ i, row T g v y i := by
  unfold net row
  simp only [Action.good_code_iff,law_iff]

theorem translate (b a d k : R) (t : Bool) :
    law T t (b-k) (a-k) (d-k) ↔ law T t b a d := by
  have e (x : R) : T.val * (x-k) + (1-T.val)*(b-k) = T.val*x + (1-T.val)*b - k := by ring
  cases t <;> simp only [law,ite_true,Bool.false_eq_true,ite_false,e,sub_left_inj]

theorem all_arcs (x : ι → R) :
    (∀ i, row T g v (fun k => x (arc g.visits v r k)) i) ↔
      ∀ i, T.val * x (if (g.turn i ^^ v i) then incoming g.visits v r i else i) +
      (1-T.val)*x (upper g.visits v r i) =
      x (if (g.turn i ^^ v i) then i else incoming g.visits v r i) := by
  apply forall_congr'
  intro i
  simp only [row,law,incoming,upper,arc_after,apply_ite x]

def draw (x : Alex.Solutions g v r c T) : Paint T g v := by
  let f k := x.val (arc g.visits v r k)
  have a : Along g.visits v f := along_arc _ _ _ _
  refine ⟨fun k => f k - f 0,(paint_iff T g v _).mpr ⟨sub_self _,⟨?_,?_,?_⟩,?_⟩⟩
  · intro k h; rw [a.gap k h]
  · intro k h; rw [a.close k h]
  · intro i; rw [a.same i]
  · intro i
    exact (translate T _ _ _ _ _).mpr ((all_arcs T g v r x.val).mpr x.property.2 i)

def label (y : Paint T g v) : Alex.Solutions g v r c T := by
  have a := ((paint_iff T g v y.val).mp y.property).2.1
  have b := ((paint_iff T g v y.val).mp y.property).2.2
  refine ⟨fun i => y.val (under g.visits v i+1) - y.val (under g.visits v c+1),
    sub_self _,(all_arcs T g v r (fun i => y.val (under g.visits v i+1) - y.val (under g.visits v c+1))).mp ?_⟩
  intro i
  simp only [row,along_recover _ _ _ a]
  exact (translate T _ _ _ _ _).mpr (b i)

def colored : Alex.Solutions g v r c T ≃ Paint T g v where
  toFun := draw T g v r c
  invFun := label T g v r c
  left_inv x := by
    apply Subtype.ext
    funext i
    simp only [label,draw,arc_after,x.property.1]
    abel
  right_inv y := by
    apply Subtype.ext
    funext k
    obtain ⟨z,a,_⟩ := (paint_iff T g v y.val).mp y.property
    simp only [draw,label,along_recover _ _ _ a,z]
    abel

variable [DecidableEq ι]

def applied := (eval₂RingHom (Int.castRingHom R) T.val).mapMatrix (alexanderMatrix v r c g)

theorem mul (x : Key r → R) (i : Key r) :
    (applied T g v r c *ᵥ x) i =
      T.val * extend r c x (if g.turn i.val ^^ v i.val then incoming g.visits v r i.val else i.val) +
      (1-T.val)*extend r c x (upper g.visits v r i.val) -
      extend r c x (if g.turn i.val ^^ v i.val then i.val else incoming g.visits v r i.val) := by
  simp only [applied,mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,
    alexanderMatrix,of_apply,alexanderRow,eval₂_sub,eval₂_add,eval₂_mul,eval₂_one,
    coe_eval₂RingHom,eval₂_X,eval₂_C,Int.coe_castRingHom,
    sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,project]

theorem equations (x : Key r → R) :
    applied T g v r c *ᵥ x = 0 ↔
     ∀ i, row T g v (fun k => extend r c x (arc g.visits v r k)) i := by
  rw [funext_iff]
  simp only [mul,Pi.zero_apply,sub_eq_zero]
  constructor
  · intro h
    refine restore T g v r (along_arc _ _ _ _) ?_
    intro i hi
    simpa only [row,law,arc_after,upper,incoming,apply_ite (extend r c x)] using h ⟨i,hi⟩
  · intro h i
    exact (all_arcs T g v r _).mp h i.val

abbrev Ker := {x : Key r → R // applied T g v r c *ᵥ x = 0}

def generators : Ker T g v r c ≃ Alex.Solutions g v r c T where
  toFun x := ⟨extend r c x.val,extend_zero _ _ _,
    (all_arcs T g v r _).mp ((equations T g v r c _).mp x.property)⟩
  invFun y := by
    refine ⟨fun i => y.val (column r c i),(equations T g v r c _).mpr ?_⟩
    have h : extend r c (fun i => y.val (column r c i)) = y.val := by
      funext i
      by_cases u : i = c
      · rw [u,extend_zero,y.property.1]
      have l : Equiv.swap r c i ≠ r := by simpa [Equiv.swap_apply_eq_iff] using u
      simp [extend,column,l]
    rw [h]
    exact (all_arcs T g v r _).mpr y.property.2
  left_inv x := Subtype.ext (funext fun i => extend_column _ _ _ _)
  right_inv y := by
    apply Subtype.ext
    funext i
    by_cases u : i = c
    · rw [u]; exact (extend_zero r c _).trans y.property.1.symm
    have l : Equiv.swap r c i ≠ r := by simpa [Equiv.swap_apply_eq_iff] using u
    simp [extend,column,l]

theorem count (m : ℕ) (t : ℤ) (w : (ZMod m)ˣ) (h : w.val = (t : ZMod m)) :
    Index.count (Cyclic.specialize (alexanderMatrix v r c g) t) m =
      Nat.card (Paint w g v) := by
  have e : (Cyclic.specialize (alexanderMatrix v r c g) t).map
      (fun z : ℤ => (z : ZMod m)) = applied w g v r c := by
    ext i j
    simp only [Cyclic.specialize,applied,RingHom.mapMatrix_apply,Matrix.map_apply,
      coe_evalRingHom,coe_eval₂RingHom,h]
    exact (eval₂_at_apply (Int.castRingHom (ZMod m)) t).symm
  unfold Index.count
  rw [e]
  exact Nat.card_congr ((generators w g v r c).trans (colored w g v r c))
end Knot.Palette
