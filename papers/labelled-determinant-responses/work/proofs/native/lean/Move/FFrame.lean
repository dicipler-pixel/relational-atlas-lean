module

public import Knot.WirArcs

@[expose] public section


/-! A decorated single-traversal diagram has a row (o,u,t) for each crossing,
where o is its overpass and u its underpass. Every unused visit k contributes
(k,k,t) for all tags. Such rows are precisely identity wires by idempotence.
The colors before and after visit k are indexed by k and k+1. -/

namespace Knot.Reid
open Conway

abbrev Net (T : Type) := Set (ℕ × ℕ × T)

structure Action (T C : Type) (flip : T → T) where
  act : T → C → C → C
  undo : ∀ t b a, act (flip t) b (act t b a) = a
  undo' : ∀ t b a, act t b (act (flip t) b a) = a
  idem : ∀ t a, act t a a = a
  dist : ∀ t u c b a, act u (act t c b) (act t c a) = act t c (act u b a)

variable {T C ι : Type} {flip : T → T}

def code (p : Visits ι) (v : ι → Bool) (tag : ι → T) : Net T :=
  {q | (∃ i, q = (Wir.over p v i,Wir.under p v i,tag i)) ∨
    (q.1 = q.2.1 ∧ Arcs.Gap p q.1)}

namespace Action
variable (A : Action T C flip) (z : C) (D : Net T) (y : ℕ → C)

structure Good : Prop where
  pin : y 0 = z
  tail : ∃ N, ∀ k, N ≤ k → y k = z
  rows : ∀ o u t, (o,u,t) ∈ D → y o = y (o+1) ∧ y (u+1) = A.act t (y o) (y u)

abbrev Solutions := {x : ℕ → C // A.Good z D x}

theorem tail_iff [Fintype ι] (p : Visits ι) (h : y 0 = z)
    (g : ∀ k, Arcs.Gap p k → y k = y (k+1)) :
    (∃ N, ∀ k, N ≤ k → y k = z) ↔ (∀ k, Arcs.Past p k → y k = y 0) := by
  constructor
  · rintro ⟨N,u⟩ k pk
    have e (l : ℕ) (le : k ≤ l) : y k = y l := by
      induction l, le using Nat.le_induction with
      | base => rfl
      | succ l le ih =>
        exact ih.trans (g l fun i =>
          ⟨((p.ordered i).trans ((pk i).trans_le le)).ne,((pk i).trans_le le).ne⟩)
    exact (e (max k N) (le_max_left ..)).trans ((u _ (le_max_right ..)).trans h.symm)
  · intro f
    refine ⟨Finset.univ.sup p.right + 1,fun k hle => (f k ?_).trans h⟩
    intro i
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f:=p.right) (Finset.mem_univ i))) hle

theorem good_code_iff [Nonempty T] [Fintype ι] (p : Visits ι) (v : ι → Bool) (tag : ι → T) :
    A.Good z (code p v tag) y ↔ y 0 = z ∧ Wir.Along p v y ∧
      ∀ i, y (Wir.under p v i + 1) = A.act (tag i) (y (Wir.over p v i)) (y (Wir.under p v i)) := by
  constructor
  · intro w
    obtain ⟨t⟩ := ‹Nonempty T›
    have gap (k) (g : Arcs.Gap p k) := (w.rows k k t (.inr ⟨rfl,g⟩)).1
    have cr (i) := w.rows _ _ (tag i) (.inl ⟨i,rfl⟩)
    exact ⟨w.pin,⟨gap,(tail_iff z y p w.pin gap).mp w.tail,fun i => (cr i).1⟩,fun i => (cr i).2⟩
  · rintro ⟨h,w,u⟩
    refine ⟨h,(tail_iff z y p h w.gap).mpr w.close,?_⟩
    rintro o a t (⟨i,e⟩|⟨e,g⟩)
    · change (o,a,t) = _ at e
      cases e
      exact ⟨w.same _,u _⟩
    · change o = a at e
      subst a
      exact ⟨w.gap _ g,(w.gap _ g).symm.trans (A.idem _ _).symm⟩

end Action
end Knot.Reid
