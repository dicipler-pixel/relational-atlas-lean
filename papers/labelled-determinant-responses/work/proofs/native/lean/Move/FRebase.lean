module

public import Move.FBijection

@[expose] public section


/-! Change of seam and spacing. A segment is identified across a free gap or
through the seam after the last crossing. A relabelling matches the four ends
of each tagged crossing modulo those identifications in both directions.
It can move the pin. Subtract its new color after pulling back a coloring.
All conditions on the move are purely about incidence. -/

noncomputable section
namespace Knot.Reid
variable {T C : Type} {flip : T → T} {D D' : Net T}

def Blank (D : Net T) (k : ℕ) : Prop := ∃ t, (k,k,t) ∈ D

def Ended (D : Net T) (n : ℕ) : Prop := ∀ k, n ≤ k → Blank D k

inductive Wire (D : Net T) : ℕ → ℕ → Prop
  | gap (k) : Blank D k → Wire D k (k+1)
  | seam (n) : Ended D n → Wire D n 0

def Joined (D : Net T) := Relation.EqvGen (Wire D)

/-- f sends each segment of D' to the same segment in D. -/
structure Align (D D' : Net T) (f : ℕ → ℕ) : Prop where
  bounded : ∃ n, Ended D' n
  wire : ∀ k l, Wire D' k l → Joined D (f k) (f l)
  ports : ∀ o u t, (o,u,t) ∈ D' → o ≠ u → ∃ i j, (i,j,t) ∈ D ∧ i ≠ j ∧
    Joined D (f o) i ∧ Joined D (f (o+1)) (i+1) ∧
    Joined D (f u) j ∧ Joined D (f (u+1)) (j+1)

def Rebase (D D' : Net T) : Prop :=
  ∃ f g, Align D D' f ∧ Align D' D g ∧
    (∀ k, Joined D (f (g k)) k) ∧ (∀ k, Joined D' (g (f k)) k)

def Moves (flip : T → T) := Relation.EqvGen (fun a b => Step flip a b ∨ Rebase a b)

namespace Action

variable (A : Action T C flip)

theorem wire_eq {y : ℕ → C} {z : C} (h : A.Good z D y)
    {k l} (w : Joined D k l) : y k = y l := by
  have step (i) (e : Blank D i) : y i = y (i+1) := by
    obtain ⟨t,v⟩ := e
    exact (h.rows i i t v).1
  unfold Joined at w
  induction w with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh
  | rel i j e =>
    cases e with
    | gap b => exact step i b
    | seam b =>
      obtain ⟨N,g⟩ := h.tail
      have f (m) (le : i ≤ m) : y i = y m := by
        induction m, le using Nat.le_induction with
        | base => rfl
        | succ m le ih => exact ih.trans (step m (b m le))
      exact (f (max i N) (le_max_left ..)).trans ((g _ (le_max_right ..)).trans h.pin.symm)

variable [AddCommGroup C] (hadd : ∀ t b a c, A.act t (b-c) (a-c) = A.act t b a - c)

def pull (f : ℕ → ℕ) (y : ℕ → C) (k : ℕ) := y (f k) - y (f 0)

include hadd in
theorem pull_good {f : ℕ → ℕ} (h : Align D D' f)
    {y : ℕ → C} (p : A.Good 0 D y) : A.Good 0 D' (pull f y) := by
  constructor
  · exact sub_self _
  · obtain ⟨n,u⟩ := h.bounded
    refine ⟨n,fun k a => sub_eq_zero.mpr (A.wire_eq p (h.wire k 0 ?_))⟩
    exact .seam _ (fun l b => u l (a.trans b))
  · intro o u t e
    by_cases ne : o = u
    · subst u
      have z : pull f y o = pull f y (o+1) :=
        congrArg (· - y (f 0)) (A.wire_eq p (h.wire _ _ (.gap o ⟨t,e⟩)))
      exact ⟨z,z.symm.trans (A.idem t _).symm⟩
    obtain ⟨i,j,v,_,a,b,c,d⟩ := h.ports o u t e ne
    obtain ⟨x,r⟩ := p.rows i j t v
    unfold pull
    rw [A.wire_eq p a,A.wire_eq p b,A.wire_eq p c,A.wire_eq p d,hadd,r]
    exact ⟨congrArg (· - y (f 0)) x,rfl⟩

theorem pull_cycle (f g : ℕ → ℕ) (e : ∀ k, Joined D (f (g k)) k)
    {y : ℕ → C} (p : A.Good 0 D y) : pull g (pull f y) = y := by
  funext k
  simp only [pull,A.wire_eq p (e k),A.wire_eq p (e 0),p.pin]
  abel

include hadd in
theorem rebase (h : Rebase D D') : Nonempty (A.Solutions 0 D ≃ A.Solutions 0 D') := by
  obtain ⟨f,g,a,b,e,l⟩ := h
  exact ⟨⟨fun y => ⟨_,A.pull_good hadd a y.property⟩,
    fun y => ⟨_,A.pull_good hadd b y.property⟩,
    fun y => Subtype.ext (A.pull_cycle f g e y.property),
    fun y => Subtype.ext (A.pull_cycle g f l y.property)⟩⟩

include hadd in
theorem all_moves (h : Moves flip D D') : Nonempty (A.Solutions 0 D ≃ A.Solutions 0 D') := by
  unfold Moves at h
  induction h with
  | rel _ _ h => exact h.elim (A.step 0) (A.rebase hadd)
  | refl => exact ⟨.refl _⟩
  | symm _ _ _ h => exact ⟨h.some.symm⟩
  | trans _ _ _ _ _ h g => exact ⟨h.some.trans g.some⟩

end Action
end Knot.Reid
