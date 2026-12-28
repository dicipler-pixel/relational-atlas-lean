module

public import Move.FPanel

@[expose] public section


/-! Three local crossing replacements, expressed on ordered pairs of visit
positions. Any strand can run either way, and the exterior is arbitrary.
We establish a bijection for all color types supporting the action laws.
No graph, dimension, determinant or coloring equivalence is part of Step. -/

noncomputable section
namespace Knot.Reid
variable {I T C : Type} {flip : T → T}

def straight (I T : Type) : Panel I T := {q | q.1 = q.2.1}

def curl (t : T) : Panel Unit T := {(((),false),((),true),t)}

def bigon (t : T) (flip : T → T) : Panel Bool T :=
  {((false,false),(true,false),t),((false,true),(true,true),flip t)}

def triangle (t u : T) : Panel (Fin 3) T :=
  {((0,false),(1,false),t),((0,true),(2,false),t),((1,true),(2,true),u)}

def slid (t u : T) : Panel (Fin 3) T :=
  {((0,true),(1,true),t),((0,false),(2,true),t),((1,false),(2,false),u)}

inductive Step (flip : T → T) : Net T → Net T → Prop
  | one (s : Frame Unit) (E : Net T) (t : T) (h : s.Clear E) :
      Step flip (s.splice flip E (straight Unit T)) (s.splice flip E (curl t))
  | two (s : Frame Bool) (E : Net T) (t : T) (h : s.Clear E) :
      Step flip (s.splice flip E (straight Bool T)) (s.splice flip E (bigon t flip))
  | three (s : Frame (Fin 3)) (E : Net T) (t u : T) (h : s.Clear E) :
      Step flip (s.splice flip E (triangle t u)) (s.splice flip E (slid t u))

namespace Action
variable (A : Action T C flip)

def Computes (P : Panel I T) (mid out : (I → C) → I → C) : Prop :=
  ∀ x m z, A.Inside P x m z ↔ m = mid x ∧ z = out x

theorem straight_ok [Nonempty T] : A.Computes (straight I T) id id := by
  obtain ⟨t⟩ := ‹Nonempty T›
  intro x m z
  constructor
  · intro h
    have e : m = x := funext (fun i => (h ((i,false),(i,false),t) rfl).1.symm)
    have f : z = m := funext (fun i => (h ((i,true),(i,true),t) rfl).1.symm)
    exact ⟨e,f.trans e⟩
  · rintro ⟨rfl,rfl⟩ ⟨p,q,u⟩ e
    change p = q at e
    subst q
    simp [At,pre,post,A.idem]

theorem curl_ok (t : T) : A.Computes (curl t) id id := by
  intro x m z
  simp only [Inside,curl,Set.mem_singleton_iff,forall_eq,At,pre,post,Bool.false_eq_true,
    ite_false,ite_true,id_eq]
  constructor
  · rintro ⟨e,f⟩
    exact ⟨funext (fun _ => e.symm),funext (fun _ => f.trans (by rw [←e,A.idem]))⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,(A.idem ..).symm⟩

def bigonMid (t : T) (x : Bool → C) (i : Bool) :=
  if i then A.act t (x false) (x true) else x false

theorem bigon_ok (t : T) : A.Computes (bigon t flip) (A.bigonMid t) id := by
  intro x m z
  simp only [Inside,bigon,Set.forall_mem_insert,Set.forall_mem_singleton,At,pre,post,
    Bool.false_eq_true,ite_false,ite_true,id_eq]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    refine ⟨funext ?_,funext ?_⟩
    · rintro (_|_)
      · exact a.symm
      · exact b
    · rintro (_|_)
      · exact c.symm.trans a.symm
      · rw [d,b,←a,A.undo]
  · rintro ⟨rfl,rfl⟩
    simp [bigonMid,A.undo]

def midLeft (t : T) (x : Fin 3 → C) (i : Fin 3) :=
  if i = 0 then x 0 else A.act t (x 0) (x i)

def midRight (u : T) (x : Fin 3 → C) (i : Fin 3) :=
  if i = 2 then A.act u (x 1) (x 2) else x i

def outputs (t u : T) (x : Fin 3 → C) (i : Fin 3) :=
  if i = 2 then A.act t (x 0) (A.act u (x 1) (x 2)) else A.midLeft t x i

theorem triangle_ok (t u : T) : A.Computes (triangle t u) (A.midLeft t) (A.outputs t u) := by
  intro x m z
  simp only [Inside,triangle,Set.forall_mem_insert,Set.forall_mem_singleton,At,pre,post,
    Bool.false_eq_true,ite_false,ite_true]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩
    refine ⟨funext ?_,funext ?_⟩
    · intro i
      fin_cases i
      · exact a.symm
      · exact b
      · exact d.trans (by rw [←a];rfl)
    · intro i
      fin_cases i
      · exact c.symm.trans a.symm
      · exact e.symm.trans b
      · exact f.trans (by rw [d,←a,b,A.dist];rfl)
  · rintro ⟨rfl,rfl⟩
    simp [midLeft,outputs,A.dist]

theorem slid_ok (t u : T) : A.Computes (slid t u) (A.midRight u) (A.outputs t u) := by
  intro x m z
  simp only [Inside,slid,Set.forall_mem_insert,Set.forall_mem_singleton,At,pre,post,
    Bool.false_eq_true,ite_false,ite_true]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩
    refine ⟨funext ?_,funext ?_⟩
    · intro i
      fin_cases i
      · exact c.symm
      · exact e.symm
      · exact f
    · intro i
      fin_cases i
      · exact a.symm.trans c.symm
      · exact b.trans (by rw [←c,←e];rfl)
      · exact d.trans (by rw [f];rfl)
  · rintro ⟨rfl,rfl⟩
    simp [midLeft,midRight,outputs]

end Action
end Knot.Reid
