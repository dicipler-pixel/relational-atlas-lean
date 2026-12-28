module
public import CrossNamesOpen

@[expose] public section
noncomputable section
open Set Metric Topology Filter
namespace Knot.Wall
open Knot.Geometry Knot.Winding Knot.Sheets.Lanes Knot.Stem.Trace

variable (C : ClassicalProjection) (k : C.KnotLift) (r : C.Site)

namespace Names

theorem at_visit {j : ℕ} (hj : j < Fintype.card C.Site * 2) :
    ∃ i, (C.projection.time j : Clock) = U C k i ∨ (C.projection.time j : Clock) = D C k i := by
  obtain ⟨i,e|e⟩ := C.projection.trace.occurs j hj
  · subst j
    refine ⟨i,?_⟩
    unfold U D over under
    cases C.projection.above k i
    · exact .inr (congrArg (fun t : ℝ => (t : Clock)) (C.projection.lookup (i,false)))
    exact .inl (congrArg (fun t : ℝ => (t : Clock)) (C.projection.lookup (i,false)))
  · subst j
    refine ⟨i,?_⟩
    unfold U D over under
    cases C.projection.above k i
    · exact .inl (congrArg (fun t : ℝ => (t : Clock)) (C.projection.lookup (i,true)))
    exact .inr (congrArg (fun t : ℝ => (t : Clock)) (C.projection.lookup (i,true)))

theorem constant_off (a : Clock) (no : ∀ i, a ≠ D C k i) :
    ∀ᶠ b in 𝓝 a, token C k r b = token C k r a := by
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico a
  obtain ⟨j,hj,lo,hi⟩ := exists_window C.projection ht
  rcases lo.eq_or_lt with h|h
  · subst t
    cases j with
    | zero =>
        rw [Projection.lower,ite_eq_left rfl]
        exact zero_stable C k r
    | succ j =>
        have e : C.projection.lower (j+1) = C.projection.time j := by simp [Projection.lower]
        obtain ⟨i,u|u⟩ := at_visit C k hj
        · rw [e,u]
          exact top_stable C k r i
        exact (no i ((congrArg (fun x : ℝ => (x : Clock)) e).trans u)).elim
  have v : t ∈ C.projection.slot j := ⟨h,hi⟩
  apply lift_clock
  filter_upwards [isOpen_Ioo.mem_nhds v] with b hb
  exact (on_slot C k r hj hb).trans (on_slot C k r hj v).symm

theorem choose_label (S : Side C k) (i : C.Site) :
    ∀ᶠ b in 𝓝 (D C k i), b ≠ D C k i →
      token C k r b = if S.sign (U C k i) (foot C k b)
      then symbol C k r (Alex.left C.drawing (C.projection.above k) r i)
      else symbol C k r (Alex.right C.drawing (C.projection.above k) r i) := by
  have p := placed C k i
  have pos := under_bound C k i
  have s := S.transverse _ _ p.equal p.transv
  have order : (C.drawing.turn i ^^ C.projection.above k i) =
      !(orient C (over C k i) (under C k i)) := p.geometry
  refine spread (t:=under C k i) ?_ ?_ ?_
  · exact fun e => (e rfl).elim
  · filter_upwards [under_slot C k i true,s] with h hh q
    intro _
    have v := on_slot C k r pos hh
    simp only [atStep,dir,ite_true,one_mul,atSlot,Wir.arc_after] at v
    rw [v,foot,pt,U,q.1,Alex.left,Alex.right,order]
    cases orient C (over C k i) (under C k i) <;> rfl
  filter_upwards [under_slot C k i false,s] with h hh q
  intro _
  have v := on_slot C k r pos.le hh
  simp only [atStep,dir,Bool.false_eq_true,ite_false,neg_one_mul,← sub_eq_add_neg] at v
  rw [v,foot,pt,U,q.2,Alex.left,Alex.right,order]
  cases orient C (over C k i) (under C k i) <;> rfl

end Names

theorem names (C : ClassicalProjection) (k : C.KnotLift) (S : Side C k) (r : C.Site) :
    Nonempty (Names C k S r) :=
  ⟨⟨Names.token C k r,fun _ hj _ ht => Names.on_slot C k r hj ht,
    Names.constant_off C k r,Names.on_top C k r,Names.choose_label C k r S⟩⟩

end Knot.Wall
