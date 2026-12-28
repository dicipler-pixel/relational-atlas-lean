module
public import CrossRails

@[expose] public section
noncomputable section
open Set Metric Topology Filter unitInterval FundamentalGroup
namespace Knot.Sheets.Lanes
open Knot.Geometry Knot.Winding

section
variable {X : Type} [TopologicalSpace X] {x y z w : X}
theorem whisker (P : Q x y) (a b : Q y z) (c : Q z w) :
    circuit (.refl x) ((P.trans a).trans c) ((P.trans b).trans c) = circuit P a b := by
  rw [cancel_tail]
  have flip : (P.trans b).symm = b.symm.trans P.symm := by
    obtain ⟨e,rfl⟩ := Path.Homotopic.Quotient.mk_surjective P
    obtain ⟨f,rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
    exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm e f)
  unfold circuit
  apply congrArg fromPath
  rw [Path.Homotopic.Quotient.refl_trans,flip,Path.Homotopic.Quotient.trans_assoc]
  have f : (Path.Homotopic.Quotient.refl x).symm = .refl x := by
    rfl
  rw [f,Path.Homotopic.Quotient.trans_refl]
end

variable {C : ClassicalProjection} {k : C.KnotLift}
namespace Rails.Local
variable {T : Rails C k} {a b h : ℝ} (D : T.Local a b)

def fromTop : Path T.start D.S.hi.center where
  toFun r := ⟨_,(T.safe (mix r 0 (C.f a))).1⟩
  continuous_toFun := by unfold mix; fun_prop
  source' := by apply Subtype.ext; simp [start,mix]
  target' := by apply Subtype.ext; simp [Layer.center,mix,D.top]

def toBottom : Path D.S.lo.center T.finish where
  toFun r := ⟨_,(T.safe (mix r (C.f a) 0)).2⟩
  continuous_toFun := by unfold mix; fun_prop
  source' := by apply Subtype.ext; simp [Layer.center,mix,D.bot]
  target' := by apply Subtype.ext; simp [finish,mix]

theorem connect (d : Square D.S h) (u v : Bool) :
    Path.Homotopic.Quotient.mk (T.pass (d.clear u v)) =
      ((Path.Homotopic.Quotient.mk D.fromTop).trans (d.descent u v)).trans (.mk D.toBottom) := by
  unfold Square.descent
  rw [← Path.Homotopic.Quotient.mk_trans,← Path.Homotopic.Quotient.mk_trans]
  have h₁ : Within (Pull (corner C a b h u v)) D.fromTop := fun _ _ => (T.safe _).1
  have h₂ : Within (Pull (corner C a b h u v)) D.toBottom := fun _ _ => (T.safe _).2
  apply pull_unique (d.clear u v) _ _ _ _ (fun _ => (T.safe _).1) (fun _ => (T.safe _).2)
  · unfold pass
    exact pull_walk (d.clear u v) _
  exact (h₁.join ((pull_walk (d.clear u v) _).join (pull_walk (d.clear u v) _))).join h₂

end Rails.Local
end Knot.Sheets.Lanes
