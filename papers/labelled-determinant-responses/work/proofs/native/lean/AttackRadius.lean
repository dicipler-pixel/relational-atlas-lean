module
public import AttackStems
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section
noncomputable section
namespace Knot.Stem
open unitInterval Set FundamentalGroup

section Family
variable {R Y : Type} [TopologicalSpace R] [TopologicalSpace Y]
variable (F : C(R × I, Y)) (cl : ∀ r, F (r,0) = F (r,1))

def start : C(R,Y) := ⟨fun r => F (r,0),by fun_prop⟩

def family : (start F).Homotopy (start F) where
  toFun z := F (z.2,z.1)
  continuous_toFun := by fun_prop
  map_zero_left _ := rfl
  map_one_left r := (cl r).symm

def circle (r : R) : Path (start F r) (start F r) := (family F cl).evalAt r

theorem circle_val (r : R) (t : I) : circle F cl r t = F (r,t) := rfl

def follow {r s : R} (q : Path r s) : Path (start F r) (start F s) :=
  q.map (map_continuous (start F))

theorem along {r s : R} {x : Y} (p : Path x (start F r)) (q : Path r s) :
    based (p.trans (follow F q)) (circle F cl s) = based p (circle F cl r) := by
  have b : Path.Homotopic.Quotient.mk ((follow F q).trans (circle F cl s)) =
      .mk ((circle F cl r).trans (follow F q)) :=
    Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt (family F cl) q)
  simp only [Path.Homotopic.Quotient.mk_trans] at b
  unfold based
  apply congrArg fromPath
  rw [Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc _ (Path.Homotopic.Quotient.mk (circle F cl s)),
    b,Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (follow F q)),
    Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]
end Family

open Knot.Geometry Knot.Winding Knot.Sheets

/-- Concrete local circles in the actual complement, with one common basepoint.
Use one initial stem plus radial continuation. The radius in the transverse
disk disappears from the based group element. -/
theorem coherent (C : ClassicalProjection) (k : C.KnotLift)
    (x : missing C k) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ (n : Pt) (ε : ℝ), 0 < cross (deriv C.f t) n ∧ 0 < ε ∧
      ∃ (F : C((Ioo (0:ℝ) ε) × I,missing C k))
        (cl : ∀ r, F (r,0) = F (r,1)) (p : ∀ r, Path x (start F r))
        (g : FundamentalGroup (missing C k) x),
        (∀ r s, (circle F cl r s).val = plane C k t n (circlePoint r.val s.val)) ∧
        ∀ r, based (p r) (circle F cl r) = g := by
  obtain ⟨n,ε,a,b,F,cl,h⟩ := annulus C k t ht
  let r : Ioo (0:ℝ) ε := ⟨ε/2,half_pos b,half_lt_self b⟩
  let := complement_paths C k
  let p := PathConnectedSpace.somePath x (start F r)
  let : PathConnectedSpace (Ioo (0:ℝ) ε) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (0:ℝ) ε).isPathConnected (nonempty_Ioo.mpr b))
  let q := PathConnectedSpace.somePath r
  exact ⟨n,ε,a,b,F,cl,fun s => p.trans (follow F (q s)),based p (circle F cl r),h,
    fun s => along F cl p (q s)⟩

end Knot.Stem
