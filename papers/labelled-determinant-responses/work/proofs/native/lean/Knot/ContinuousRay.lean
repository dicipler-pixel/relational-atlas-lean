module

public import Knot.Corridor
public import Knot.AxisCut

@[expose] public section


/-! Side points reached by any transverse straight ray from a regular
point, as long as the ray misses the drawing past its initial point. -/
noncomputable section
namespace Knot.Geometry
open Winding Set Filter Topology

def cross (v w : Pt) : ℝ := v.1*w.2 - v.2*w.1
def positive (b : Bool) (v w : Pt) : Prop := 0 < if b then cross v w else -cross v w
def Ray (f : ℝ → Pt) (p z : Pt) : Prop :=
  ∀ r ∈ Ioc (0:ℝ) 1, Clear f (p + r • (z - p)) 0 1
def slice (f D : ℝ → Pt) (b : Bool) (t : ℝ) : Set Pt :=
  {z | positive b (D t) (z - f t) ∧ Ray f (f t) z}

def Secant (f : ℝ → Pt) (t : ℝ) (v : Pt) : Prop :=
  ∃ S : ℝ × ℝ → Pt, ContinuousAt S (t,t) ∧ S (t,t) = v ∧
    ∀ x y : ℝ, f y - f x = (y - x) • S (x,y)

end Knot.Geometry
