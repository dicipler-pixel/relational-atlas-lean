module

public import Knot.World

@[expose] public section


/-! The resolved overpass word gives the same determinant table in
every spherical rotation with those visits, including disconnected
interlacement graphs. There is no lossless recovery of the word itself. -/
noncomputable section
namespace Knot.Drawing
open Count Response

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem same_word (g f : Drawing ι) (visits : g.visits = f.visits) (v : ι → Bool) :
    g.table v = f.table v := by
  have e : g.A = f.A := congrArg Arcs.mat visits
  have h : Cut.Completion g.A f.p := by rw [e]; exact f.completion
  have a := (RotationCount.shift _ _ _ g.completion).mp h
  have hx := LinearMap.mem_ker.mp a
  rw [g.table_eq,f.table_eq]
  have hy := f.presented (f.signs v)
  rw [← e] at hy
  apply Bracket.table_eq (g.presented (g.signs v)) hy
  intro i j hij
  have q : g.A i j = 1 := of_decide_eq_true hij
  have k : g.A i j * ((f.p i - g.p i) - (f.p j - g.p j)) = 0 :=
    congrFun (congrFun hx i) j
  rw [q,one_mul,sub_eq_zero] at k
  have rule (t : ι) :
      (sign (g.signs v) t ^^ sign (f.signs v) t) = decide (f.p t - g.p t = 1) := by
    simp only [sign,signs,p,Function.comp_apply,smooth,Split.diag,shade,Regions.color,visits]
    exact (show ∀ (a b c : Bool) (u : F),
      (decide (Bracket.bit (a ^^ c) = 1) ^^ decide (Bracket.bit (b ^^ c) = 1)) =
      decide (Bracket.bit (decide (u + Bracket.bit b ≠ 0)) -
        Bracket.bit (decide (u + Bracket.bit a ≠ 0)) = 1) by decide)
        (g.turn t) (f.turn t) (v t) (Regions.shade f.visits (f.visits.left t))
  simp only [rule,k]

/- An uncolored visit word is realizable precisely when it admits a
two-color diagonal. Each block gives one binary rotation choice. -/
omit [DecidableEq ι] in
theorem rotations (g : Drawing ι) :
    Nat.card {o : ι → Bool // Regions.faces g.visits o = Fintype.card ι + 2} =
      2 ^ Nat.card (Components.Component g.A) :=
  RotationCount.count g.visits g.turn g.sphere

end Knot.Drawing
