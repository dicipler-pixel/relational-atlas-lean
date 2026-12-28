module

public import Knot.TreeLaw
public import Knot.FaceSplit
public import Knot.PlaneGram
public import Knot.PlaneLoop
public import Knot.Overpass
public import Knot.Realize
public import Knot.Reverse

@[expose] public section


/-!
# Input at the level of a one-component diagram on the sphere

The only planarity condition counts the faces obtained from the four local
corner identifications. The overpass choices are a separate vector. The
determinant here is the absolute reduced Goeritz determinant. No adjacency
matrix, checkerboard shading, completion, tree polynomial, bracket formula
or response law appears in the input type.
-/
noncomputable section
namespace Knot
open Count Conway Response
open scoped Plane Matrix

structure Drawing (ι : Type) [Fintype ι] where
  visits : Visits ι
  turn : ι → Bool
  sphere : Regions.faces visits turn = Fintype.card ι + 2

namespace Drawing
variable {ι : Type} [Fintype ι] (g : Drawing ι)

/-- v i says whether the first visit at i goes over. -/
def signs (v : ι → Bool) (i : ι) : F := Bracket.bit (g.turn i ^^ v i)

def over (x : ι → F) (i : ι) := g.turn i ^^ decide (x i = 1)

theorem over_signs (v : ι → Bool) : g.over (g.signs v) = v := by
  funext i
  exact (show ∀ a b : Bool, (a ^^ decide (Bracket.bit (a ^^ b) = 1)) = b by decide) _ _

theorem signs_over (x : ι → F) : g.signs (g.over x) = x := by
  funext i
  exact (show ∀ a : Bool, ∀ b : F, Bracket.bit (a ^^ (a ^^ decide (b = 1))) = b by decide) _ _

/-- A direct local Goeritz convention. Look immediately left of the
incoming overpass and compare the face shade to zero. -/
def weights (c : ℕ × Bool → F) (v : ι → Bool) (i : ι) : ℤ :=
  if c (if v i then g.visits.left i else g.visits.right i,true) = 0 then 1 else -1

def smooth (c : ℕ × Bool → F) := Split.diag g.visits g.turn c 0
def A := Arcs.mat g.visits

theorem symm : ∀ i j, g.A i j = g.A j i := Arcs.symmetric g.visits
theorem loopless : ∀ i, g.A i i = 0 := Plane.diagonal_zero g.visits

/-- The canonical coloring can be computed by alternating the two sides
at each visit, including when there are gaps in the position numbers. -/
def shade := Regions.color g.visits

theorem shade_ok : Regions.Coloring g.visits g.turn g.shade := by
  obtain ⟨c,hc,hs⟩ := Regions.checkerboard _ _ g.sphere
  have he := (Split.euler g.visits g.turn c hc hs).mp g.sphere
  exact Regions.coloring g.visits _ he g.turn

theorem opposite : ∀ k, g.shade (k,true) ≠ g.shade (k,false) :=
  Regions.opposite_colors g.visits

def p := Bracket.bit ∘ g.smooth g.shade

theorem euler : Plane.Euler g.A g.p :=
  (Split.euler g.visits g.turn _ g.shade_ok g.opposite).mp g.sphere

theorem completion : Cut.Completion g.A g.p := Plane.completion g.euler

variable [DecidableEq ι]

/-- Integer matrix on shaded faces with the initial face removed. Incidence
vertices are the shaded circles, identified with faces in Split.bijective. -/
def goeritz (c : ℕ × Bool → F) (v : ι → Bool) :=
  let B := Plane.incidence g.visits (g.smooth c)
  B * Matrix.diagonal (g.weights c v) * Bᵀ


def determinant (v : ι → Bool) := (g.goeritz g.shade v).det.natAbs

/-- The actual switch experiment changes the first-over marks. -/
def table (v : ι → Bool) (s : Finset ι) := g.determinant (fun i => v i ^^ decide (i ∈ s))
def bits (v : ι → Bool) (s : Finset ι) := Cut.red (Bracket.code (g.table v s))

theorem evaluation (c : ℕ × Bool → F) (hc : Regions.Coloring g.visits g.turn c)
    (hs : ∀ k, c (k,true) ≠ c (k,false)) (v : ι → Bool) :
    (g.goeritz c v).det.natAbs = TreeLaw.D g.A (Bracket.bit ∘ g.smooth c) (g.signs v) := by
  have eq : g.weights c v = Trees.weight (Bracket.bit ∘ g.smooth c) (g.signs v) :=
    funext fun i => (Split.over_sign _ _ _ hc hs 0 v i).symm
  unfold goeritz
  dsimp only
  rw [Plane.gram,eq]
  rfl

/-- Re-index this diagram by crossing signs. -/
def response (x : ι → F) := g.determinant (g.over x)

theorem response_eq : g.response = TreeLaw.D g.A g.p := by
  funext x
  rw [response,determinant,evaluation g g.shade g.shade_ok g.opposite,signs_over]
  rfl

/-- The main bridge, with just a rotation diagram on the sphere as input. -/
theorem presented : Presented g.A g.response := by
  rw [g.response_eq]
  exact TreeLaw.presented g.symm g.loopless g.euler

theorem shade_independent (c : ℕ × Bool → F) (hc : Regions.Coloring g.visits g.turn c)
    (hs : ∀ k, c (k,true) ≠ c (k,false)) (v : ι → Bool) :
    (g.goeritz c v).det.natAbs = g.determinant v := by
  rw [evaluation g c hc hs,determinant,evaluation g g.shade g.shade_ok g.opposite]
  have he : Plane.Euler g.A (Bracket.bit ∘ g.smooth c) :=
    (Split.euler g.visits g.turn c hc hs).mp g.sphere
  have h := (TreeLaw.square g.symm he (g.signs v)).trans
    (TreeLaw.square g.symm g.euler (g.signs v)).symm
  unfold p at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h <;> omega

theorem table_eq (v : ι → Bool) : g.table v = full g.response (g.signs v) := by
  funext s
  unfold table full response
  apply congrArg g.determinant
  funext i
  by_cases h : i ∈ s
  · simp only [over,signs,Pi.add_apply,Readings.mask,h,ite_true,decide_true]
    exact (show ∀ a b : Bool, (b ^^ true) =
      (a ^^ decide (Bracket.bit (a ^^ b) + 1 = 1)) by decide) _ _
  · simp only [over,signs,Pi.add_apply,Readings.mask,h,ite_false,decide_false,add_zero]
    exact (show ∀ a b : Bool, (b ^^ false) =
      (a ^^ decide (Bracket.bit (a ^^ b) = 1)) by decide) _ _

theorem bits_eq (v : ι → Bool) : g.bits v = low g.response (g.signs v) := by
  unfold bits low
  rw [table_eq]

/-- No choice of crossing signs can change the fact that this determinant
is odd. State it on the integer before taking its absolute value. -/
theorem odd (v : ι → Bool) : Cut.red ((g.goeritz g.shade v).det : Cut.Four) = 1 := by
  have e : g.weights g.shade v = Trees.weight g.p (g.signs v) :=
    funext fun i => (Split.over_sign _ _ _ g.shade_ok g.opposite 0 v i).symm
  unfold goeritz
  dsimp only
  rw [Plane.gram,e]
  exact TreeLaw.odd g.symm g.loopless g.euler _

end Drawing
end Knot
