module

public import Knot.Drawing
public import Knot.Protocol
public import Knot.RotationCount
public import Knot.WrongTree

@[expose] public section


/-! User-facing statements quantified over spherical one-circle drawings.
All competitors and all extremizers have actual corner and overpass data. -/
noncomputable section
namespace Knot.Drawing
open Count Response Conway

variable {ι : Type} [Fintype ι] [DecidableEq ι] (g : Drawing ι)

/-- The input to the decoder masks every switch containing r, and every
set larger than a pair. The equality includes all those unobserved sets. -/
theorem reconstruction (v : ι → Bool) (r : ι) :
    Decoder.decode r (Decoder.restrict r (Bracket.code ∘ g.table v)) = g.table v := by
  rw [g.table_eq]
  exact Knot.reconstruction g.presented r _

def possible (r : ι) (b : Finset ι → F) : Set (Finset ι → ℕ) :=
  {t | ∃ (g' : Drawing ι) (v : ι → Bool), Short.agree r (g'.bits v) b ∧ g'.table v = t}

/-- Restricting the competitors to real rotation diagrams loses no table
over this record. In fact all of them occur on this same drawing. -/
theorem possible_eq (r : ι) (v : ι → Bool) :
    possible r (g.bits v) = Protocol.fits r (low g.response (g.signs v)) := by
  ext t
  constructor
  · rintro ⟨f,w,h,rfl⟩
    rw [f.bits_eq,g.bits_eq] at h
    exact ⟨f.A,f.response,f.signs w,f.presented,h,(f.table_eq w).symm⟩
  · rw [Protocol.fits_eq g.presented,Universal.compatible_eq g.presented]
    rintro ⟨y,h,rfl⟩
    refine ⟨g,g.over y,?_,?_⟩
    · rw [g.bits_eq,g.bits_eq,g.signs_over,h]
      exact fun _ _ _ => rfl
    · rw [g.table_eq,g.signs_over]

theorem count (v : ι → Bool) (r : ι) :
    Nat.card (possible r (g.bits v)) =
      2 ^ (Fintype.card ι - rho g.A - Nat.card (Components.Component g.A)) := by
  rw [g.possible_eq,Protocol.fits_eq g.presented]
  exact Knot.count_tables g.completion g.presented _

theorem minimum (v : ι → Bool) (r : ι) (l : ℕ) :
    Nonempty (↥(possible r (g.bits v)) ↪ (Fin l → F)) ↔
      Fintype.card ι - rho g.A - Nat.card (Components.Component g.A) ≤ l :=
  Knot.bits_iff (g.count v r) l

theorem select (r : ι) :
    ∃ e : Fin (cost g.A) → Protocol.Edge g.A r, ∀ v,
      Set.InjOn (Protocol.observe e) (possible r (g.bits v)) := by
  obtain ⟨e,he⟩ := Protocol.optimal_selection g.completion g.presented r
  refine ⟨e,fun v => ?_⟩
  rw [g.possible_eq]
  exact he _

theorem upper (v : ι → Bool) (r : ι) :
    Nat.card (possible r (g.bits v)) ≤ 2 ^ (Fintype.card ι - 3) := by
  rw [g.possible_eq,Protocol.fits_eq g.presented]
  exact Universal.upper g.completion g.presented _

/-- At equal oriented signs, even a different visit word has the same
response if its labelled interlacement graph agrees. -/
theorem equal_graph (f : Drawing ι) (h : g.A = f.A) (x : ι → F) :
    g.table (g.over x) = f.table (f.over x) := by
  rw [g.table_eq,f.table_eq,g.signs_over,f.signs_over]
  have e := g.presented x
  rw [h] at e
  exact Bracket.table_eq e (f.presented x) (fun _ _ _ => by simp)

omit [DecidableEq ι] in
theorem realize (w : Visits ι) (d : ι → Bool) (he : Plane.Euler (Arcs.mat w) (Bracket.bit ∘ d)) :
    Regions.faces w (Regions.orientation w d) = Fintype.card ι + 2 := by
  apply (Split.euler w _ _ (Regions.coloring w d he (Regions.orientation w d))
    (Regions.opposite_colors w)).mpr
  have e : Split.diag w (Regions.orientation w d) (Regions.color w) 0 = d :=
    Regions.diagonal w d
  rw [e]; exact he

def ofWord (w : Visits ι) (d : ι → Bool) (he : Plane.Euler (Arcs.mat w) (Bracket.bit ∘ d)) :
    Drawing ι := ⟨w,Regions.orientation w d,realize w d he⟩

/- Realizability of a word in the rotation-system model. -/
omit [DecidableEq ι] in
theorem realizable_iff (w : Visits ι) :
    (∃ o, Regions.faces w o = Fintype.card ι + 2) ↔
      ∃ p, Cut.Completion (Arcs.mat w) p := by
  constructor
  · rintro ⟨o,h⟩
    let f : Drawing ι := ⟨w,o,h⟩
    exact ⟨f.p, f.completion⟩
  · rintro ⟨p,h⟩
    let d := sign p
    have q : Bracket.bit ∘ d = p := by
      funext i
      exact (show ∀ a : F, Bracket.bit (decide (a=1)) = a by decide) _
    exact ⟨_,realize w d (by rw [q]; exact Plane.of_completion h)⟩

theorem family_graph (m : ℕ) :
    Arcs.mat (FamilyConway.visits (m+1)) = Family.A (Fin (m+1)) := by
  unfold Arcs.mat
  rw [← FamilyConway.graph]
  funext i j
  exact (show ∀ a : F, Bracket.bit (decide (a=1)) = a by decide) _

def extremal (m : ℕ) : Drawing (Site m) :=
  ofWord (FamilyConway.visits (m+1)) (sign (Family.p (Fin (m+1)))) (by
    have q : Bracket.bit ∘ sign (Family.p (Fin (m+1))) = Family.p (Fin (m+1)) := by
      funext i
      exact (show ∀ a : F, Bracket.bit (decide (a=1)) = a by decide) _
    rw [q,family_graph]
    exact Plane.of_completion (Family.hp _))

/-- Sharpness with explicit visits, rotation and face count, for every
size n=m+3, every overpass choice and every omitted site. -/
theorem sharp (m : ℕ) (v : Site m → Bool) (r : Site m) :
    Fintype.card (Site m) = m+3 ∧
    Nat.card (possible r ((extremal m).bits v)) = 2^m ∧
    ∀ l : ℕ, Nonempty (↥(possible r ((extremal m).bits v)) ↪ (Fin l → F)) ↔ m ≤ l := by
  have n : Fintype.card (Site m) = m+3 := by simp [Site,FamilyConway.Site]
  have e : (extremal m).A = Family.A (Fin (m+1)) := family_graph m
  have card : Nat.card (possible r ((extremal m).bits v)) = 2^m := by
    rw [count,← Components.cost_eq,e,Sharp.equality _ (0 : Fin (m+1))]
    change 2^(Fintype.card (Site m)-3) = _
    rw [n,Nat.add_sub_cancel]
  exact ⟨n,card,Knot.bits_iff card⟩

theorem fifteen (v : Site 12 → Bool) (r : Site 12) :
    Nat.card (possible r ((extremal 12).bits v)) = 4096 := (sharp 12 v r).2.1

open WrongTree in
theorem wrong_tree (x : Fin 6 → F) :
    let a := ofWord first d first_euler
    let b := ofWord second d second_euler
    a.table (a.over x) = b.table (b.over x) :=
  equal_graph (ofWord first d first_euler) (ofWord second d second_euler) same x

end Knot.Drawing
