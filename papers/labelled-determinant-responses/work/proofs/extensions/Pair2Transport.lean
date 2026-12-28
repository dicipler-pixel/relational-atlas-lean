import Knot.World
import Knot.RegularDrawing
import Knot.Sharp
import Knot.Classical

/-!
# Pair 2 transport interface (standalone small check)

If a `ClassicalProjection` `C` and a site equivalence `e : C.Site ≃ FamilyConway.Site q`
transport the two visits per site and the `orderAt`/turn data to the finite extremal
drawing `Knot.Drawing.extremal (q - 1)`, then the existing fixed-projection theorems
instantiate: the whole compatible fibre has cardinal `2^(q-1)` and every switch is
realized by a closed embedded space curve over the same projection.

This file does not construct `C`; it isolates the exact remaining object and proves
that the rest of the requested consequence follows.
-/

noncomputable section
open Knot
open Knot.Count Knot.Components Knot.Conway
open Knot.Geometry

namespace Pair2Transport

/-- Transport of visits gives transport of the interlacement word. -/
theorem alternate_transport {q : ℕ} (C : ClassicalProjection)
    (e : C.Site ≃ FamilyConway.Site q)
    (hv : ∀ i : C.Site,
      C.projection.visits.left i = (FamilyConway.visits q).left (e i) ∧
      C.projection.visits.right i = (FamilyConway.visits q).right (e i))
    (i j : C.Site) :
    C.projection.visits.alternate i j =
      (FamilyConway.visits q).alternate (e i) (e j) := by
  unfold Conway.Visits.alternate Conway.Visits.arc
  rw [show C.projection.visits.left i = _ from (hv i).1,
      show C.projection.visits.right i = _ from (hv i).2,
      show C.projection.visits.left j = _ from (hv j).1,
      show C.projection.visits.right j = _ from (hv j).2]

theorem family_mat_eq {q : ℕ} (hq : 1 ≤ q) :
    Arcs.mat (FamilyConway.visits q) = Family.A (Fin q) := by
  have hq' : q = q - 1 + 1 := by omega
  rw [hq']
  exact Knot.Drawing.family_graph (q - 1)

/-- The transported family adjacency matrix on `C.Site`. -/
def Arel {q : ℕ} (C : ClassicalProjection) (e : C.Site ≃ FamilyConway.Site q) :
    C.Site → C.Site → Count.F :=
  fun i j => Family.A (Fin q) (e i) (e j)

theorem drawing_A_eq {q : ℕ} (C : ClassicalProjection)
    (e : C.Site ≃ FamilyConway.Site q)
    (hv : ∀ i : C.Site,
      C.projection.visits.left i = (FamilyConway.visits q).left (e i) ∧
      C.projection.visits.right i = (FamilyConway.visits q).right (e i))
    (hq : 1 ≤ q) : C.drawing.A = Arel C e := by
  funext i j
  change Bracket.bit (C.projection.visits.alternate i j) =
    Family.A (Fin q) (e i) (e j)
  rw [alternate_transport C e hv i j]
  rw [← family_mat_eq (q := q) hq]
  rfl

/-- Relabelling of the function space induces a linear equivalence. -/
def vecEquiv {q : ℕ} (C : ClassicalProjection) (e : C.Site ≃ FamilyConway.Site q) :
    (FamilyConway.Site q → Count.F) ≃ₗ[Count.F] (C.Site → Count.F) :=
  LinearEquiv.funCongrLeft Count.F Count.F e

theorem vecEquiv_apply {q : ℕ} (C : ClassicalProjection) (e : C.Site ≃ FamilyConway.Site q)
    (y : FamilyConway.Site q → Count.F) (i : C.Site) :
    vecEquiv C e y i = y (e i) := rfl

theorem vecEquiv_symm_apply {q : ℕ} (C : ClassicalProjection)
    (e : C.Site ≃ FamilyConway.Site q) (x : C.Site → Count.F) (i : C.Site) :
    (vecEquiv C e).symm x (e i) = x i := by
  have h := congrFun (LinearEquiv.apply_symm_apply (vecEquiv C e) x) i
  simpa [vecEquiv_apply] using h

theorem adj_transport {q : ℕ} (C : ClassicalProjection)
    (e : C.Site ≃ FamilyConway.Site q) (x : C.Site → Count.F) :
    vecEquiv C e (Count.adj (Family.A (Fin q)) ((vecEquiv C e).symm x)) =
      Count.adj (Arel C e) x := by
  funext j
  simp only [vecEquiv_apply, Count.adj, LinearMap.coe_mk, AddHom.coe_mk, Arel]
  rw [← Equiv.sum_comp e (fun k => Family.A (Fin q) (e j) k * ((vecEquiv C e).symm x) k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vecEquiv_symm_apply C e]

theorem rho_eq {q : ℕ} (C : ClassicalProjection)
    (e : C.Site ≃ FamilyConway.Site q) :
    Count.rho (Arel C e) = Count.rho (Family.A (Fin q)) := by
  unfold Count.rho
  let T := vecEquiv C e
  have hrange : (Count.adj (Arel C e)).range =
      ((Count.adj (Family.A (Fin q))).range).map T.toLinearMap := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Count.adj (Family.A (Fin q)) (T.symm x), ?_, ?_⟩
      · exact ⟨T.symm x, rfl⟩
      · exact adj_transport C e x
    · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
      refine ⟨T x, ?_⟩
      have h := adj_transport C e (T x)
      rw [LinearEquiv.symm_apply_apply] at h
      exact h.symm
  rw [hrange]
  exact T.finrank_map_eq (Count.adj (Family.A (Fin q))).range

/-- Monotonicity of the generated equivalence relation under a map. -/
theorem eqvgen_map {α β : Type*} (f : α → β) {R : α → α → Prop} {S : β → β → Prop}
    (h : ∀ x y, R x y → S (f x) (f y)) {a b : α}
    (hh : Relation.EqvGen R a b) : Relation.EqvGen S (f a) (f b) := by
  induction hh with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (h x y hxy)
  | refl => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Equivalence pullback of the generated equivalence relation. -/
theorem eqvgen_equiv_iff {α β : Type*} (e : α ≃ β) (R : α → α → Prop) (S : β → β → Prop)
    (h : ∀ a b, R a b ↔ S (e a) (e b)) (a b : α) :
    Relation.EqvGen R a b ↔ Relation.EqvGen S (e a) (e b) := by
  constructor
  · intro hh
    exact eqvgen_map e (fun x y hxy => (h x y).mp hxy) hh
  · intro hh
    have hmap : ∀ x y : β, S x y → S (e (e.symm x)) (e (e.symm y)) := by
      intro x y hxy; simpa using hxy
    have h2 : Relation.EqvGen (fun u v : α => S (e u) (e v)) (e.symm (e a)) (e.symm (e b)) :=
      eqvgen_map e.symm hmap hh
    have h2' : Relation.EqvGen (fun u v : α => S (e u) (e v)) a b := by
      simpa using h2
    exact eqvgen_map (fun x : α => x)
      (fun x y hxy => (h x y).symm.mp hxy) h2'

/-- Component count is invariant under the site equivalence. -/
def compEquiv {q : ℕ} (C : ClassicalProjection)
    (e : C.Site ≃ FamilyConway.Site q) :
    Component (Arel C e) ≃ Component (Family.A (Fin q)) :=
  Quotient.congr e (fun i j => by
    exact eqvgen_equiv_iff e
      (fun u v => Arel C e u v = 1)
      (fun u v => Family.A (Fin q) u v = 1)
      (fun u v => by rfl) i j)

theorem component_card_eq {q : ℕ} (C : ClassicalProjection)
    (e : C.Site ≃ FamilyConway.Site q) :
    Nat.card (Component (Arel C e)) = Nat.card (Component (Family.A (Fin q))) :=
  Nat.card_congr (compEquiv C e)

theorem sharp_exponent {q : ℕ} (C : ClassicalProjection)
    (e : C.Site ≃ FamilyConway.Site q)
    (hv : ∀ i : C.Site,
      C.projection.visits.left i = (FamilyConway.visits q).left (e i) ∧
      C.projection.visits.right i = (FamilyConway.visits q).right (e i))
    (hq : 1 ≤ q) :
    Fintype.card C.Site - Count.rho C.drawing.A - Nat.card (Component C.drawing.A) = q - 1 := by
  have hcard : Fintype.card C.Site = Fintype.card (FamilyConway.Site q) := Fintype.card_congr e
  rw [hcard, drawing_A_eq C e hv hq, rho_eq C e, component_card_eq C e]
  have hcost := Knot.Components.cost_eq (A := Family.A (Fin q))
  have hsharp := Knot.Sharp.equality (Fin q) ⟨0, by omega⟩
  have hSites : Fintype.card (Knot.Sharp.Sites (Fin q)) = q + 2 := by
    simp [Knot.Sharp.Sites]
  have hFam : Fintype.card (FamilyConway.Site q) = q + 2 := by
    simp [FamilyConway.Site]
  calc
    Fintype.card (FamilyConway.Site q) - Count.rho (Family.A (Fin q)) -
        Nat.card (Component (Family.A (Fin q))) = Count.cost (Family.A (Fin q)) := hcost.symm
    _ = Fintype.card (Knot.Sharp.Sites (Fin q)) - 3 := hsharp
    _ = q + 2 - 3 := by rw [hSites]
    _ = q - 1 := by omega

/-- Cardinality of the compatible fibre on a supplied regular projection with
transported visits/rotation. -/
theorem answers_card {q : ℕ} (C : ClassicalProjection)
    (e : C.Site ≃ FamilyConway.Site q)
    (hv : ∀ i : C.Site,
      C.projection.visits.left i = (FamilyConway.visits q).left (e i) ∧
      C.projection.visits.right i = (FamilyConway.visits q).right (e i))
    (hq : 1 ≤ q) (k : C.KnotLift) (r : C.Site) :
    Nat.card (C.answers k r) = 2 ^ (q - 1) := by
  rw [ClassicalProjection.count]
  rw [sharp_exponent C e hv hq]

/-- The `orderAt`/turn transport identifies the projection's turn vector with
`Knot.Drawing.extremal m` along the same site equivalence (m = q - 1). -/
theorem turn_transport (m : ℕ) (C : ClassicalProjection)
    (e : C.Site ≃ FamilyConway.Site (m + 1))
    (ht : ∀ i : C.Site,
      C.projection.orderAt (deriv C.f) i =
        Regions.orientation (FamilyConway.visits (m + 1))
          (Response.sign (Family.p (Fin (m + 1)))) (e i))
    (i : C.Site) :
    C.drawing.turn i = (Knot.Drawing.extremal m).turn (e i) := by
  change C.projection.orderAt (deriv C.f) i =
    Regions.orientation (FamilyConway.visits (m + 1))
      (Response.sign (Family.p (Fin (m + 1)))) (e i)
  exact ht i

/-- Every overpass vector on the family sites is realized by a closed embedded
space curve over the same projection (with heights smooth of every order). -/
theorem realize_all_overpass {q : ℕ} (C : ClassicalProjection)
    (e : C.Site ≃ FamilyConway.Site q)
    (v : FamilyConway.Site q → Bool) :
    ∃ j : C.KnotLift,
      (∀ i : C.Site, C.projection.above j i = v (e i)) ∧
      Function.Periodic j.height 1 ∧
      (∀ n : WithTop ℕ∞, ContDiff ℝ n j.height) ∧
      Topology.IsClosedEmbedding (C.projection.spaceCurve j) := by
  obtain ⟨j, haj, per, sm, emb, _⟩ :=
    C.projection.realize_embedded (fun i : C.Site => v (e i))
  exact ⟨j, fun i => congrFun haj i, per, sm, emb⟩

/-- Every switch set has an embedded lift whose determinant table equals the
switched table entry. -/
theorem switch_physical (C : ClassicalProjection)
    (k : C.KnotLift) (s : Finset C.Site) :
    ∃ j : C.KnotLift,
      Topology.IsClosedEmbedding (C.projection.spaceCurve j) ∧
      C.projection.above j = C.state k s ∧
      C.drawing.determinant (C.projection.above j) = C.table k s := by
  obtain ⟨j, emb, _, ha, det⟩ := C.physical k s
  exact ⟨j, emb, ha, det⟩

end Pair2Transport
