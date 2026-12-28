module
public import LocalCover
public import LocalBalls
public import Mathlib.Topology.Subpath
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

@[expose] public section
noncomputable section
open Set Topology FundamentalGroup unitInterval
namespace Knot.Sheets
variable {X : Type} [TopologicalSpace X] {b : X}
abbrev Q (x y : X) := Path.Homotopic.Quotient x y

variable (P : ∀ x, Q b x) (d : FundamentalGroup X b →* Multiplicative ℤ)
def closed {x y : X} (p : Q x y) : FundamentalGroup X b :=
  fromPath ((P x).trans (p.trans (P y).symm))

theorem compose {x y z : X} (p : Q x y) (q : Q y z) :
    closed P (p.trans q) = closed P q * closed P p := by
  change fromPath _ = fromPath (((P x).trans (p.trans (P y).symm)).trans
    ((P y).trans (q.trans (P z).symm)))
  apply congrArg fromPath
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (P y).symm (P y),
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

def system : System X where
  w p := (d (closed P (.mk p))).toAdd
  zero x := by
    have e : closed P (.mk (Path.refl x)) = 1 := by
      unfold closed
      rw [Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_symm]
      rfl
    rw [e,map_one]
    rfl
  add p q := by
    rw [Path.Homotopic.Quotient.mk_trans,compose,map_mul,add_comm]
    rfl

theorem locally_flat (h : LocalPaths X) : Flat (system P d) := by
  intro x
  obtain ⟨U,o,hx,u⟩ := h x
  refine ⟨U,o,hx,?_⟩
  intro y p q hp hq
  exact congrArg (fun t : Q x y => (d (closed P t)).toAdd)
    (Path.Homotopic.Quotient.eq.mpr (u y p q hp hq))

theorem reach (hd : Function.Surjective d) (x y : X) (n : ℤ) :
    ∃ p : Path x y, (system P d).w p = n := by
  obtain ⟨g,hg⟩ := hd (Multiplicative.ofAdd n)
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective
    ((P x).symm.trans (g.toPath.trans (P y)))
  have e : closed P (.mk p) = g := by
    unfold closed
    rw [hp,← Path.Homotopic.Quotient.trans_assoc (P x).symm g.toPath,
      Path.Homotopic.Quotient.trans_assoc _ (P y) (P y).symm,
      Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.trans_refl,
      ← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  refine ⟨p,?_⟩
  change (d (closed P (.mk p))).toAdd = n
  rw [e,hg]
  rfl

variable {x y : X} (p : Path x y) (n : ℤ)

/-- A lifted point is determined by the whole path up to that time. -/
def travel (T : System X) (p : Path x y) (n : ℤ) (t : I) : Total T :=
  ⟨p t,n + T.w (p.subpath 0 t)⟩

theorem stay (s : I) (U : Set X) (o : IsOpen U) (hs : p s ∈ U) :
    ∀ᶠ t in 𝓝 s, ∀ u, p.subpath s t u ∈ U := by
  let F : I × I → X := fun z => p.subpath s z.1 z.2
  have c : Continuous F := p.subpath_continuous_family.comp
    (show Continuous (fun z : I × I => (s,z)) from continuous_const.prodMk continuous_id)
  have h : ({s} : Set I) ×ˢ (univ : Set I) ⊆ F ⁻¹' U := by
    rintro ⟨t,u⟩ ⟨e,_⟩
    change t = s at e
    subst t
    change p.subpath s s u ∈ U
    rw [Path.subpath_self]
    exact hs
  obtain ⟨A,B,a,_,ha,hb,k⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (o.preimage c) h
  exact Filter.mem_of_superset (a.mem_nhds (ha (mem_singleton s))) fun t ht u =>
    k (show (t,u) ∈ A ×ˢ B from ⟨ht,hb (mem_univ _)⟩)

theorem travel_continuous : Continuous (travel (system P d) p n) := by
  let T := system P d
  refine continuous_def.mpr fun S o => ?_
  change Spread T S at o
  rw [isOpen_iff_mem_nhds]
  intro s hs
  obtain ⟨U,u,xs,f⟩ := o (travel T p n s) hs
  apply Filter.mem_of_superset (stay p s U u xs)
  intro t ht
  have e : T.w ((p.subpath 0 s).trans (p.subpath s t)) = T.w (p.subpath 0 t) :=
    congrArg (fun q : Q (p 0) (p t) => (d (closed P q)).toAdd)
      (Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.subpath_trans_subpath p 0 s t))
  change (⟨p t,n + T.w (p.subpath 0 t)⟩ : Total T) ∈ S
  rw [← e,T.add,← add_assoc]
  exact f (p t) (p.subpath s t) ht

theorem weight_cast (T : System X) {u v : X} (e : u = x) (f : v = y) :
    T.w (p.cast e f) = T.w p := by subst u; subst v; rfl

def lifted : Path (⟨x,n⟩ : Total (system P d)) ⟨y,n + (system P d).w p⟩ where
  toFun := travel (system P d) p n
  continuous_toFun := travel_continuous P d p n
  source' := by
    unfold travel
    rw [Path.subpath_self,System.zero,add_zero,p.source]
  target' := by
    unfold travel
    rw [Path.subpath_zero_one,weight_cast,p.target]

theorem connected (hd : Function.Surjective d) : PathConnectedSpace (Total (system P d)) where
  nonempty := ⟨⟨b,0⟩⟩
  joined := by
    rintro ⟨x,i⟩ ⟨y,j⟩
    obtain ⟨p,hp⟩ := reach P d hd x y (j-i)
    exact ⟨(lifted P d p i).cast rfl (by rw [hp,add_sub_cancel])⟩

theorem build [LocallyPathConnectedSpace X] (h : LocalPaths X)
    (hd : Function.Surjective d) :
    IsAddQuotientCoveringMap (down (system P d)) ℤ ∧
    PathConnectedSpace (Total (system P d)) :=
  ⟨cover _ (locally_flat P d h),connected P d hd⟩

end Knot.Sheets
