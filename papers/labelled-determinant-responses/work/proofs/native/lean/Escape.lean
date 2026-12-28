module
public import Knot.ContinuousRay
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section
noncomputable section
open Topology Set Filter Metric
namespace Knot.Sheets
open Knot.Geometry Knot.Winding

theorem vary (x : ℝ) (S : Set ℝ) (h : S ∈ 𝓝 x) : ∃ y ∈ S, x ≠ y := by
  obtain ⟨r,hr,u⟩ := Metric.mem_nhds_iff.mp h
  have h2 := half_pos hr
  refine ⟨x+r/2,u ?_,(lt_add_of_pos_right _ h2).ne⟩
  rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos h2]
  exact half_lt_self hr

theorem thin (S : Set Pt) (hs : IsClosed S)
    (h : S.InjOn Prod.fst ∨ S.InjOn Prod.snd) : IsNowhereDense S := by
  rw [hs.isNowhereDense_iff,Set.eq_empty_iff_forall_notMem]
  rintro ⟨x,y⟩ z
  obtain ⟨U,u,V,v,a⟩ := mem_nhds_prod_iff.mp (mem_interior_iff_mem_nhds.mp z)
  have k : (x,y) ∈ S := interior_subset z
  rcases h with h|h
  · obtain ⟨t,ht,e⟩ := vary y V v
    exact e (congrArg Prod.snd (h k (a (show (x,t) ∈ U ×ˢ V from ⟨mem_of_mem_nhds u,ht⟩)) rfl))
  · obtain ⟨t,ht,e⟩ := vary x U u
    exact e (congrArg Prod.fst (h k (a (show (t,y) ∈ U ×ˢ V from ⟨ht,mem_of_mem_nhds v⟩)) rfl))

theorem local_graph {f : ℝ → Pt} {v : Pt} {x : ℝ} (s : Secant f x v)
    (L : Pt →L[ℝ] ℝ) (nz : L v ≠ 0) :
    ∃ A ∈ 𝓝 x, IsCompact A ∧ (f '' A).InjOn L := by
  obtain ⟨S,c,e,k⟩ := s
  have n : L (S (x,x)) ≠ 0 := by rwa [e]
  have w : {p | L (S p) ≠ 0} ∈ 𝓝 (x,x) :=
    (L.continuous.continuousAt.comp c).tendsto.eventually_ne n
  obtain ⟨U,u,V,v',h⟩ := mem_nhds_prod_iff.mp w
  obtain ⟨r,hr,a⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem u v')
  refine ⟨_,closedBall_mem_nhds _ hr,isCompact_closedBall x r,?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ he
  have ne : L (S (i,j)) ≠ 0 := h ⟨(a hi).1,(a hj).2⟩
  have g := congrArg L (k i j)
  rw [map_sub,he,sub_self,map_smul,smul_eq_mul] at g
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp g.symm).resolve_right ne)
  exact congrArg f eq.symm

theorem no_interior {f : ℝ → Pt} (c : Continuous f)
    (h : ∀ t, ∃ v, v ≠ 0 ∧ Secant f t v) :
    IsNowhereDense (f '' Icc (0:ℝ) 1) := by
  refine isCompact_Icc.induction_on (p := fun S => IsNowhereDense (f '' S))
    (by simp) (fun _ _ k a => a.mono (image_mono k)) ?_ ?_
  · intro A B a b
    rw [image_union]
    exact a.union b
  · intro x _
    obtain ⟨v,n,s⟩ := h x
    by_cases e : v.1 = 0
    · have u : v.2 ≠ 0 := fun z => n (Prod.ext e z)
      obtain ⟨A,a,b,d⟩ := local_graph s (ContinuousLinearMap.snd ℝ ℝ ℝ) u
      exact ⟨A,mem_nhdsWithin_of_mem_nhds a,thin _ (b.image c).isClosed (.inr d)⟩
    · obtain ⟨A,a,b,d⟩ := local_graph s (ContinuousLinearMap.fst ℝ ℝ ℝ) e
      exact ⟨A,mem_nhdsWithin_of_mem_nhds a,thin _ (b.image c).isClosed (.inl d)⟩

/-- First move in a free neighborhood to a line missing the entire projection.
Follow that line up to a common ceiling, then move across the ceiling. -/
theorem escape (K : Set (Pt × ℝ)) (c : IsCompact K) (s : IsNowhereDense (Prod.fst '' K)) :
    IsPathConnected Kᶜ := by
  obtain ⟨h,b⟩ := (c.image continuous_snd).bddAbove
  have roof (p : Pt) : (p,h+1) ∈ Kᶜ := by
    intro e
    exact (lt_add_one h).not_ge (b (mem_image_of_mem Prod.snd e))
  refine ⟨(0,h+1),roof 0,?_⟩
  rintro ⟨x,z⟩ k
  have g := pathComponentIn_mem_nhds (c.isClosed.isOpen_compl.mem_nhds k)
  let R := fun y : Pt => (y,z)
  have u : R ⁻¹' pathComponentIn Kᶜ (x,z) ∈ 𝓝 x :=
    (show Continuous R by unfold R; fun_prop).continuousAt.preimage_mem_nhds g
  obtain ⟨y,hy,n⟩ : ∃ y, R y ∈ pathComponentIn Kᶜ (x,z) ∧ y ∉ Prod.fst '' K := by
    by_contra! d
    have w : x ∈ interior (closure (Prod.fst '' K)) :=
      mem_interior_iff_mem_nhds.mpr (mem_of_superset u (fun y a => subset_closure (d y a)))
    rw [show interior (closure (Prod.fst '' K)) = ∅ from s] at w
    exact w
  have h1 : JoinedIn Kᶜ (0,h+1) (y,h+1) :=
    ⟨(PathConnectedSpace.somePath (0:Pt) y).map
      (show Continuous (fun p => (p,h+1)) from continuous_id.prodMk continuous_const),fun _ => roof _⟩
  have h2 : JoinedIn Kᶜ (y,h+1) (y,z) :=
    ⟨(PathConnectedSpace.somePath (h+1) z).map
      (show Continuous (fun t => (y,t)) from continuous_const.prodMk continuous_id),
      fun t a => n ⟨_,a,rfl⟩⟩
  exact (h1.trans h2).trans (JoinedIn.symm hy)

end Knot.Sheets
