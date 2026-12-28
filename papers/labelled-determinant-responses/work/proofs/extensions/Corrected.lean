module
public import Knot.Protocol
public import Drift

@[expose] public section
noncomputable section
namespace Knot.Corrected
open Count Response Module

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : ι → ι → F} {D : (ι → F) → ℕ}

/-- Translate the low-bit fiber to its period space, quotient out the
indistinguishable full tables, and allow all presentations in the output. -/
theorem quotient_compatible (hd : Presented A D) (P : Submodule F (ι → F))
    (period : ∀ u v, low D u = low D v ↔ u - v ∈ P) (x : ι → F) :
    Nonempty ((P ⧸ ((edges A).comp P.subtype).ker) ≃
      ↥(Universal.compatible (low D x))) := by
  rw [Universal.compatible_eq hd]
  let T := (edges A).comp P.subtype
  let pick (w : T.range) : P := Classical.choose w.property
  have hp (w : T.range) : edges A (pick w).val = w.val := Classical.choose_spec w.property
  let f : T.range → ↥(Count.compatible (full D) (low D) x) := fun w =>
    ⟨full D ((pick w).val + x), (pick w).val + x, (period _ _).mpr
      (by rw [add_sub_cancel_right]; exact (pick w).property), rfl⟩
  refine ⟨T.quotKerEquivRange.toEquiv.trans (Equiv.ofBijective f ⟨?_, ?_⟩)⟩
  · intro w z eq
    have h : edges A ((pick w).val + x) = edges A ((pick z).val + x) :=
      (identified_of_presented hd _ _).mp (congrArg Subtype.val eq)
    rw [map_add, map_add, hp, hp, add_left_inj] at h
    exact Subtype.ext h
  · rintro ⟨_, u, hu, rfl⟩
    let v : P := ⟨u - x, (period u x).mp hu⟩
    let w : T.range := ⟨T v, v, rfl⟩
    refine ⟨w, Subtype.ext ?_⟩
    change full D ((pick w).val + x) = full D u
    apply (identified_of_presented hd _ _).mpr
    rw [map_add, hp]
    change edges A (u - x) + edges A x = _
    rw [map_sub, sub_add_cancel]

/-- Every full-table period is a low-bit period. This inclusion also
prevents truncated subtraction from concealing a negative dimension. -/
theorem period_dimension (hd : Presented A D) (P : Submodule F (ι → F))
    (period : ∀ u v, low D u = low D v ↔ u - v ∈ P) :
    finrank F ((edges A).comp P.subtype).range + blocks A = finrank F P := by
  have h : (edges A).ker ≤ P := by
    intro u hu
    have full_eq : full D u = full D 0 :=
      (identified_of_presented hd u 0).mpr ((LinearMap.mem_ker.mp hu).trans (map_zero _).symm)
    have e := (period u 0).mp (by unfold low; rw [full_eq])
    rwa [sub_zero] at e
  have d : finrank F ((edges A).comp P.subtype).ker = blocks A := by
    rw [← Submodule.finrank_map_subtype_eq P, LinearMap.ker_comp,
      Submodule.map_comap_subtype, inf_eq_right.mpr h]
    rfl
  rw [← d]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- Whenever the actual periods lie in the adjacency kernel, evaluation
on nonroot edges separates their residual image. -/
theorem select_period (hd : Presented A D) (P : Submodule F (ι → F))
    (hP : P ≤ (adj A).ker) (r : ι) :
    ∃ g : Fin (finrank F ((edges A).comp P.subtype).range) → Protocol.Edge A r,
      ∀ v : ι → F, v ∈ P →
        (∀ l, edges A v (g l).val.1 (g l).val.2 = 0) → edges A v = 0 := by
  classical
  let T := (edges A).comp P.subtype
  let f : Protocol.Edge A r → T.range →ₗ[F] F := fun ij =>
    { toFun := fun w => w.val ij.val.1 ij.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have sep : ∀ w, (∀ j, f j w = 0) → w = 0 := by
    rintro ⟨_,v,rfl⟩ he
    apply Subtype.ext
    exact OffRoot.edges_zero hd r v.val (LinearMap.mem_ker.mp (hP v.property))
      (fun i j hi hj e => he ⟨(i,j),hi,hj,e⟩)
  obtain ⟨g,hg⟩ := Select.choose f sep
  refine ⟨g,fun v hv he => ?_⟩
  let u : P := ⟨v,hv⟩
  exact congrArg Subtype.val (hg ⟨T u,u,rfl⟩ he)


/-- The actual residual dimension plus the defect equals the original cost.
This accounting prevents truncated subtraction from hiding a dimension error. -/
theorem dimension (hd : Presented A D) :
    finrank F ((edges A).comp (Drift.P hd).subtype).range + Drift.delta A = cost A := by
  have total : rho A + finrank F (adj A).ker = Fintype.card ι := by
    rw [← finrank_pi F]
    exact (adj A).finrank_range_add_finrank_ker
  have ker := period_dimension hd (Drift.P hd) (Drift.low_iff_period hd)
  have defect := Drift.finrank_relation hd
  unfold cost
  omega

theorem delta_le_cost (hd : Presented A D) : Drift.delta A ≤ cost A := by
  rw [← dimension hd]
  exact Nat.le_add_left _ _

/-- Every attainable complete low-bit record has this many distinct full tables,
including when there is no vertex to use as a root. -/
theorem count (hd : Presented A D) (x : ι → F) :
    Nat.card (Universal.compatible (low D x)) = 2 ^ (cost A - Drift.delta A) := by
  obtain ⟨e⟩ := quotient_compatible hd (Drift.P hd) (Drift.low_iff_period hd) x
  rw [← Nat.card_congr e, Nat.card_congr
    ((edges A).comp (Drift.P hd).subtype).quotKerEquivRange.toEquiv, Count.size,
    ← dimension hd, Nat.add_sub_cancel]

theorem short_count (hd : Presented A D) (r : ι) (x : ι → F) :
    Nat.card (Protocol.fits r (low D x)) = 2 ^ (cost A - Drift.delta A) := by
  rw [Protocol.fits_eq hd, count hd]

/-- The encoding lower bound concerns all fixed-length binary encodings. -/
theorem minimum (hd : Presented A D) (r : ι) (x : ι → F) (l : ℕ) :
    Nonempty (↥(Protocol.fits r (low D x)) ↪ (Fin l → F)) ↔ cost A - Drift.delta A ≤ l :=
  bits_iff (short_count hd r x) l

/-- Fix the edge coordinates before seeing any starting sign vector. -/
theorem optimal_selection (hd : Presented A D) (r : ι) :
    ∃ g : Fin (cost A - Drift.delta A) → Protocol.Edge A r,
      ∀ x, Set.InjOn (fun (t : Finset ι → ℕ) l =>
        OffRoot.extra t (g l).val.1 (g l).val.2) (Protocol.fits r (low D x)) := by
  rw [← dimension hd, Nat.add_sub_cancel]
  obtain ⟨g,hg⟩ := select_period hd (Drift.P hd) (Drift.period_le hd) r
  refine ⟨g,fun x => ?_⟩
  rw [Protocol.fits_eq hd, Universal.compatible_eq hd]
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
  apply (identified_of_presented hd u v).mpr
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hg _ ((Drift.low_iff_period hd u v).mp (hu.trans hv.symm))
  intro l
  have e := congrFun he l
  simp only [OffRoot.extra_eq hd] at e
  rw [map_sub,Pi.sub_apply,Pi.sub_apply,e,sub_self]

theorem bound (hd : Presented A D) :
    cost A - Drift.delta A ≤ Fintype.card ι - 3 :=
  (Nat.sub_le _ _).trans (Count.bound A (Universal.symmetric hd) (Universal.loopless hd))

theorem upper (hd : Presented A D) (x : ι → F) :
    Nat.card (Universal.compatible (low D x)) ≤ 2 ^ (Fintype.card ι - 3) := by
  rw [count hd]
  exact Nat.pow_le_pow_right (by decide) (bound hd)

end Knot.Corrected
