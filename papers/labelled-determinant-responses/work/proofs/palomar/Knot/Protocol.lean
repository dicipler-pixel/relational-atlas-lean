module

public import Knot.Main
public import Knot.Select
public import Knot.Short
public import Knot.OffRoot

@[expose] public section


/-! A matching family of supplementary bits obtainable from probes off one site.
The selection is existential. No supplied sign vector is part of the observation. -/
noncomputable section
namespace Knot.Protocol
open Count Response Module

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : ι → ι → F} {D : (ι → F) → ℕ} {p : ι → F}

def fits (r : ι) (b : Finset ι → F) : Set (Finset ι → ℕ) :=
  {t | ∃ (B : ι → ι → F) (E : (ι → F) → ℕ) (y : ι → F),
    Presented B E ∧ Short.agree r (low E y) b ∧ full E y = t}

theorem fits_eq (hd : Presented A D) (r : ι) (x : ι → F) :
    fits r (low D x) = Universal.compatible (low D x) := by
  ext t
  constructor
  · rintro ⟨B,E,y,he,a,h⟩
    exact ⟨B,E,y,he,Short.extend he hd r a,h⟩
  · rintro ⟨B,E,y,he,a,h⟩
    exact ⟨B,E,y,he,fun s _ _ => congrFun a s,h⟩

/-- Allowed supplementary observables are signs of mixed differences on edges
that avoid the designated site. -/
abbrev Edge (A : ι → ι → F) (r : ι) :=
  {ij : ι × ι // ij.1 ≠ r ∧ ij.2 ≠ r ∧ A ij.1 ij.2 = 1}

def observe {r : ι} (g : Fin (cost A) → Edge A r) (t : Finset ι → ℕ) : Fin (cost A) → F :=
  fun l => OffRoot.extra t (g l).val.1 (g l).val.2

def residual (A : ι → ι → F) := (edges A).comp (adj A).ker.subtype

theorem dimension (hp : Cut.Completion A p) (hd : Presented A D) :
    finrank F (residual A).range = cost A := by
  let M := adj A
  let E := edges A
  let K := M.ker
  have hk : E.ker ≤ K := by
    intro u hu
    have ft : full D u = full D 0 := (identified_of_presented hd u 0).mpr
      ((LinearMap.mem_ker.mp hu).trans (map_zero E).symm)
    have eq : low D u = low D 0 := by unfold low; rw [ft]
    apply LinearMap.mem_ker.mpr
    exact ((low_iff A p D (Universal.symmetric hd) (Universal.loopless hd) hp
      (valid_of_presented hd) u 0).mp eq).trans (map_zero M)
  have eqk : finrank F (residual A).ker = finrank F E.ker := by
    rw [← Submodule.finrank_map_subtype_eq K (residual A).ker]
    change finrank F (Submodule.map K.subtype (E.comp K.subtype).ker) = _
    rw [LinearMap.ker_comp, Submodule.map_comap_subtype, inf_eq_right.mpr hk]
  have hm : rho A + finrank F K = Fintype.card ι := by
    rw [← finrank_pi F]; exact M.finrank_range_add_finrank_ker
  have ht : finrank F (residual A).range + blocks A = finrank F K := by
    rw [← show finrank F (residual A).ker = blocks A from eqk]
    exact (residual A).finrank_range_add_finrank_ker
  unfold cost
  omega

/-- Selection only tests edge coordinates on the residual space. -/
theorem choose_edges (hp : Cut.Completion A p) (hd : Presented A D) (r : ι) :
    ∃ g : Fin (cost A) → Edge A r, ∀ v : ι → F, adj A v = 0 →
      (∀ l, edges A v (g l).val.1 (g l).val.2 = 0) → edges A v = 0 := by
  classical
  let T := residual A
  let f : Edge A r → T.range →ₗ[F] F := fun ij =>
    { toFun := fun w => w.val ij.val.1 ij.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have sep : ∀ w, (∀ j, f j w = 0) → w = 0 := by
    rintro ⟨_,v,rfl⟩ he
    apply Subtype.ext
    exact OffRoot.edges_zero hd r v.val (LinearMap.mem_ker.mp v.property)
      (fun i j hi hj e => he ⟨(i,j),hi,hj,e⟩)
  rw [← dimension hp hd]
  obtain ⟨g,hg⟩ := Select.choose f sep
  refine ⟨g,fun v hv he => ?_⟩
  let u : (adj A).ker := ⟨v,LinearMap.mem_ker.mpr hv⟩
  exact congrArg Subtype.val (hg ⟨T u,u,rfl⟩ he)

/-- The same list of k edge observables works at every starting vector.
It separates every compatible table even across different presentations. -/
theorem optimal_selection (hp : Cut.Completion A p) (hd : Presented A D) (r : ι) :
    ∃ g : Fin (cost A) → Edge A r, ∀ x,
      Set.InjOn (observe g) (fits r (low D x)) := by
  obtain ⟨g,hg⟩ := choose_edges hp hd r
  refine ⟨g,?_⟩
  intro x
  rw [fits_eq hd, Universal.compatible_eq hd]
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
  have eq := (low_iff A p D (Universal.symmetric hd) (Universal.loopless hd)
    hp (valid_of_presented hd) u v).mp (hu.trans hv.symm)
  apply (identified_of_presented hd u v).mpr
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hg _ (by rw [map_sub,eq,sub_self])
  intro l
  have e := congrFun he l
  simp only [observe,OffRoot.extra_eq hd] at e
  rw [map_sub,Pi.sub_apply,Pi.sub_apply,e,sub_self]

theorem minimum (hp : Cut.Completion A p) (hd : Presented A D) (r : ι) (x : ι → F) (l : ℕ) :
    Nonempty (↥(fits r (low D x)) ↪ (Fin l → F)) ↔ cost A ≤ l := by
  rw [fits_eq hd]
  exact bits_iff (Universal.count hp hd x) l

theorem sharp_short (m : ℕ) (r : Site m) (x : Site m → F) :
    Nat.card (fits r (low (magnitude m) x)) = 2^m := by
  rw [fits_eq (family_presented m)]
  exact (sharp m x).2.1

end Knot.Protocol
