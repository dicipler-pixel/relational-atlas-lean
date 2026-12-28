module
public import GenRoof

@[expose] public section
noncomputable section
namespace Knot.Sheets.Relay
open Set Metric Filter Topology unitInterval Knot.Geometry Knot.Winding FundamentalGroup
abbrev Space := Pt × ℝ

theorem slope (v : Pt) (b : ℝ) (h : v.2 / v.1 < b) (ne : v ≠ 0) :
    v.1 * b - v.2 ≠ 0 := by
  intro e
  by_cases l : v.1 = 0
  · rw [l,zero_mul] at e
    exact ne (Prod.ext l (by simpa using e))
  exact h.ne (by rw [← sub_eq_zero.mp e,mul_div_cancel_left₀ _ l])

theorem miss_axis (z x : Space) (b δ : ℝ) (d : 0 < δ) (ne : x.1 ≠ z.1)
    (a : (x.1-z.1).2 / (x.1-z.1).1 < b) :
    ∀ p ∈ segment ℝ x (z.1 + δ • ((1,b) : Pt), z.2), (p : Space).1 ≠ z.1 := by
  rintro _ ⟨u,v,_,_,uv,rfl⟩ e
  have h := slope (x.1-z.1) b a (sub_ne_zero.mpr ne)
  obtain ⟨i,j⟩ := Prod.mk.inj e
  simp only [Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,smul_eq_mul,
    mul_one] at i j
  have l : v * (δ * ((x.1-z.1).1 * b - (x.1-z.1).2)) = 0 := by
    simp only [Prod.fst_sub,Prod.snd_sub]
    linear_combination (z.1.2-x.1.2)*i + (x.1.1-z.1.1)*j +
      (x.1.2*z.1.1-x.1.1*z.1.2)*uv
  have f := (mul_eq_zero.mp l).resolve_right (mul_ne_zero d.ne' h)
  have g : u = 1 := by linarith
  rw [f,g,one_smul,zero_smul,add_zero] at e
  exact ne e

theorem detour (z x y : Space) {ε : ℝ} (pos : 0 < ε)
    (hx : x ∈ ball z ε) (hy : y ∈ ball z ε) (nx : x.1 ≠ z.1) (ny : y.1 ≠ z.1) :
    JoinedIn {p : Space | p ∈ ball z ε ∧ p.1 ≠ z.1} x y := by
  let r := fun p : Space => (p.1-z.1).2 / (p.1-z.1).1
  let b := max (r x) (r y) + 1
  let g := fun t : ℝ => (z.1 + t • ((1,b) : Pt),z.2)
  have e : g 0 = z := by simp only [g,zero_smul,add_zero]
  have f : ∀ᶠ δ in 𝓝[>] (0:ℝ), g δ ∈ ball z ε :=
    ((show Continuous g by unfold g; fun_prop).continuousAt.continuousWithinAt
      (isOpen_ball.mem_nhds (e.symm ▸ mem_ball_self pos : g 0 ∈ ball z ε)))
  obtain ⟨δ,hδ,d⟩ := (f.and self_mem_nhdsWithin).exists
  have k (w : Space) (l : w ∈ ball z ε) (n : w.1 ≠ z.1) (i : r w < b) :
      JoinedIn {p : Space | p ∈ ball z ε ∧ p.1 ≠ z.1} w (g δ) := by
    refine ⟨Path.segment _ _,?_⟩
    rw [← range_subset_iff,Path.range_segment]
    exact fun p hp => ⟨(convex_ball _ _).segment_subset l hδ hp,miss_axis z w b δ d n i p hp⟩
  exact (k x hx nx (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))).trans
    (k y hy ny (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))).symm
end Knot.Sheets.Relay
