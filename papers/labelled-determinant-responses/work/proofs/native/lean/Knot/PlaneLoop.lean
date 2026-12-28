module

public import Knot.PlaneIncidence

@[expose] public section


/-! Exactly when a single switched crossing escapes all later tests.
The site must be isolated in the interlacement graph. Equivalently the
corresponding edge is a loop for one checkerboard choice. -/
namespace Knot.Plane
open Knot.Count Knot.Arcs Knot.Conway Knot.Response

variable {ι : Type} [Fintype ι] (u : Visits ι) (d : ι → Bool)

omit [Fintype ι] in
theorem diagonal_zero (i : ι) : mat u i i = 0 := by
  simp [mat,Visits.loopless,Bracket.bit]

theorem loop_jumps (i : ι) : head u d i = tail u d i ↔
    ∀ v ∈ (op (mat u) (Bracket.bit ∘ d)).ker, v i = 0 := by
  have val (g : Component u d → F) : (coord u d g).2.val i =
      g (head u d i) - g (tail u d i) := rfl
  constructor
  · intro e v hv
    obtain ⟨g,hg⟩ := (coord u d).surjective (0,⟨v,hv⟩)
    have a := val g
    rw [hg,e,sub_self] at a
    exact a
  · intro h
    by_contra ne
    let g := fun a : Component u d => if a = head u d i then (1:F) else 0
    have a := h _ (coord u d g).2.property
    rw [val] at a
    simp [g,Ne.symm ne] at a

theorem loop_iff (he : Euler (mat u) (Bracket.bit ∘ d)) (i : ι) :
    head u d i = tail u d i ↔ d i = true ∧ ∀ j, mat u i j = 0 := by
  classical
  rw [loop_jumps]
  constructor
  · intro h
    have v (j : ι) : op (mat u) (1 + Bracket.bit ∘ d) (Pi.single j 1) i = 0 := by
      apply h
      rw [LinearMap.mem_ker,opposite,map_add,projection he]
      funext k
      exact Cut.bit_add _
    constructor
    · have t := v i
      cases hi : d i
      · simp [op_apply,Pi.single_apply,mul_ite,diagonal_zero,hi,Bracket.bit] at t
      · rfl
    · intro j
      by_cases e : i = j
      · subst j; exact diagonal_zero u i
      · simpa [op_apply,Pi.single_apply,mul_ite,e] using v j
  · rintro ⟨hi,r⟩ v hv
    have t := congrFun (LinearMap.mem_ker.mp hv) i
    simpa [op_apply,r,hi,Bracket.bit] using t

theorem loop_either (he : Euler (mat u) (Bracket.bit ∘ d)) (i : ι) :
    head u d i = tail u d i ∨ head u (fun j => !d j) i = tail u (fun j => !d j) i ↔
    ∀ j, mat u i j = 0 := by
  have alt : Euler (mat u) (Bracket.bit ∘ (fun j => !d j)) := by
    have eq : Bracket.bit ∘ (fun j => !d j) = 1 + (Bracket.bit ∘ d) := by
      funext j; exact (show ∀ b : Bool, Bracket.bit (!b) = 1 + Bracket.bit b by decide) _
    have inv : 1 + (1 + (Bracket.bit ∘ d)) = Bracket.bit ∘ d := by
      funext j; exact (show ∀ x : F, 1 + (1 + x) = x by decide) _
    rw [eq,Euler,inv,add_comm]
    exact he
  rw [loop_iff u d he,loop_iff u _ alt]
  cases h : d i <;> simp

variable [DecidableEq ι]

theorem one_site {D : (ι → F) → ℕ} (hd : Presented (mat u) D)
    (x : ι → F) (i : ι) :
    full D x = full D (x + Readings.mask {i}) ↔ ∀ j, mat u i j = 0 := by
  rw [identified_of_presented hd, map_add]
  have cancel : ∀ a b : ι → ι → F, a = a + b ↔ b = 0 := by
    intro a b
    exact ⟨fun h => add_left_cancel (h.symm.trans (add_zero a).symm), fun h => by rw [h,add_zero]⟩
  rw [cancel]
  constructor
  · intro e j
    by_cases h : i = j
    · subst j; exact diagonal_zero u i
    have t := congrFun (congrFun e i) j
    simpa [edges,Readings.mask,Ne.symm h] using t
  · intro h
    funext j k
    change mat u j k * (Readings.mask {i} j - Readings.mask {i} k) = 0
    by_cases a : j = i
    · subst j; rw [h,zero_mul]
    by_cases b : k = i
    · subst k; rw [Arcs.symmetric u j i,h,zero_mul]
    simp [Readings.mask,a,b]

theorem invisible_iff_loop {D : (ι → F) → ℕ} (hd : Presented (mat u) D)
    (he : Euler (mat u) (Bracket.bit ∘ d)) (x : ι → F) (i : ι) :
    full D x = full D (x + Readings.mask {i}) ↔
      head u d i = tail u d i ∨ head u (fun j => !d j) i = tail u (fun j => !d j) i :=
  (one_site u hd x i).trans (loop_either u d he i).symm

/-- If a one-site mistake hides at the baseline, every interlacing site
exposes it with just one more switch, already at the low-bit level. -/
theorem expose {D : (ι → F) → ℕ} (hd : Presented (mat u) D) (x : ι → F) (i j : ι)
    (e : mat u i j = 1) (h : low D x {i} = low D x ∅) :
    low D x {j} ≠ low D x {i,j} := by
  have ne : i ≠ j := by
    rintro rfl; rw [diagonal_zero] at e; contradiction
  have y := congrArg Cut.red (Pairs.at_empty (hd x).valid i j ne)
  have a : graph (mat u) i j = true := by simp [graph,e]
  have w : ∀ b c : Bool, Cut.red (Pairs.weight true b c) = 1 := by decide
  simp only [map_sub,map_add,Pairs.coeff,a,w,Function.comp_apply] at y
  change low D x {i} + low D x {j} - low D x ∅ - low D x {i,j} = 1 at y
  intro k
  rw [h,k,add_comm,add_sub_cancel_right,sub_self] at y
  contradiction

end Knot.Plane
