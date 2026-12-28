module

public import Knot.ContinuousWinding

@[expose] public section


/-! The binary winding integral is homotopy invariant under a moving test point
in the complement of a closed subcurve. If the test point moves horizontally,
even open subcurves have this invariance. -/
noncomputable section
namespace Knot.Winding
open Count Set Filter Topology

variable {f : ℝ → Pt} {p q : Pt} {a b c : ℝ}

def Clear (f : ℝ → Pt) (p : Pt) (a b : ℝ) := ∀ t ∈ Icc a b, f t ≠ p

theorem Clear.sub (h : Clear f p a b) {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) :
    Clear f p x y := fun t ht => h t (Icc_subset_Icc hx hy ht)

theorem Chart.clear (h : Chart f p a b) : Clear f p a b := by
  intro t ht e
  rcases h with h|h|h|h <;> have k := h t ht <;> rw [e] at k <;> exact lt_irrefl _ k

theorem exists_lift (hf : Continuous f) (hab : a ≤ b) (h : Clear f p a b) :
    ∃ g, Lift f p a b g := by
  apply paste hab (fun x y => ∃ g, Lift f p x y g)
  · intro t ht
    obtain ⟨l,u,hl,hu,hw⟩ := local_chart f hf p t (h t ht)
    refine ⟨l,u,hl,hu,fun x y hx hy hxy => ?_⟩
    obtain ⟨_,hc⟩ := (hw x y hx hy hxy).exists
    exact ⟨_,lift_chart hc.charts.1⟩
  · rintro x y z _ _ ⟨g,hg⟩ ⟨k,hk⟩
    obtain ⟨w,hw,_⟩ := merge hg hk
    exact ⟨w,hw⟩

theorem unique (hf : Continuous f) (hab : a ≤ b) (h : Clear f p a b)
    {u v : ℝ → F} (hu : Lift f p a b u) (hv : Lift f p a b v) :
    u b - u a = v b - v a := by
  refine paste hab (fun x y => a ≤ x → y ≤ b → u y - u x = v y - v x) ?_ ?_ le_rfl le_rfl
  · intro t ht
    obtain ⟨l,w,hl,hw,he⟩ := local_chart f hf p t (h t ht)
    refine ⟨l,w,hl,hw,fun x y hx hy hxy ax yb => ?_⟩
    obtain ⟨_,hc⟩ := (he x y hx hy hxy).exists
    exact (hu x y ax yb hxy hc.charts.1).trans (hv x y ax yb hxy hc.charts.1).symm
  · intro x y z xy yz hxy hyz ax zb
    rw [← sub_add_sub_cancel (u z) (u y) (u x),hyz (le_trans ax xy) zb,
      hxy ax (le_trans yz zb),sub_add_sub_cancel]

open Classical in
def wind (f : ℝ → Pt) (p : Pt) (a b : ℝ) : F :=
  if h : ∃ g, Lift f p a b g then h.choose b - h.choose a else 0

theorem wind_lift (hf : Continuous f) (hab : a ≤ b) (h : Clear f p a b)
    {u : ℝ → F} (hu : Lift f p a b u) : wind f p a b = u b - u a := by
  rw [wind,dite_eq_left (show ∃ g, Lift f p a b g from ⟨u,hu⟩)]
  exact unique hf hab h (Exists.choose_spec _) hu

theorem wind_chart (hf : Continuous f) (hab : a ≤ b) (h : Chart f p a b) :
    wind f p a b = cut p (f a) (f b) :=
  (wind_lift hf hab h.clear (lift_chart h)).trans (lift_chart h a b le_rfl le_rfl hab h)

theorem wind_add (hf : Continuous f) (h : Clear f p a c) (hab : a ≤ b) (hbc : b ≤ c) :
    wind f p a b + wind f p b c = wind f p a c := by
  obtain ⟨g,hg⟩ := exists_lift hf (le_trans hab hbc) h
  have h₁ : Lift f p a b g := fun x y hx hy => hg x y hx (le_trans hy hbc)
  have h₂ : Lift f p b c g := fun x y hx hy => hg x y (le_trans hab hx) hy
  rw [wind_lift hf hab (h.sub le_rfl hbc) h₁,wind_lift hf hbc (h.sub hab le_rfl) h₂,
    wind_lift hf (le_trans hab hbc) h hg]; abel

def shift (p q x : Pt) : F := if p.1 < x.1 then tag p x - tag q x else 0

theorem joint_cut (h : Joint f p q a b) (hab : a ≤ b) :
    cut p (f a) (f b) - cut q (f a) (f b) = shift p q (f b) - shift p q (f a) := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  rcases h with h|h|h|h
  · simp only [cut,shift,(h a ha).1,(h a ha).2,(h b hb).1,ite_true]; abel
  · simp [cut,shift,not_lt.mpr (h a ha).1.le,not_lt.mpr (h a ha).2.le,not_lt.mpr (h b hb).1.le]
  · simp [cut,shift,tag,(h a ha).1,(h a ha).2,(h b hb).1,(h b hb).2]
  · simp [cut,shift,tag,not_lt.mpr (h a ha).1.le,not_lt.mpr (h a ha).2.le,
      not_lt.mpr (h b hb).1.le,not_lt.mpr (h b hb).2.le]

theorem local_wind (hf : Continuous f) (hab : a ≤ b) (h : Clear f p a b) :
    ∀ᶠ q in 𝓝 p, Clear f q a b ∧
      wind f p a b - wind f q a b = shift p q (f b) - shift p q (f a) := by
  have glue {x y z : ℝ} {w : Pt} (h₁ : Clear f w x y) (h₂ : Clear f w y z) :
      Clear f w x z := by
    intro t ht
    rcases le_total t y with e|e
    · exact h₁ t ⟨ht.1,e⟩
    · exact h₂ t ⟨e,ht.2⟩
  suffices Clear f p a b ∧ (∀ᶠ q in 𝓝 p, Clear f q a b ∧
      wind f p a b - wind f q a b = shift p q (f b) - shift p q (f a)) from this.2
  refine paste hab (fun x y => Clear f p x y ∧ (∀ᶠ q in 𝓝 p, Clear f q x y ∧
      wind f p x y - wind f q x y = shift p q (f y) - shift p q (f x))) ?_ ?_
  · intro t ht
    obtain ⟨l,u,hl,hu,hw⟩ := local_chart f hf p t (h t ht)
    refine ⟨l,u,hl,hu,fun x y hx hy hxy => ?_⟩
    obtain ⟨_,hc⟩ := (hw x y hx hy hxy).exists
    refine ⟨hc.charts.1.clear,?_⟩
    filter_upwards [hw x y hx hy hxy] with q e
    refine ⟨e.charts.2.clear,?_⟩
    rw [wind_chart hf hxy e.charts.1,wind_chart hf hxy e.charts.2,joint_cut e hxy]
  · rintro x y z xy yz ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨glue u v,?_⟩
    filter_upwards [hu,hv] with q e r
    refine ⟨glue e.1 r.1,?_⟩
    rw [← wind_add hf (glue u v) xy yz, ← wind_add hf (glue e.1 r.1) xy yz,
      add_sub_add_comm,e.2,r.2]; abel

/-- The moving point needs no smoothness and the traversed curve can
self-intersect. For an open piece it suffices to move horizontally. -/
theorem constant_wind (hf : Continuous f) (hab : a ≤ b) {z : ℝ → Pt} (hz : Continuous z)
    (h : ∀ t ∈ Icc (0:ℝ) 1, Clear f (z t) a b)
    (close : f a = f b ∨ ∀ x y, (z x).2 = (z y).2) :
    wind f (z 0) a b = wind f (z 1) a b := by
  refine isPreconnected_Icc.induction₂ (fun x y => wind f (z x) a b = wind f (z y) a b)
    ?_ (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  intro x hx
  have u : Tendsto z (𝓝[Icc (0:ℝ) 1] x) (𝓝 (z x)) := hz.continuousAt.continuousWithinAt
  filter_upwards [u.eventually (local_wind hf hab (h x hx))] with y hy
  apply sub_eq_zero.mp
  rw [hy.2]
  rcases close with he|he
  · rw [he,sub_self]
  · simp [shift,tag,he x y]

end Knot.Winding
