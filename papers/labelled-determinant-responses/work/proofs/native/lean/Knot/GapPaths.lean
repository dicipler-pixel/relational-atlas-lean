module

public import Knot.AxisIsolation
public import Knot.ContinuousCorridor
public import Knot.Seam
public import Knot.CrossingSector

@[expose] public section


/-! Each open parameter interval between successive visits carries two
consistent sides. A common point of two side sectors joins their markers
through the actual complement. -/
noncomputable section
namespace Knot.Geometry.Projection
open Winding Filter Set Topology Crossing
variable (p : Projection)

def lower (k : ℕ) := if k = 0 then 0 else p.time (k-1)
def upper (k : ℕ) := if k < Fintype.card p.Site * 2 then p.time k else 1
def slot (k : ℕ) := Ioo (p.lower k) (p.upper k)

theorem slot_nonempty (k : ℕ) (hk : k ≤ Fintype.card p.Site * 2) :
    p.lower k < p.upper k := by
  obtain ⟨t,h,a,b⟩ := p.between k hk
  apply lt_trans (b:=t)
  · unfold lower
    split
    · exact h.1
    exact a _ (by omega)
  · unfold upper
    split
    · exact b _ le_rfl (by assumption)
    exact h.2

theorem slot_solo (k : ℕ) (hk : k ≤ Fintype.card p.Site * 2) {t : ℝ} (h : t ∈ p.slot k) :
    Solo p.f t := by
  have ha : 0 ≤ p.lower k := by
    unfold lower
    split
    · exact le_rfl
    exact (p.interior (k-1) (by omega)).1.le
  have hb : p.upper k ≤ 1 := by
    unfold upper
    split
    · exact (p.interior k (by assumption)).2.le
    exact le_rfl
  apply p.solo k hk (ha.trans_lt h.1) (h.2.trans_le hb)
  · intro j hj
    apply lt_of_le_of_lt _ h.1
    rw [lower,ite_eq_right (by omega : k ≠ 0)]
    rcases (show j ≤ k-1 by omega).eq_or_lt with e|e
    · rw [e]
    exact (p.trace.increasing _ _ e (by omega)).le
  · intro j hj e
    apply lt_of_lt_of_le h.2
    rw [upper,ite_eq_left (hj.trans_lt e)]
    rcases hj.eq_or_lt with z|z
    · rw [z]
    exact (p.trace.increasing _ _ z e).le

theorem approach_left {j : ℕ} (hj : j < Fintype.card p.Site * 2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), p.time j + (-1) * h ∈ p.slot j := by
  have hx := p.slot_nonempty j hj.le
  rw [upper,ite_eq_left hj] at hx
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx)] with h hh
  rw [slot,upper,ite_eq_left hj]
  exact ⟨by linarith [hh.2],by linarith [hh.1]⟩

theorem approach_right {j : ℕ} (hj : j < Fintype.card p.Site * 2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), p.time j + 1 * h ∈ p.slot (j+1) := by
  have hx := p.slot_nonempty (j+1) hj
  have e : p.lower (j+1) = p.time j := by simp [lower]
  rw [e] at hx
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx)] with h hh
  rw [slot,e]
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

variable {p : Projection} {w : ℝ} {D : ℝ → Pt}

/-- Conditions on the sheared projection. They will be derived from
the original tangent field. -/
structure Frame (p : Projection) (w : ℝ) (D : ℝ → Pt) : Prop where
  cont : Continuous D
  reg : ∀ t, D t ≠ 0
  sec : ∀ t, Secant (p.sheared w).f t (D t)
  per : Function.Periodic (p.sheared w).f 1
  dper : Function.Periodic D 1
  trans : ∀ i : p.Site, cross (D i.val.1) (D i.val.2) ≠ 0

def Touch (p : Projection) (w : ℝ) (D : ℝ → Pt) (k : ℕ) (x : Bool) (l : ℕ) (y : Bool) :=
  ∃ t ∈ p.slot k, ∃ u ∈ p.slot l,
    (slice (p.sheared w).f D x t ∩ slice (p.sheared w).f D y u).Nonempty

theorem connected_side (H : Frame p w D) {k : ℕ} (hk : k ≤ Fintype.card p.Site * 2)
    {t u : ℝ} (ht : t ∈ p.slot k) (hu : u ∈ p.slot k) {x y : Pt} {b : Bool}
    (hx : x ∈ slice (p.sheared w).f D b t) (hy : y ∈ slice (p.sheared w).f D b u) :
    Route (p.sheared w).f x y := by
  let c := Corridor.regular (I:=p.slot k) (p.sheared w).continuous H.cont
    (fun _ ht => p.solo_shear w (p.slot_solo k hk ht)) (fun t _ => H.reg t)
    (fun t _ => H.sec t) b
  exact c.join isPreconnected_Ioo ht hu hx hy

theorem sample_mem (s : Samples (p.sheared w)) (k : ℕ) (hk : k ≤ Fintype.card p.Site * 2) :
    s.time k ∈ p.slot k := by
  constructor
  · unfold lower
    split
    · exact (s.inside k hk).1
    exact s.after k hk (k-1) (by omega)
  · unfold upper
    split
    · exact s.before k hk k le_rfl (by assumption)
    exact (s.inside k hk).2

theorem connect (H : Frame p w D) {s : Samples (p.sheared w)} {ε : ℝ}
    (inSide : ∀ k, k ≤ Fintype.card p.Site * 2 → ∀ b,
      s.sides ε k b ∈ slice (p.sheared w).f D b (s.time k))
    {k l : ℕ} {x y : Bool}
    (hk : k ≤ Fintype.card p.Site * 2) (hl : l ≤ Fintype.card p.Site * 2)
    (h : Touch p w D k x l y) :
    Route (p.sheared w).f (s.sides ε k x) (s.sides ε l y) := by
  obtain ⟨t,ht,u,hu,_,a,b⟩ := h
  exact (connected_side H hk (sample_mem s k hk) ht (inSide k hk x) a).trans
    (connected_side H hl hu (sample_mem s l hl) b (inSide l hl y))

theorem seam_touch (H : Frame p w D) (b : Bool) :
    Touch p w D (Fintype.card p.Site * 2) b 0 b := by
  let n := Fintype.card p.Site * 2
  have ha : 0 < p.upper 0 := by simpa [lower] using p.slot_nonempty 0 (Nat.zero_le _)
  have hb : p.lower n < 1 := by simpa [upper,n] using p.slot_nonempty n le_rfl
  have clean : ∀ t ∈ Ioo (0:ℝ) 1, (p.sheared w).f t ≠ (p.sheared w).f 0 :=
    fun t ht => (shear_injective w).ne (p.seam t ht)
  have e := seam_contact (p.sheared w).continuous H.cont H.per H.dper clean (H.reg 0) (H.sec 0) b
  obtain ⟨t,ht,h⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ha)).and e).exists
  obtain ⟨u,hu,a⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hb)).and h).exists
  exact ⟨u,by simpa [slot,upper,n] using hu,t,by simpa [slot,lower] using ht,
    by rw [inter_comm]; exact a⟩

end Knot.Geometry.Projection
