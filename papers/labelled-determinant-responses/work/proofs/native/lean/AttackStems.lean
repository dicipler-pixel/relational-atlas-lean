module
public import Move.CComplement
public import Meridian
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace Knot.Stem
open Knot.Wir Knot.Alex FundamentalGroup

variable {ι : Type} [Fintype ι] (g : Drawing ι) (v : ι → Bool) (r : ι)
variable {G : Type} [Group G]

def Relations (X : ι → G) : Prop := ∀ i,
  X (top g v r i) * X (left g v r i) =
  X (right g v r i) * X (top g v r i)

def Generates (X : ι → G) : Prop :=
  ∀ H : Subgroup G, (∀ i, X i ∈ H) → ∀ a, a ∈ H

theorem common (X : ι → G) (h : Relations g v r X) (u : G) :
    Relations g v r (fun i => u⁻¹ * X i * u) := by
  intro i
  simpa only [mul_assoc,mul_inv_cancel_left] using
    congrArg (fun a => u⁻¹ * a * u) (h i)

theorem constant (x : G) : Relations g v r (fun _ => x) := fun _ => rfl

theorem crossing_conj (X : ι → G) (h : Relations g v r X) (i : ι) :
    ∃ u : G, X i * u = u * X (incoming g.visits v r i) := by
  have e := h i
  unfold left right at e
  split at e
  · exact ⟨X (top g v r i),e.symm⟩
  · refine ⟨(X (top g v r i))⁻¹,?_⟩
    apply mul_left_cancel (a:=X (top g v r i))
    rw [← mul_assoc,e,mul_assoc,
      mul_inv_cancel,mul_one,← mul_assoc,mul_inv_cancel,one_mul]

theorem arc_conj (X : ι → G) (h : Relations g v r X) (k : ℕ) :
    ∃ u : G, X (arc g.visits v r k) * u = u * X (arc g.visits v r 0) := by
  induction k with
  | zero => exact ⟨1,by simp⟩
  | succ k ih =>
    by_cases w : ∃ i, under g.visits v i = k
    · obtain ⟨i,rfl⟩ := w
      obtain ⟨b,hb⟩ := ih
      obtain ⟨a,ha⟩ := crossing_conj g v r X h i
      unfold incoming at ha
      exact ⟨a*b,by rw [arc_after,← mul_assoc,ha,mul_assoc,hb,mul_assoc]⟩
    rw [← arc_step _ _ _ _ fun i e => w ⟨i,e⟩]
    exact ih

theorem all_conj (X : ι → G) (h : Relations g v r X) (i j : ι) :
    ∃ u : G, u⁻¹ * X i * u = X j := by
  obtain ⟨a,ha⟩ := arc_conj g v r X h (under g.visits v i + 1)
  obtain ⟨b,hb⟩ := arc_conj g v r X h (under g.visits v j + 1)
  rw [arc_after] at ha hb
  refine ⟨a*b⁻¹,?_⟩
  rw [mul_inv_rev,inv_inv,mul_assoc,← mul_assoc (X i),ha,← mul_assoc,
    mul_assoc b,inv_mul_cancel_left,← hb,mul_assoc,mul_inv_cancel,mul_one]

omit [Fintype ι] in
theorem constant_misses (x : G) (h : ∃ y : G, x * y ≠ y * x) :
    ¬ Generates (fun _ : ι => x) := by
  obtain ⟨y,hy⟩ := h
  intro gen
  let S : Subgroup G := {
    carrier := {z | x * z = z * x}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb
      change x * a = a * x at ha
      change x * b = b * x at hb
      change x * (a*b) = (a*b)*x
      rw [← mul_assoc,ha,mul_assoc,hb,mul_assoc]
    inv_mem' := by
      intro a ha
      change x * a = a * x at ha
      change x * a⁻¹ = a⁻¹ * x
      apply mul_left_cancel (a:=a)
      rw [← mul_assoc,← ha,mul_assoc,
        mul_inv_cancel,mul_one,← mul_assoc,mul_inv_cancel,one_mul] }
  exact hy (gen S (fun _ => rfl) y)

variable {Y : Type} [TopologicalSpace Y] {x y : Y}

/-- The loop starts at x, follows p, travels around m, and retraces p. -/
def based (p : Path x y) (m : Path y y) : FundamentalGroup Y x :=
  fromPath (.mk (p.trans (m.trans p.symm)))

theorem prepend (p : Path x y) (m : Path y y) (u : Path x x) :
    based (u.trans p) m = (fromPath (.mk u))⁻¹ * based p m * fromPath (.mk u) := by
  change fromPath _ = fromPath ((Path.Homotopic.Quotient.mk u).trans
    ((Path.Homotopic.Quotient.mk (p.trans (m.trans p.symm))).trans
    (Path.Homotopic.Quotient.mk u).symm))
  apply congrArg fromPath
  rw [Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

/-- Independent basing can collapse a noncentral marking while retaining every
crossing relation, even when the local geometric loops are kept unchanged. -/
theorem collapse {z : ι → Y} (p : ∀ i, Path x (z i)) (m : ∀ i, Path (z i) (z i))
    (h : Relations g v r (fun i => based (p i) (m i)))
    (bad : ∃ y : FundamentalGroup Y x, based (p r) (m r) * y ≠ y * based (p r) (m r)) :
    ∃ p' : ∀ i, Path x (z i),
      Relations g v r (fun i => based (p' i) (m i)) ∧
      ¬ Generates (fun i => based (p' i) (m i)) := by
  have q (i : ι) : ∃ w : Path x (z i), based w (m i) = based (p r) (m r) := by
    obtain ⟨u,hu⟩ := all_conj g v r _ h i r
    obtain ⟨a,ha⟩ := Path.Homotopic.Quotient.mk_surjective u.toPath
    have e : fromPath (.mk a) = u := congrArg fromPath ha
    exact ⟨a.trans (p i),by rw [prepend,e]; exact hu⟩
  choose p' hp using q
  refine ⟨p',?_⟩
  rw [show (fun i => based (p' i) (m i)) = (fun _ => based (p r) (m r)) from funext hp]
  exact ⟨constant _ _ _ _,constant_misses _ bad⟩

end Knot.Stem
