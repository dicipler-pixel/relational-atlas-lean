module

public import Knot.DehnColor
public import Knot.IndexInc

@[expose] public section


/-! The signed dual jumps are exactly the circulation space modulo m.
Orthogonality is a telescoping identity on the single traversal. -/
noncomputable section
namespace Knot.Dehn
open Conway Arcs Plane FoxColor Matrix Finset
open scoped Plane
variable {ι : Type} [Fintype ι] (p : Visits ι) (d : ι → Bool) {R : Type} [CommRing R]

theorem by_visits (u : ℕ → R) (gap : ∀ k, Gap p k → u k = u (k+1))
    (cl : ∀ k, Past p k → u k = u 0) :
    ∑ i, ((u (p.left i) - u (p.left i+1)) + (u (p.right i) - u (p.right i+1))) = 0 := by
  let n := univ.sup p.right + 1
  have past : Past p n := fun i => Nat.lt_succ_of_le (le_sup (f := p.right) (mem_univ i))
  let f (k : ℕ) := u k - u (k+1)
  let hit (k : ℕ) (i : ι) := (if p.left i = k then f k else 0) +
      (if p.right i = k then f k else 0)
  have step (k : ℕ) : ∑ i, hit k i = f k := by
    rcases visit_or_gap p k with h|⟨i,e⟩
    · have a : f k = 0 := sub_eq_zero.mpr (gap k h)
      simp [hit,a]
    rw [sum_eq_single i]
    · have lt := p.ordered i
      rcases e with rfl|rfl
      · simp [hit,ne_of_gt lt]
      · simp [hit,ne_of_lt lt]
    · intro j _ hj
      obtain ⟨a,b,c,w⟩ := apart p j i hj
      rcases e with rfl|rfl <;> simp_all only [hit,ite_false,add_zero,ne_eq]
    · simp
  have h : ∑ k ∈ range n, ∑ i, hit k i = 0 := by
    simp_rw [step]
    exact (sum_range_sub' u n).trans (sub_eq_zero.mpr (cl n past).symm)
  rw [sum_comm] at h
  refine Eq.trans (sum_congr rfl (fun i _ => ?_)) h
  have l := (p.ordered i).trans (past i)
  simp [hit,sum_add_distrib,sum_ite_eq,mem_range,l,past i,f]

def alt (R : Type) [CommRing R] (k : ℕ) : R :=
  if Regions.color p (k,true) = 0 then 1 else -1

theorem flip {a b : ℕ} (h : Regions.shade p b = Regions.shade p a + 1) :
    alt p R b = -alt p R a := by
  have aux : ∀ z : Count.F, z + 1 + 1 = 0 ↔ z + 1 ≠ 0 := by decide
  simp only [alt,Regions.color,Bracket.bit,ite_true,h,aux]
  by_cases e : Regions.shade p a + 1 = 0 <;> simp [e]

variable (g : Drawing ι)

theorem opp (i : ι) : alt g.visits R (g.visits.right i) = -alt g.visits R (g.visits.left i) :=
  flip _ (Regions.opposite_shade g.visits (choice g) g.euler i)

def signed (x : ι → R) (i : ι) := -alt p R (p.left i) * x i

theorem orthogonal (x : Pot g.visits (choice g) R) (y : Pot g.visits (dual (choice g)) R) :
    jump g.visits (choice g) x ⬝ᵥ signed g.visits (jump g.visits (dual (choice g)) y) = 0 := by
  let u := fun k => alt g.visits R k * arc g.visits (choice g) x k *
    arc g.visits (dual (choice g)) y k
  have gap (k : ℕ) (h : Gap g.visits k) : u k = u (k+1) := by
    have eq := g.shade_ok _ _ (.gap k true h)
    change Regions.color _ _ = Regions.color _ _ at eq
    simp only [u,alt,eq,linked _ _ x (.gap k h),linked _ _ y (.gap k h)]
  have cl (k : ℕ) (h : Past g.visits k) : u k = u 0 := by
    simp only [u,linked _ _ x (.close k h),arc_zero,mul_zero,zero_mul]
  have s := by_visits g.visits u gap cl
  apply neg_eq_zero.mp
  apply Eq.trans _ s
  unfold dotProduct
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨a,b⟩ := pair_arc _ _ x i
  obtain ⟨c,e⟩ := pair_arc _ _ y i
  have l := flip (R:=R) _ (Regions.shade_left g.visits i)
  have r := flip (R:=R) _ (Regions.shade_right g.visits i)
  simp only [signed,jump,u,l,r,opp g i,a,b,c,e]
  cases h : choice g i <;> simp [dual,h] <;> ring

theorem incidence_jump (x : Pot p d R) :
    ((incidence p d).map (fun z : ℤ => (z : R)))ᵀ *ᵥ x = jump p d x := by
  have eval (v : Component p d) :
      (∑ i : Row p d, (if i.val = v then (1:R) else 0) * x i) = value p d x v := by
    by_cases h : v ≠ vertex p d 0
    · rw [sum_eq_single (⟨v,h⟩ : Row p d)]
      · simp [value,h]
      · intro i _ ne
        have z : i.val ≠ v := fun e => ne (Subtype.ext e)
        simp [z]
      · simp
    · have e := not_not.mp h
      subst v
      simp [value, fun i : Row p d => i.property]
  funext i
  change _ = value p d x (Plane.head p d i) - value p d x (Plane.tail p d i)
  rw [← eval, ← eval]
  simp only [mulVec,dotProduct,transpose_apply,Matrix.map_apply,incidence,Goeritz.incidence,
    of_apply,Int.cast_sub,apply_ite Int.cast,Int.cast_one,Int.cast_zero,sub_mul,sum_sub_distrib]

theorem dual_kernel (y : Pot g.visits (dual (choice g)) R) :
    (incidence g.visits (choice g)).map (fun z : ℤ => (z : R)) *ᵥ
      signed g.visits (jump g.visits (dual (choice g)) y) = 0 := by
  funext j
  have e := orthogonal g (Pi.single j (1:R)) y
  rw [← incidence_jump,mulVec_transpose,← dotProduct_mulVec,single_dotProduct,one_mul] at e
  exact e

end Knot.Dehn
