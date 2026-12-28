module

public import Knot.Response
public import Knot.Family

@[expose] public section


/-! Sharpness on the family with two distinguished vertices. -/
noncomputable section
namespace Knot.Sharp
open Count Family Module
abbrev Sites (ι : Type) := Option (Option ι)
variable (ι : Type) [Fintype ι]

/-- Two independent output coordinates determine the entire image. -/
theorem rank_two (u : ι) : rho (A ι) = 2 := by
  let a : Sites ι := none
  let b : Sites ι := some none
  let c : Sites ι := some (some u)
  have row (x : Sites ι → F) (j : Sites ι) :
      adj (A ι) x j = A ι j c * adj (A ι) x a + A ι j a * adj (A ι) x c := by
    have coeff (k : Sites ι) :
        A ι j k = A ι j c * A ι a k + A ι j a * A ι c k := by
      rcases j with (_|(_|j)) <;> rcases k with (_|(_|k)) <;>
        simp only [a,c,A,one_mul,zero_mul,mul_one,mul_zero,zero_add,add_zero,Cut.bit_add]
    change (∑ k, A ι j k * x k) = A ι j c * (∑ k, A ι a k * x k) +
      A ι j a * (∑ k, A ι c k * x k)
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [coeff k, add_mul, mul_assoc, mul_assoc]
  have inj : Function.Injective (project (A ι) a c) := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ eq
    change (adj (A ι) x a, adj (A ι) x c) = (adj (A ι) y a, adj (A ι) y c) at eq
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    apply Subtype.ext
    change adj (A ι) x = adj (A ι) y
    funext j
    rw [row x j,row y j,e,f]
  apply Nat.le_antisymm
  · simpa only [rho,finrank_prod,finrank_self, Nat.reduceAdd] using
      LinearMap.finrank_le_finrank_of_injective inj
  · exact two_le (hz ι a) (hz ι c) rfl rfl

theorem ker_const (u : ι) (x : Sites ι → F) (hx : x ∈ (edges (A ι)).ker) :
    ∀ j, x j = x none := by
  have e (i j : Sites ι) (one : A ι i j = 1) : x i = x j := by
    have k := congrFun (congrFun (LinearMap.mem_ker.mp hx) i) j
    change A ι i j * (x i - x j) = 0 at k
    rw [one, one_mul] at k
    exact sub_eq_zero.mp k
  rintro (_|(_|j))
  · rfl
  · exact (e (some none) (some (some u)) rfl).trans (e _ none rfl)
  · exact e _ none rfl

theorem block_one (u : ι) : blocks (A ι) = 1 := by
  let pr : (edges (A ι)).ker →ₗ[F] F :=
    { toFun := fun x => x.val none
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective pr := by
    intro x y h
    apply Subtype.ext
    funext i
    exact (ker_const ι u _ x.property i).trans
      ((show x.val none = y.val none from h).trans (ker_const ι u _ y.property i).symm)
  apply Nat.le_antisymm
  · simpa only [blocks,finrank_self] using LinearMap.finrank_le_finrank_of_injective inj
  · exact one_le _ none

theorem equality (u : ι) : cost (A ι) = Fintype.card (Sites ι) - 3 := by
  unfold cost
  rw [rank_two ι u,block_one ι u]
  exact (Nat.sub_sub _ 2 1)

/-- This version only uses the quaternary identities and global mirror symmetry.
The role of the latter is confined to a single connected block. -/
theorem equality_from_valid [DecidableEq ι] (u : ι) (D : (Sites ι → F) → ℕ)
    (hv : Readings.Valid (A ι) (Bracket.code ∘ D)) (mir : ∀ x, D (1 - x) = D x)
    (x : Sites ι → F) :
    Nat.card (compatible (Response.full D) (Response.low D) x) =
      2 ^ (Fintype.card (Sites ι) - 3) := by
  have hid : Response.Identified (A ι) D := by
    intro y z
    refine ⟨Response.edges_of_full hv y z,fun he => ?_⟩
    have eq := ker_const ι u (y-z) (LinearMap.sub_mem_ker_iff.mpr he)
    have two : ∀ a : F, a = 0 ∨ a = 1 := by decide
    rcases two ((y-z) none) with e | e
    · have yz : y-z = 0 := funext fun i => (eq i).trans e
      rw [sub_eq_zero.mp yz]
    · funext s
      have yz : y + Readings.mask s = 1 - (z + Readings.mask s) := by
        funext i
        exact (show ∀ a b c : F, a - b = 1 → a + c = 1 - (b+c) by decide)
          (y i) (z i) (Readings.mask s i) ((eq i).trans e)
      unfold Response.full
      rw [yz, mir]
  rw [Response.count_from_laws (A ι) (p ι) D (hs ι) (hz ι) (hp ι) hv hid, equality ι u]

end Knot.Sharp
