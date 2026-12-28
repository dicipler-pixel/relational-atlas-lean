module

public import Knot.WirRows
public import Knot.WirMatrix

@[expose] public section


/-! Delete any one crossing-row and any one arc-column. All the
remaining equations together recover the omitted crossing equation.
The difference between pinning a given arc and pinning the seam
is a constant translation of colors. -/
noncomputable section
namespace Knot.Wir
open Conway FoxColor Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] (g : Drawing ι) (v : ι → Bool) (r c : ι)
variable {R : Type} [CommRing R]

abbrev Kernel (R : Type) [CommRing R] :=
  {x : Key r → R // (fox g.visits v r c).map (fun z : ℤ => (z : R)) *ᵥ x = 0}

def pin (x : Key r → R) (k : ℕ) :=
  readArc g.visits v r c x k - readArc g.visits v r c x 0

def coordinates (y : ℕ → R) (j : Key r) :=
  y (under g.visits v (column r c j) + 1) - y (under g.visits v c + 1)

theorem read_coordinates {y : ℕ → R} (a : Along g.visits v y) (k : ℕ) :
    readArc g.visits v r c (coordinates g v r c y) k =
      y k - y (under g.visits v c + 1) := by
  have e (i : ι) : extend r c (coordinates g v r c y) i =
      y (under g.visits v i + 1) - y (under g.visits v c + 1) := by
    by_cases t : i = c
    · rw [t,extend_zero,sub_self]
    have h : Equiv.swap r c i ≠ r := by
      simpa [Equiv.swap_apply_eq_iff] using t
    simp [extend,h,coordinates,column]
  rw [readArc,e,along_recover g.visits v r a]

theorem left_inv (x : Key r → R) :
    coordinates g v r c (pin g v r c x) = x := by
  funext i
  simp only [coordinates,pin,readArc,arc_after,extend_zero,extend_column]
  abel

theorem right_inv {y : ℕ → R} (h : Valid g.visits v y) :
    pin g v r c (coordinates g v r c y) = y := by
  funext k
  have a := ((valid_iff g.visits v y).mp h).2.1
  rw [pin,read_coordinates g v r c a,read_coordinates g v r c a,h.zero]
  abel

theorem forward (x : Kernel g v r c R) :
    Valid g.visits v (pin g v r c x.val) := by
  have a : Along g.visits v (readArc g.visits v r c x.val) := along_arc _ _ _ _
  have e := restore v g r a ((kernel_iff g.visits v r c x.val).mp x.property)
  apply (valid_iff _ _ _).mpr
  refine ⟨sub_self _,⟨?_,?_,?_⟩,?_⟩
  · intro k h
    rw [pin,pin,a.gap k h]
  · intro k h
    rw [pin,pin,a.close k h]
  · intro i
    rw [pin,pin,a.same i]
  · intro i
    have b := e i
    unfold Rule at b ⊢
    simp only [pin]
    rw [sub_add_sub_comm,sub_add_sub_comm (readArc _ _ _ _ _ (over _ _ i)),b]

theorem backward (y : Colors g.visits v R) :
    (fox g.visits v r c).map (fun z : ℤ => (z : R)) *ᵥ coordinates g v r c y.val = 0 := by
  obtain ⟨_,a,e⟩ := (valid_iff _ _ _).mp y.property
  apply (kernel_iff _ _ _ _ _).mpr
  intro i _
  have b := e i
  unfold Rule at b ⊢
  simp only [read_coordinates g v r c a]
  rw [sub_add_sub_comm,sub_add_sub_comm (y.val (over _ _ i)),b]

def kernelEquiv (R : Type) [CommRing R] :
    Kernel g v r c R ≃ Colors g.visits v R where
  toFun x := ⟨pin g v r c x.val,forward g v r c x⟩
  invFun y := ⟨coordinates g v r c y.val,backward g v r c y⟩
  left_inv x := Subtype.ext (left_inv g v r c x.val)
  right_inv y := Subtype.ext (right_inv g v r c y.property)

theorem kernel_card (R : Type) [CommRing R] :
    Nat.card {x : {i : ι // i ≠ r} → R //
      (fox g.visits v r c).map (fun z : ℤ => (z : R)) *ᵥ x = 0} =
      Nat.card (Colors g.visits v R) :=
  Nat.card_congr (kernelEquiv g v r c R)

end Knot.Wir
