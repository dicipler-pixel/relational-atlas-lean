module

public import Move.CWir

@[expose] public section

/-! The full Alexander equations with one column pinned present the
Alexander module in the universal sense. Assigning generator images
uniquely extends to an equivariant homomorphism into any abelian group
with an automorphism exactly when the crossing equations hold. -/
noncomputable section
namespace Knot.Alex
open Wir
variable {ι : Type} [Fintype ι] (g : Drawing ι) (v : ι → Bool) (r c : ι)
    {G : Type} [Group G] (p : Wirtinger g v r ≃* G)
    {M : Type} [AddCommGroup M] (s : M ≃+ M)

abbrev Test := Character (degree g v r p) (meridian g v r p c) s
abbrev Valid := {x : ι → M // x c = 0 ∧ Law g v r s x}

def sample (f : Test g v r c p s) (i : ι) : M :=
  coordinate (degree_one g v r p c) f (meridian g v r p i)

theorem sample_law (f : Test g v r c p s) : Law g v r s (sample g v r c p s f) := by
  intro i
  have e := congrArg p (crossing g v r i)
  rw [map_mul,map_mul] at e
  change meridian g v r p (top g v r i) * meridian g v r p (left g v r i) =
    meridian g v r p (right g v r i) * meridian g v r p (top g v r i) at e
  have k := congrArg (coordinate (degree_one g v r p c) f) e
  rw [coordinate_mul _ _ _ _ (degree_one g v r p (top g v r i)),
      coordinate_mul _ _ _ _ (degree_one g v r p (right g v r i))] at k
  exact k

def read (f : Test g v r c p s) : Valid g v r c s :=
  ⟨sample g v r c p s f,coordinate_meridian _ f,sample_law _ _ _ _ _ _ f⟩

theorem read_action (f : Test g v r c p s) (z : G) :
    coordinate (degree_one g v r p c) f z =
    act g v r p s (read g v r c p s f).val (read g v r c p s f).property.2 z 0 := by
  let x := read g v r c p s f
  let a := act g v r p s x.val x.property.2
  let u := coordinate (degree_one g v r p c) f
  have h : ∀ t, t ∈ intertwines a u := by
    apply generators g v r p
    intro i t
    unfold u a
    rw [coordinate_mul _ _ _ _ (degree_one g v r p i),act_meridian]
    rfl
  have k : u (z*1) = a z (u 1) := h z 1
  rw [mul_one] at k
  have e : u 1 = 0 := coordinate_one _ _
  rw [e] at k
  exact k

theorem read_inj : Function.Injective (read g v r c p s) := by
  intro f b h
  apply coordinate_ext (degree_one g v r p c)
  intro z
  rw [read_action,read_action _ _ _ _ _ _ b,h]

theorem read_onto : Function.Surjective (read g v r c p s) := by
  intro x
  have hs : ∀ z, act g v r p s x.val x.property.2 (meridian g v r p c) z = s z := by
    intro z
    rw [act_meridian,x.property.1,zero_add]
  refine ⟨induce (act_correct _ _ _ _ _ _ x.property.2) hs,?_⟩
  apply Subtype.ext
  funext i
  unfold read sample
  dsimp only
  rw [coordinate_induce _ _ _ _ (degree_one g v r p i),act_meridian,map_zero,add_zero]

def universal : Test g v r c p s ≃ Valid g v r c s :=
  Equiv.ofBijective (read g v r c p s)
    ⟨read_inj g v r c p s,read_onto g v r c p s⟩

theorem universal_apply (f : Test g v r c p s) (i : ι) :
    (universal g v r c p s f).val i =
      (f.val (Abelianization.of (reduced (degree_one g v r p c) (meridian g v r p i)))).toAdd :=
  rfl

variable {R : Type} [CommRing R] (T : Rˣ)

def scale : R ≃+ R where
  toFun z := T.val * z
  invFun z := T.inv * z
  left_inv z := by dsimp only; rw [← mul_assoc,T.inv_val,one_mul]
  right_inv z := by dsimp only; rw [← mul_assoc,T.val_inv,one_mul]
  map_add' _ _ := mul_add _ _ _

abbrev Solutions := {x : ι → R // x c = 0 ∧ ∀ i,
  T.val * x (if (g.turn i ^^ v i) then incoming g.visits v r i else i) +
  (1-T.val)*x (upper g.visits v r i) =
  x (if (g.turn i ^^ v i) then i else incoming g.visits v r i)}

theorem law_iff (x : ι → R) :
    Law g v r (scale T) x ↔ ∀ i,
    T.val * x (left g v r i) + (1-T.val)*x (top g v r i) = x (right g v r i) := by
  apply forall_congr'
  intro i
  change x (top g v r i) + T.val * x (left g v r i) =
    x (right g v r i) + T.val * x (top g v r i) ↔ _
  rw [← sub_eq_iff_eq_add,sub_mul,one_mul,← add_sub_assoc,add_comm (x (top g v r i))]

def characters : Test g v r c p (scale T) ≃ Solutions g v r c T :=
  (universal g v r c p (scale T)).trans (Equiv.subtypeEquivRight (fun x =>
    and_congr_right (fun _ => law_iff g v r T x)))

end Knot.Alex
