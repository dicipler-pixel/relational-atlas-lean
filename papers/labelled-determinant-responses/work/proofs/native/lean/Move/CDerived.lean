module

public import Move.CCharacters

@[expose] public section

/-! For a single cyclic component every meridian has the same
abelianization. Its class freely generates the abelianization and the
degree-zero kernel is precisely the derived subgroup. Consequently the
module itself can be defined from the group and a marked element. -/
noncomputable section
namespace Knot.Alex
open Wir
variable {ι : Type} [Fintype ι] (g : Drawing ι) (v : ι → Bool) (r : ι)
    {G : Type} [Group G] (p : Wirtinger g v r ≃* G)

def ab (i : ι) := Abelianization.of (meridian g v r p i)

theorem ab_crossing (i : ι) : ab g v r p (incoming g.visits v r i) = ab g v r p i := by
  have e := congrArg (fun x => Abelianization.of (p x)) (crossing g v r i)
  simp only [map_mul] at e
  rw [mul_comm (Abelianization.of (p (gen g v r (top g v r i))))] at e
  have k : ab g v r p (left g v r i) = ab g v r p (right g v r i) := mul_right_cancel e
  unfold left right at k
  split at k
  · exact k
  · exact k.symm

theorem ab_arc (k : ℕ) :
    ab g v r p (arc g.visits v r k) = ab g v r p (arc g.visits v r 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : ∃ i, under g.visits v i = k
    · obtain ⟨i,rfl⟩ := h
      rw [arc_after,← ab_crossing g v r p i]
      exact ih
    rw [← arc_step _ _ _ _ (fun i e => h ⟨i,e⟩)]
    exact ih

theorem ab_same (i j : ι) : ab g v r p i = ab g v r p j := by
  have a := ab_arc g v r p (under g.visits v i + 1)
  have b := ab_arc g v r p (under g.visits v j + 1)
  rw [arc_after] at a b
  exact a.trans b.symm

theorem ab_pow (c : ι) (z : G) :
    Abelianization.of z = ab g v r p c ^ (degree g v r p z).toAdd := by
  let f := (zpowersHom _ (ab g v r p c)).comp (degree g v r p)
  have h : ∀ a, a ∈ Abelianization.of.eqLocus f := by
    apply generators g v r p
    intro i
    change ab g v r p i = ab g v r p c ^ (degree g v r p (meridian g v r p i)).toAdd
    rw [degree_one,ab_same _ _ _ _ i c]
    simp
  exact h z

theorem degree_ker : (degree g v r p).ker = commutator G := by
  apply le_antisymm _ (Abelianization.commutator_subset_ker _)
  intro z hz
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,ab_pow g v r p r z,MonoidHom.mem_ker.mp hz]
  simp

def cyclic (c : ι) : Abelianization G ≃* Multiplicative ℤ where
  toFun := Abelianization.lift (degree g v r p)
  invFun := zpowersHom _ (ab g v r p c)
  left_inv x := by
    induction x using QuotientGroup.induction_on with
    | _ z => exact (ab_pow g v r p c z).symm
  right_inv x := by
    rw [zpowersHom_apply,map_zpow,ab,Abelianization.lift_apply_of,degree_one]
    apply Multiplicative.toAdd.injective
    simp
  map_mul' _ _ := map_mul _ _ _

variable {M : Type} [AddCommGroup M] (s : M ≃+ M)

abbrev Derived (G : Type) [Group G] := Abelianization (commutator G)

def shift (m : G) : Derived G ≃* Derived G :=
  MulEquiv.abelianizationCongr (MulAut.conjNormal (H:=commutator G) m)

def Probe (m : G) := {f : Derived G →* Multiplicative M //
  ∀ x, (f (shift m x)).toAdd = s (f x).toAdd}

theorem probes_eq (d : G →* Multiplicative ℤ) (m : G) (h : d.ker = commutator G) :
    Probe s m = Character d m s := by
  let family := fun (H : Subgroup G) [H.Normal] =>
    {f : Abelianization H →* Multiplicative M //
      ∀ x, (f (MulEquiv.abelianizationCongr (MulAut.conjNormal (H:=H) m) x)).toAdd = s (f x).toAdd}
  change family (commutator G) = family d.ker
  exact congrArg (fun H : {H : Subgroup G // H.Normal} => @family H.val H.property)
    (show (⟨commutator G,inferInstance⟩ : {H : Subgroup G // H.Normal}) =
      ⟨d.ker,inferInstance⟩ from Subtype.ext h.symm)

def present (c : ι) : Probe s (meridian g v r p c) ≃ Valid g v r c s :=
  (Equiv.cast (probes_eq s _ _ (degree_ker g v r p))).trans (universal g v r c p s)

def scalarPresent (c : ι) {R : Type} [CommRing R] (T : Rˣ) :
    Probe (scale T) (meridian g v r p c) ≃ Solutions g v r c T :=
  (Equiv.cast (probes_eq (scale T) _ _ (degree_ker g v r p))).trans (characters g v r c p T)

end Knot.Alex
