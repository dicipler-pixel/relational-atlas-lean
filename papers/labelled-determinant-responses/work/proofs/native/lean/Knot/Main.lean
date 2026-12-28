module

public import Knot.Components
public import Knot.Universal
public import Knot.Sharp
public import Knot.Evaluation
public import Knot.FamilyConway
public import Knot.Decoder

@[expose] public section


/-!
# Reconstruction, exact cost and sharpness

These statements concern the labelled determinant response and an explicitly
defined finite presentation. The passage from a topological knot diagram to
such a presentation is an external mathematical input.
-/
noncomputable section
namespace Knot
open Count Response

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : ι → ι → F} {D : (ι → F) → ℕ} {p : ι → F}

/-- Apply integer skein data, mirror normalization and the graph evaluation
at every starting vector to get a presentation. -/
theorem of_conway
    (v : ∀ x, Conway.Data (graph A) (sign x) (full D x))
    (br : ∀ x s, (↑(full D x s) : ℤ)^2 =
      Bracket.squared (graph A) (Bracket.switched (sign x) s)) :
    Presented A D :=
  fun x => ⟨Conway.valid (v x), br x⟩

/-- One untouched site. The output is the whole labelled function. -/
theorem reconstruction (hd : Presented A D) (r : ι) (x : ι → F) :
    Decoder.decode r (Decoder.restrict r (Bracket.code ∘ full D x)) = full D x :=
  Decoder.correct (hd x) r

theorem count_tables (hp : Cut.Completion A p) (hd : Presented A D) (x : ι → F) :
    Nat.card (Universal.compatible (low D x)) =
      2 ^ (Fintype.card ι - rho A - Nat.card (Components.Component A)) := by
  rw [Universal.count hp hd, Components.cost_eq]

/-- An exact cardinality gives both directions for fixed-length binary encoding. -/
theorem bits_iff {S : Type} {k : ℕ} (h : Nat.card S = 2^k) (l : ℕ) :
    Nonempty (S ↪ (Fin l → F)) ↔ k ≤ l := by
  have : Finite S := (Nat.card_pos_iff.mp (show 0 < Nat.card S by
    rw [h]; exact pow_pos (by decide) _)).2
  let _ := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card] at h
  have c : Fintype.card (Fin l → F) = 2^l := by
    simp [F, ZMod.card]
  rw [← Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ)), ← h, ← c]
  exact ⟨fun ⟨f⟩ => Fintype.card_le_of_injective f f.injective,
    Function.Embedding.nonempty_of_card_le⟩

theorem optimal_bits (hp : Cut.Completion A p) (hd : Presented A D) (x : ι → F) (l : ℕ) :
    Nonempty (↥(Universal.compatible (low D x)) ↪ (Fin l → F)) ↔
      Fintype.card ι - rho A - Nat.card (Components.Component A) ≤ l :=
  bits_iff (count_tables hp hd x) l

theorem upper_bits (hp : Cut.Completion A p) (hd : Presented A D) (x : ι → F) :
    Nonempty (↥(Universal.compatible (low D x)) ↪ (Fin (Fintype.card ι - 3) → F)) :=
  (bits_iff (Universal.count hp hd x) _).mpr (bound A (Universal.symmetric hd)
    (Universal.loopless hd))

abbrev Site (m : ℕ) := FamilyConway.Site (m+1)
def magnitude (m : ℕ) := Witness.D (Fin (m+1))

/-- The examples meet the same integer interface as the decoder. -/
theorem family_presented (m : ℕ) : Presented (Family.A (Fin (m+1))) (magnitude m) :=
  of_conway (fun x => FamilyConway.witness x)
    (fun x => (Evaluation.presented (Fin (m+1)) x).bracket)

/-- Every n=m+3 has an explicit family attaining the universal upper bound
over each of its attainable low-bit records. No input hypotheses. -/
theorem sharp (m : ℕ) (x : Site m → F) :
    Fintype.card (Site m) = m+3 ∧
    Nat.card (Universal.compatible (low (magnitude m) x)) = 2^m ∧
    ∀ l : ℕ, Nonempty (↥(Universal.compatible (low (magnitude m) x)) ↪ (Fin l → F)) ↔
      m ≤ l := by
  have card : Fintype.card (Site m) = m+3 := by simp [Site, FamilyConway.Site]
  have cnt : Nat.card (Universal.compatible (low (magnitude m) x)) = 2^m := by
    rw [Universal.count (Family.hp _) (family_presented m), Sharp.equality _ (0 : Fin (m+1))]
    change 2 ^ (Fintype.card (Site m) - 3) = _
    rw [card, Nat.add_sub_cancel]
  exact ⟨card,cnt,bits_iff cnt⟩

end Knot
