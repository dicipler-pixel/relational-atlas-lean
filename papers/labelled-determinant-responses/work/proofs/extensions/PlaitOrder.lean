module
public import PlaitTransport
public import Knot.World
@[expose] public section
noncomputable section
namespace Extremal
open Knot.Geometry Knot.FamilyConway
variable {q : ℕ}

theorem rank_visits (C : ClassicalProjection) (e : C.Site ≃ Site q)
    (ht : ∀ i : C.Site, i.val = times (e i)) :
    ∀ i : C.Site, C.projection.visits.left i = (visits q).left (e i) ∧
      C.projection.visits.right i = (visits q).right (e i) := by
  let p := C.projection
  let E := Equiv.prodCongr e (Equiv.refl Bool)
  have hs (x : Site q × Bool) : slot x < Fintype.card C.Site * 2 := by
    rw [Fintype.card_congr e]
    rcases x with ⟨(_|(_|i)),(_|_)⟩ <;> simp [Site,slot,left,right] <;> (try split_ifs) <;> omega
  let S := fun x : C.Site × Bool => (⟨slot (E x),hs _⟩ : Fin (Fintype.card C.Site * 2))
  have hS : Function.Injective S := by
    intro i j h
    exact E.injective (distinct q (congrArg Fin.val h))
  let u := Equiv.ofBijective S ((Fintype.bijective_iff_injective_and_card S).2
    ⟨hS,by simp⟩)
  have move (x : C.Site × Bool) : p.atTime x = stamp (E x) := by
    rcases x with ⟨i,b⟩
    change (if b then i.val.2 else i.val.1) = if b then (times (e i)).2 else (times (e i)).1
    rw [ht]
  have mono : StrictMono (fun k => p.pos (u.symm k)) := by
    intro i j hij
    apply (p.clock.orderIsoOfFin p.size).symm.strictMono
    change p.atTime (u.symm i) < p.atTime (u.symm j)
    rw [move,move]
    apply chronological
    change u (u.symm i) < u (u.symm j)
    simpa only [Equiv.apply_symm_apply] using
      (show u (u.symm i) < u (u.symm j) by simpa using hij)
  have exact_rank (x : C.Site × Bool) : p.pos x = u x := by
    simpa using (mono.apply_eq (x := u x))
  intro i
  exact ⟨congrArg Fin.val (exact_rank (i,false)),congrArg Fin.val (exact_rank (i,true))⟩

theorem first_shade (n : ℕ) (hn : n ≤ q+1) :
    Knot.Regions.shade (visits q) n = (n : ZMod 2) := by
  induction n with
  | zero => simp [Knot.Regions.shade,Knot.Arcs.paint,Knot.Arcs.before]
  | succ n ih =>
    have ex : ∃ i : Site q, (visits q).left i = n := by
      match n with
      | 0 => exact ⟨none,rfl⟩
      | 1 => exact ⟨some none,rfl⟩
      | k+2 => exact ⟨some (some ⟨k,by omega⟩),rfl⟩
    obtain ⟨i,hi⟩ := ex
    have h := Knot.Regions.shade_left (visits q) i
    rw [hi] at h
    rw [h, ih (by omega), Nat.cast_succ]
end Extremal
end
