module

public import Knot.ContinuousAtlas
public import Knot.World

@[expose] public section


/-! Winding around the whole curve and around the subloops between
double visits gives all binary face records. The spherical count and
the decoder therefore follow from the continuous geometric data. -/
noncomputable section
namespace Knot.Geometry.Atlas
open Count Winding

variable {ι : Type} [Fintype ι] {g : Geometry.Trace ι} (d : Atlas g)

def blend (u v : F) (x : ι → F) (z : ℕ × Bool) : F :=
  u + d.whole z * v + ∑ i, d.part i z * x i

theorem blended (u v : F) (x : ι → F) :
    Regions.Coloring g.visits d.turn (d.blend u v x) := by
  intro z w h
  simp only [blend,d.whole_coloring z w h,fun i => d.part_coloring i z w h]

theorem blend_side (u v : F) (x : ι → F) (k : ℕ) (hk : k ≤ Fintype.card ι * 2) :
    Regions.side (d.blend u v x) k = Arcs.paint g.visits v x k := by
  have e := d.whole_side k hk
  have h := d.part_side k hk
  unfold Regions.side at e h ⊢
  simp only [blend,Arcs.paint,Arcs.before]
  rw [add_add_add_comm,← Finset.sum_add_distrib,add_add_add_comm,← add_mul,e,one_mul,
    show u+u=0 from (show ∀ t : F, t+t=0 by decide) u,zero_add]
  exact congrArg (v+·) (Finset.sum_congr rfl (fun i _ => by rw [← add_mul,h i]))

theorem records : Function.Surjective (Regions.record g.visits d.turn) := by
  rintro ⟨a,b,x⟩
  let v := a + b
  let u := a - d.blend 0 v x (0,true)
  let w := d.blend u v x
  have h : w (0,true) = a := by
    change d.blend _ _ _ _ = _
    unfold u blend
    abel
  have z : w (0,false) = b := by
    have e := d.blend_side u v x 0 (Nat.zero_le _)
    change w (0,true) + w (0,false) = _ at e
    rw [h,Arcs.paint_zero] at e
    exact add_left_cancel e
  refine ⟨⟨w,d.blended u v x⟩,Prod.ext h (Prod.ext z ?_)⟩
  change Arcs.jumps g.visits (Regions.side (d.blend u v x)) = x
  funext i
  have h₁ := g.visits.ordered i
  have h₂ := g.bounded i
  rw [Arcs.jumps,d.blend_side u v x _ (by omega),d.blend_side u v x _ (by omega)]
  exact Arcs.step_visit g.visits v x i _ (Or.inl rfl)

theorem sphere : Regions.faces g.visits d.turn = Fintype.card ι + 2 := by
  have : Finite {c // Regions.Coloring g.visits d.turn c} :=
    Finite.of_injective _ (Regions.injective _ _)
  have h := Nat.card_le_card_of_surjective _ d.records
  rw [Regions.color_count,Regions.record_count] at h
  exact le_antisymm (Regions.face_bound _ _)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h)

/-- No face count or winding data are inputs. -/
def drawing : Drawing ι := ⟨g.visits,d.turn,d.sphere⟩

theorem reconstruction [DecidableEq ι] (v : ι → Bool) (r : ι) :
    Decoder.decode r (Decoder.restrict r (Bracket.code ∘ d.drawing.table v)) =
      d.drawing.table v := d.drawing.reconstruction v r

end Knot.Geometry.Atlas
