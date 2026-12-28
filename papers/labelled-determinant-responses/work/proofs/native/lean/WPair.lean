module
public import AttackPair

@[expose] public section
noncomputable section
namespace Knot.Wall.Names
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Lanes Knot.Sheets.Relay Knot.Stem.Trace Set Filter Topology
variable {C : ClassicalProjection} {k : C.KnotLift} {S : Side C k} {r : C.Site}
variable (N : Names C k S r) (V : Vertical C k)

include V

theorem fits (x : C.Complement k) : ∀ᶠ y in 𝓝 x, N.Fits x y := by
  rcases V.casesAt x with v|⟨a,w⟩|⟨b,hb⟩
  · filter_upwards [V.nearby x ∅ (fun a h => (empty_sky v a h).elim)] with y t
    rcases V.casesAt y with e|⟨a,m⟩|⟨i,m⟩
    · exact ⟨1,Eventually.of_forall fun z => by rw [N.at_sky v,N.at_sky e,mul_one]⟩
    · exact (t _ m.1).elim
    · exact (t _ m.1).elim
  · exact N.solo_fit V w
  · exact N.pair_fit V hb

def hood (x : C.Complement k) := interior {y | N.Fits x y}

theorem own (x : C.Complement k) : x ∈ N.hood x := mem_interior_iff_mem_nhds.mpr (N.fits V x)

def sky (V : Vertical C k) :
    Sky C k (C.Complement k) (GroupOf C k r) where
  test _ := True
  dense x _ m := ⟨x,mem_of_mem_nhds m,trivial⟩
  patch := N.hood
  opens _ := isOpen_interior
  covers x := ⟨x,N.own V x⟩
  raw := N.field
  compare i j x hi hj := by
    obtain ⟨g,hg⟩ := show N.Fits i x from interior_subset (s:={z | N.Fits i z}) hi
    obtain ⟨f,hf⟩ := show N.Fits j x from interior_subset (s:={z | N.Fits j z}) hj
    refine ⟨_,hg.and hf,?_⟩
    rintro y ⟨a,b⟩ z ⟨c,d⟩ _ _
    rw [a,b,c,d,mul_inv_rev,mul_inv_rev,mul_assoc,mul_assoc,mul_inv_cancel_left,mul_inv_cancel_left]
  seen _ _ := trivial
  flat x h := ⟨x,N.own V x,Eventually.of_forall fun y _ => (N.at_sky h y).trans (N.at_sky h x).symm⟩
end Knot.Wall.Names
