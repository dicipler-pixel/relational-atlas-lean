module
public import WExact

@[expose] public section
noncomputable section
namespace Knot.Wall.Side
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Lanes Knot.Sheets.Relay Knot.Stem.Trace Set Filter Topology
variable {C : ClassicalProjection} {k : C.KnotLift} {x : C.Complement k} {a : Clock}
variable (S : Side C k) (V : Vertical C k) (h : IsEmpty C.Site)

def oneTurn := Multiplicative.ofAdd (1:ℤ)
def single (a : Clock) (z : C.Complement k) := hit oneTurn (S.sign a z.val.1)
open Classical in
def field (x z : C.Complement k) : Multiplicative ℤ :=
  if q : ∃ a, SoloAt C k x a then S.single q.choose z else 1

theorem at_sky (s : OpenSky x) (z) : S.field x z = 1 := by
  have q : ¬ ∃ a, SoloAt C k x a := fun ⟨_,e⟩ => empty_sky s _ e.1
  simp [field,q]

theorem at_solo (q : SoloAt C k x a) (z) : S.field x z = S.single a z := by
  have e : ∃ a, SoloAt C k x a := ⟨a,q⟩
  simp only [field,dite_eq_left e,q.2 _ e.choose_spec.1]

def Fits (x y : C.Complement k) := ∃ g, ∀ᶠ z in 𝓝 y, S.field x z = S.field y z * g

include V h
theorem fits (x : C.Complement k) : ∀ᶠ y in 𝓝 x, S.Fits x y := by
  rcases V.casesAt x with v|⟨a,w⟩|⟨b,hb⟩
  · filter_upwards [V.nearby x ∅ (fun a h => (empty_sky v a h).elim)] with y t
    rcases V.casesAt y with e|⟨a,m⟩|⟨i,m⟩
    · exact ⟨1,Eventually.of_forall fun z => by rw [S.at_sky v,S.at_sky e,mul_one]⟩
    · exact (t _ m.1).elim
    · exact (t _ m.1).elim
  · filter_upwards [respond S w.1 univ univ_mem,
      V.nearby x {b | ∀ᶠ z in 𝓝 (foot C k b), S.sign a z = S.sign b z}
        (fun b hb => by rw [w.2 b hb]; exact S.agree a)] with y t g
    rcases V.casesAt y with e|⟨b,r⟩|⟨i,_⟩
    · have j := t.resolve_right (fun ⟨_,_,q⟩ => empty_sky e _ q)
      refine ⟨S.single a y,?_⟩
      filter_upwards [j] with z hz
      rw [S.at_solo w,S.at_sky e,one_mul,single,single,hz]
    · refine ⟨1,?_⟩
      filter_upwards [same_sign (S:=S) (b:=a) r.1 (g b r.1)] with z hz
      rw [S.at_solo w,S.at_solo r,single,single,hz,mul_one]
    · exact (h.false i).elim
  · exact (h.false b).elim

def hood (x : C.Complement k) := interior {y | S.Fits x y}

theorem own (x : C.Complement k) : x ∈ S.hood x := mem_interior_iff_mem_nhds.mpr (S.fits V h x)

def sky (V : Vertical C k) (h : IsEmpty C.Site) :
    Sky C k (C.Complement k) (Multiplicative ℤ) where
  test _ := True
  dense x _ m := ⟨x,mem_of_mem_nhds m,trivial⟩
  patch := S.hood
  opens _ := isOpen_interior
  covers x := ⟨x,S.own V h x⟩
  raw := S.field
  compare i j x hi hj := by
    obtain ⟨g,hg⟩ := show S.Fits i x from interior_subset (s:={z | S.Fits i z}) hi
    obtain ⟨f,hf⟩ := show S.Fits j x from interior_subset (s:={z | S.Fits j z}) hj
    refine ⟨_,hg.and hf,?_⟩
    rintro y ⟨a,b⟩ z ⟨c,d⟩ _ _
    rw [a,b,c,d,mul_inv_rev,mul_inv_rev,mul_assoc,mul_assoc,mul_inv_cancel_left,mul_inv_cancel_left]
  seen _ _ := trivial
  flat x q := ⟨x,S.own V h x,Eventually.of_forall fun y _ => (S.at_sky q y).trans (S.at_sky q x).symm⟩
end Knot.Wall.Side
