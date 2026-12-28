module
public import WSpec
public import WSky

@[expose] public section
noncomputable section
namespace Knot.Wall
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Lanes Knot.Sheets.Relay Knot.Stem.Trace Set Filter Topology

variable {C : ClassicalProjection} {k : C.KnotLift} {S : Side C k} {r : C.Site}
variable {x y : C.Complement k} {a : Clock} {i : C.Site}

theorem empty_sky (h : OpenSky x) (a : Clock) (ha : Above C k x a) : False :=
  (h _ ⟨a,rfl⟩ ha.1).not_gt ha.2

theorem solo_not_pair (V : Vertical C k) (p : SoloAt C k x a) (q : PairAt C k x i) : False :=
  V.distinct i ((p.2 _ q.1).trans (p.2 _ q.2.1).symm)

def Flat (S : Side C k) (a : Clock) (y : C.Complement k) : Prop :=
  ∀ᶠ z : C.Complement k in 𝓝 y, S.sign a z.val.1 = S.sign a y.val.1

theorem respond (S : Side C k) (u : Above C k x a) (W : Set Clock) (w : W ∈ 𝓝 a) :
    ∀ᶠ y in 𝓝 x, Flat S a y ∨ (∃ b ∈ W, Above C k y b) := by
  obtain ⟨m,e,f⟩ := exists_between u.2
  have c : Continuous (level C k) := (C.projection.spaceCurve_embedding k).continuous.snd
  have d : Continuous (fun z : C.Complement k => z.val.1) := continuous_subtype_val.fst
  have j := S.near a (W ∩ level C k ⁻¹' Ioi m)
    (inter_mem w (c.continuousAt.preimage_mem_nhds (Ioi_mem_nhds f)))
  rw [u.1] at j
  filter_upwards [d.continuousAt (x:=x) |>.eventually j,
    continuous_subtype_val.snd.continuousAt (x:=x) |>.preimage_mem_nhds (Iio_mem_nhds e)]
    with y hy fy
  rcases hy with h|⟨b,⟨v,t⟩,g⟩
  · exact .inl (d.continuousAt.eventually h)
  · exact .inr ⟨b,v,g,lt_trans (show y.val.2 < m from fy) t⟩

theorem same_sign (e : Above C k y a) {b : Clock}
    (v : ∀ᶠ z in 𝓝 (foot C k a), S.sign b z = S.sign a z) :
    ∀ᶠ z : C.Complement k in 𝓝 y, S.sign b z.val.1 = S.sign a z.val.1 := by
  rw [e.1] at v
  exact continuous_subtype_val.fst.continuousAt.eventually v

def hit {G : Type} [Group G] (g : G) (s : Bool) : G := if s then 1 else g

theorem corner_rule {G : Type} [Group G] {t l r : G} (rel : t * l = r * t)
    (b d : Bool) : hit t b * hit l d = hit (if b then l else r) d * hit t b := by
  cases b <;> cases d <;> simp [hit,rel]

namespace Names
variable (N : Names C k S r)
def single (a : Clock) (z : C.Complement k) := hit (N.tag a) (S.sign a z.val.1)
def leftTag (i : C.Site) (r : C.Site) :=
  symbol C k r (Alex.left C.drawing (C.projection.above k) r i)
def rightTag (i : C.Site) (r : C.Site) :=
  symbol C k r (Alex.right C.drawing (C.projection.above k) r i)
def double (i : C.Site) (z : C.Complement k) :=
  N.single (U C k i) z * hit (leftTag (k:=k) i r) (S.sign (D C k i) z.val.1)

open Classical in
def field (x z : C.Complement k) : GroupOf C k r :=
  if p : ∃ i, PairAt C k x i then N.double p.choose z else
  if q : ∃ a, SoloAt C k x a then N.single q.choose z else 1

theorem at_sky (s : OpenSky x) (z) : N.field x z = 1 := by
  have p : ¬ ∃ i, PairAt C k x i := fun ⟨_,e⟩ => empty_sky s _ e.1
  have q : ¬ ∃ a, SoloAt C k x a := fun ⟨_,e⟩ => empty_sky s _ e.1
  simp [field,p,q]

theorem at_solo (V : Vertical C k) (q : SoloAt C k x a) (z) : N.field x z = N.single a z := by
  have p : ¬ ∃ i, PairAt C k x i := fun ⟨_,e⟩ => solo_not_pair V q e
  have e : ∃ a, SoloAt C k x a := ⟨a,q⟩
  simp only [field,dite_eq_right p,dite_eq_left e,q.2 _ e.choose_spec.1]

theorem at_pair (V : Vertical C k) (p : PairAt C k x i) (z) : N.field x z = N.double i z := by
  have e : ∃ i, PairAt C k x i := ⟨i,p⟩
  simp only [field,dite_eq_left e,V.unique x _ _ e.choose_spec p]

def Fits (x y : C.Complement k) := ∃ g, ∀ᶠ z in 𝓝 y, N.field x z = N.field y z * g

theorem solo_fit (V : Vertical C k) (u : SoloAt C k x a) :
    ∀ᶠ y in 𝓝 x, N.Fits x y := by
  have f := (N.stable a (V.regular _ _ u)).and (S.agree a)
  filter_upwards [respond S u.1 univ univ_mem,V.pair_near x,
    V.nearby x {b | N.tag b = N.tag a ∧ ∀ᶠ z in 𝓝 (foot C k b), S.sign a z = S.sign b z} (fun b hb => by rw [u.2 b hb]; exact f)] with y s t g
  rcases V.casesAt y with v|⟨b,bh⟩|⟨j,jh⟩
  · have j := s.resolve_right (fun ⟨_,_,h⟩ => empty_sky v _ h)
    refine ⟨N.single a y,?_⟩
    filter_upwards [j] with z hz
    rw [N.at_solo V u,N.at_sky v,one_mul,single,single,hz]
  · obtain ⟨e,j⟩ := g b bh.1
    refine ⟨1,?_⟩
    filter_upwards [same_sign (S:=S) bh.1 j] with z hz
    rw [N.at_solo V u,N.at_solo V bh,single,single,e,hz,mul_one]
  · exact (solo_not_pair V u (t j jh)).elim

end Names
end Knot.Wall
