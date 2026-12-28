module
public import WField

@[expose] public section
noncomputable section
namespace Knot.Wall.Names
open Knot.Geometry Knot.Winding Knot.Sheets Knot.Sheets.Lanes Knot.Sheets.Relay Knot.Stem.Trace
open Set Filter Topology

variable {C : ClassicalProjection} {k : C.KnotLift} {S : Side C k} {r : C.Site}
variable {x y : C.Complement k} {i : C.Site} {b : Clock}
variable (N : Names C k S r) (V : Vertical C k)
include V

/-- A descending transition that loses its upper sheet has a fixed right
factor. Pulling the upper factor to the right determines the name of the
remaining lower sheet, via the actual signed relation of the presentation. -/
theorem lower_fit (p : PairAt C k x i) (s : SoloAt C k y b)
    (f : Flat S (U C k i) y)
    (agree : ∀ᶠ z in 𝓝 (foot C k b), S.sign (D C k i) z = S.sign b z)
    (name : N.tag b = if S.sign (U C k i) (foot C k b)
      then leftTag (k:=k) i r else rightTag (k:=k) i r) :
    N.Fits x y := by
  rw [s.1.1] at name
  have law : N.tag (U C k i) * leftTag (k:=k) i r =
      rightTag (k:=k) i r * N.tag (U C k i) := by
    rw [N.upper]
    exact Alex.crossing C.drawing (C.projection.above k) r i
  refine ⟨N.single (U C k i) y,?_⟩
  filter_upwards [f,same_sign (S:=S) s.1 agree] with z a e
  rw [N.at_pair V p,N.at_solo V s]
  unfold double single
  rw [a,e,name]
  exact corner_rule law _ _

theorem pair_fit (p : PairAt C k x i) : ∀ᶠ y in 𝓝 x, N.Fits x y := by
  obtain ⟨A,B,oa,ob,au,bd,ab⟩ := t2_separation (V.distinct i)
  let P := {a | a ∈ A ∧ N.tag a = N.tag (U C k i) ∧
    ∀ᶠ z in 𝓝 (foot C k a), S.sign (U C k i) z = S.sign a z}
  let Q := {a | a ∈ B ∧ (a ≠ D C k i → N.tag a =
      if S.sign (U C k i) (foot C k a)
      then leftTag (k:=k) i r else rightTag (k:=k) i r) ∧
    ∀ᶠ z in 𝓝 (foot C k a), S.sign (D C k i) z = S.sign a z}
  have hP : P ∈ 𝓝 (U C k i) := inter_mem (oa.mem_nhds au)
    ((N.stable _ (V.aboveOver i)).and (S.agree _))
  have hQ : Q ∈ 𝓝 (D C k i) := inter_mem (ob.mem_nhds bd) ((N.switch i).and (S.agree _))
  have h (a : Clock) (v : Above C k x a) : P ∪ Q ∈ 𝓝 a := by
    rcases p.2.2 a v with rfl|rfl
    · exact mem_of_superset hP subset_union_left
    · exact mem_of_superset hQ subset_union_right
  filter_upwards [respond S p.1 P hP,respond S p.2.1 Q hQ,
    V.nearby x (P ∪ Q) h,V.pair_near x] with y up low n j
  rcases V.casesAt y with sky|⟨a,s⟩|⟨m,t⟩
  · have u := up.resolve_right (fun ⟨_,_,e⟩ => empty_sky sky _ e)
    have v := low.resolve_right (fun ⟨_,_,e⟩ => empty_sky sky _ e)
    refine ⟨N.double i y,?_⟩
    filter_upwards [u,v] with z g d
    rw [N.at_pair V p,N.at_sky sky,one_mul]
    unfold double single
    rw [g,d]
  · rcases n a s.1 with an|an
    · obtain ⟨aA,name,agree⟩ := an
      have f := low.resolve_right (by
        rintro ⟨b,hb,e⟩
        have e' := s.2 b e
        subst b
        exact Set.disjoint_left.mp ab aA hb.1)
      refine ⟨hit (leftTag (k:=k) i r) (S.sign (D C k i) y.val.1),?_⟩
      filter_upwards [f,same_sign (S:=S) s.1 agree] with z g d
      rw [N.at_pair V p,N.at_solo V s]
      unfold double single
      rw [g,d,name]
    · obtain ⟨aB,name,agree⟩ := an
      have f := up.resolve_right (by
        rintro ⟨b,hb,e⟩
        have e' := s.2 b e
        subst b
        exact Set.disjoint_left.mp ab hb.1 aB)
      exact N.lower_fit V p s f agree (name (V.regular y a s i))
  · have eq := V.unique x i m p (j m t)
    subst m
    refine ⟨1,Eventually.of_forall fun z => ?_⟩
    rw [N.at_pair V p,N.at_pair V t,mul_one]

end Knot.Wall.Names
