module
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section
noncomputable section
open Set Topology
namespace Knot.Sheets

/-- Coordinates at each endpoint can be chosen independently.
The integer recorded on a path is the change of sheet in these coordinates. -/
structure System (X : Type) [TopologicalSpace X] where
  w : {x y : X} → Path x y → ℤ
  zero : ∀ x, w (Path.refl x) = 0
  add : ∀ {x y z} (p : Path x y) (q : Path y z), w (p.trans q) = w p + w q

variable {X : Type} [TopologicalSpace X] (T : System X)

structure Total (T : System X) where
  base : X
  sheet : ℤ

/-- A neighborhood is open if it contains all local continuations
of each of its points along paths in some open set downstairs. -/
def Spread (S : Set (Total T)) : Prop :=
  ∀ a ∈ S, ∃ U : Set X, IsOpen U ∧ a.base ∈ U ∧
    ∀ y (p : Path a.base y), (∀ t, p t ∈ U) → (⟨y,a.sheet + T.w p⟩ : Total T) ∈ S

instance topology : TopologicalSpace (Total T) where
  IsOpen := Spread T
  isOpen_univ a _ := ⟨univ,isOpen_univ,mem_univ _,fun _ _ _ => mem_univ _⟩
  isOpen_inter _ _ hs ht a ha := by
    obtain ⟨U,o,x,f⟩ := hs a ha.1
    obtain ⟨V,v,y,g⟩ := ht a ha.2
    exact ⟨U ∩ V,o.inter v,⟨x,y⟩,fun z p h =>
      ⟨f z p (fun t => (h t).1),g z p (fun t => (h t).2)⟩⟩
  isOpen_sUnion _ h a ha := by
    obtain ⟨U,o,x⟩ := mem_sUnion.mp ha
    obtain ⟨V,v,y,f⟩ := h U o a x
    exact ⟨V,v,y,fun z p k => mem_sUnion.mpr ⟨U,o,f z p k⟩⟩

instance action : AddAction ℤ (Total T) where
  vadd n a := ⟨a.base,n+a.sheet⟩
  zero_vadd a := by change Total.mk a.base (0+a.sheet) = a; rw [zero_add]
  add_vadd n m a := by
    change Total.mk a.base (n+m+a.sheet) = Total.mk a.base (n+(m+a.sheet))
    rw [add_assoc]

def down (a : Total T) := a.base

theorem projection_continuous : Continuous (down T) := by
  refine continuous_def.mpr fun U o => ?_
  change Spread T _
  intro a h
  exact ⟨U,o,h,fun y p hp => (show JoinedIn U a.base y from ⟨p,hp⟩).target_mem⟩

theorem projection_open [LocallyPathConnectedSpace X] : IsOpenMap (down T) := by
  intro S o
  change Spread T S at o
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨U,u,x,h⟩ := o a ha
  apply Filter.mem_of_superset (pathComponentIn_mem_nhds (u.mem_nhds x))
  rintro y ⟨p,hp⟩
  exact ⟨_,h y p hp,rfl⟩

theorem shift_continuous (n : ℤ) : Continuous (n +ᵥ · : Total T → Total T) := by
  refine continuous_def.mpr fun U o => ?_
  change Spread T U at o
  change Spread T _
  intro a ha
  obtain ⟨V,v,x,h⟩ := o (n +ᵥ a) ha
  refine ⟨V,v,x,fun y p k => ?_⟩
  change (⟨y,n+(a.sheet+T.w p)⟩ : Total T) ∈ U
  rw [← add_assoc]
  exact h y p k

def sector (a : Total T) (U : Set X) : Set (Total T) :=
  {b | ∃ p : Path a.base b.base, (∀ t, p t ∈ U) ∧ b.sheet = a.sheet + T.w p}

theorem open_sector (a : Total T) (U : Set X) (o : IsOpen U) : IsOpen (sector T a U) := by
  change Spread T _
  rintro b ⟨p,h,e⟩
  refine ⟨U,o,(show JoinedIn U _ _ from ⟨p,h⟩).target_mem,?_⟩
  intro y q k
  refine ⟨p.trans q,?_,?_⟩
  · intro t
    have l : p.trans q t ∈ Set.range (p.trans q) := ⟨t,rfl⟩
    rw [Path.trans_range] at l
    exact (union_subset (range_subset_iff.mpr h) (range_subset_iff.mpr k)) l
  · change b.sheet + T.w q = _
    rw [e,T.add,add_assoc]

def Flat : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ y (p q : Path x y), (∀ t, p t ∈ U) → (∀ t, q t ∈ U) → T.w p = T.w q

theorem cover [LocallyPathConnectedSpace X] (h : Flat T) :
    IsAddQuotientCoveringMap (down T) ℤ := by
  have s : Function.Surjective (down T) := fun x => ⟨⟨x,0⟩,rfl⟩
  refine { toIsQuotientMap := (projection_open T).isQuotientMap (projection_continuous T) s
           continuous_const_vadd := shift_continuous T
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · rintro ⟨x,i⟩ ⟨y,j⟩
    constructor
    · intro e
      change x = y at e
      subst y
      exact ⟨i-j,show Total.mk x (i-j+j) = (⟨x,i⟩ : Total T) by rw [sub_add_cancel]⟩
    · rintro ⟨m,e⟩
      exact (congrArg Total.base e).symm
  · intro a
    obtain ⟨U,o,x,k⟩ := h a.base
    have ha : a ∈ sector T a U :=
      ⟨Path.refl _,fun _ => x,by rw [T.zero,add_zero]⟩
    refine ⟨_,(open_sector T a U o).mem_nhds ha,?_⟩
    rintro n ⟨_,⟨b,⟨p,hp,ep⟩,rfl⟩,q,hq,eq⟩
    change n+b.sheet = a.sheet + T.w q at eq
    rw [← k b.base p q hp hq,← ep] at eq
    exact add_right_cancel (eq.trans (zero_add _).symm)

end Knot.Sheets
