module
public import WAtlas

@[expose] public section
noncomputable section
open Set Filter Topology unitInterval
namespace Knot.Wall.Atlas
variable {X B G : Type} [TopologicalSpace X] [Group G] (A : Atlas X B G)
variable {x y z : X}

def fiber (x : X) (g : G) : A.down ⁻¹' {x} := ⟨⟨x,g⟩,rfl⟩

theorem fiber_eta (u : A.down ⁻¹' {y}) : u = A.fiber y u.val.label := by
  rcases u with ⟨⟨b,g⟩,e⟩
  change b = y at e
  subst y
  rfl

def word (p : Path.Homotopic.Quotient x y) :=
  (A.quotient.isCoveringMap.monodromy p (A.fiber x 1)).val.label

theorem shift (p : Path.Homotopic.Quotient x y) (g : G) :
    (A.quotient.isCoveringMap.monodromy p (A.fiber x g)).val.label = A.word p * g := by
  have e : A.quotient.toPermFiber x g⁻¹ (A.fiber x 1) = A.fiber x g := by
    apply Subtype.ext
    change (⟨x,1*(g⁻¹)⁻¹⟩ : Total A) = ⟨x,g⟩
    simp
  have k := A.quotient.monodromy_toPermFiber (γ:=p) (e:=A.fiber x 1) (g:=g⁻¹)
  rw [e] at k
  rw [k]
  change A.word p * (g⁻¹)⁻¹ = _
  rw [inv_inv]

theorem word_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    A.word (p.trans q) = A.word q * A.word p := by
  unfold word
  rw [IsCoveringMap.monodromy_trans_apply,A.fiber_eta (A.quotient.isCoveringMap.monodromy p (A.fiber x 1))]
  exact A.shift _ _

theorem word_refl (x : X) : A.word (.refl x) = 1 := by
  unfold word
  rw [IsCoveringMap.monodromy_refl]
  rfl

theorem word_symm (p : Path.Homotopic.Quotient x y) : A.word p.symm = (A.word p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← word_trans, Path.Homotopic.Quotient.trans_symm,word_refl]

def read (b : X) : FundamentalGroup X b →* G where
  toFun g := A.word g.toPath
  map_one' := A.word_refl _
  map_mul' p q := A.word_trans q.toPath p.toPath

theorem word_local (i : B) (p : Path x y) (hp : ∀ t, p t ∈ A.patch i) :
    A.word (.mk p) = A.inc i x y := by
  let Γ : C(I,Total A) := ⟨fun t => ⟨p t,A.inc i x (p t)⟩,by
    refine continuous_def.mpr fun S o => ?_
    change A.Spread S at o
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have he := o ⟨p t,A.inc i x (p t)⟩ ht i (hp t)
    apply (p.continuous.continuousAt (x:=t) |>.eventually he).mono
    intro s hs
    change (⟨p s,A.inc i (p t) (p s) * A.inc i x (p t)⟩ : Total A) ∈ S at hs
    simp only [inc,mul_assoc,inv_mul_cancel_left] at hs
    exact hs⟩
  have h := A.quotient.isCoveringMap.monodromy_eq_apply_one (γ:=p) (e:=A.fiber x 1)
    (Γ:=Γ) rfl (by change Total.mk (p 0) (A.inc i x (p 0)) = (⟨x,1⟩ : Total A); simp [inc])
  have a := congrArg Total.label h
  change A.word (.mk p) = A.inc i x (p 1) at a
  rwa [p.target] at a
end Knot.Wall.Atlas
