module
public import WSky
public import AttackThree

@[expose] public section
noncomputable section
namespace Knot.Wall.Stress
open Set Filter Topology Knot.Stem.Three

def stamp (x : ℝ) : S := if x < 0 then 1 else if x < 2 then color A else color C

def gauge (b : Bool) : S := if b then color B else 1

def scribble (b : Bool) (x : ℝ) : S :=
  if x = 0 then 1 else stamp x * gauge b

def sample : Sample ℝ Bool S where
  patch _ := univ
  test x := x ≠ 0
  dense x U h := by
    by_cases e : x = 0
    · subst x
      obtain ⟨a,b,m,t⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
      obtain ⟨z,p,q⟩ := exists_between m.2
      exact ⟨z,t ⟨m.1.trans p,q⟩,p.ne'⟩
    · exact ⟨x,mem_of_mem_nhds h,e⟩
  opens _ := isOpen_univ
  covers _ := ⟨true,mem_univ _⟩
  raw := scribble
  compare i j x _ _ := by
    refine ⟨univ,univ_mem,?_⟩
    intro y _ z _ hy hz
    simp only [scribble,ite_eq_right hy,ite_eq_right hz,mul_inv_rev,mul_assoc,
      mul_inv_cancel_left]

theorem difference : (scribble false 0)⁻¹ * scribble true 0 ≠ color B := by
  simp only [scribble,ite_true,inv_one,one_mul]
  intro e
  exact (show (1:S) (1:Fin 3) ≠ color B (1:Fin 3) by decide +kernel)
    (congrArg (fun s : S => s 1) e)

/-- The dense extension repairs a deliberately corrupted chart ratio. -/
theorem repaired : (sample.extend false 0)⁻¹ * sample.extend true 0 = color B := by
  apply sample.unique (sample.ratio false true 0 (mem_univ _) (mem_univ _))
  apply Eventually.of_forall
  intro y hy
  change y ≠ 0 at hy
  change (scribble false y)⁻¹ * scribble true y = color B
  simp [scribble,gauge,hy]

theorem reads {x y : ℝ} (p : Path x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    sample.atlas.word (.mk p) = stamp y * (stamp x)⁻¹ := by
  rw [sample.atlas.word_local true p (fun _ => mem_univ _)]
  change sample.extend true y * (sample.extend true x)⁻¹ = _
  rw [sample.on_test true hx,sample.on_test true hy]
  change scribble true y * (scribble true x)⁻¹ = _
  simp [scribble,hx,hy,mul_assoc]

/-- Two composable noncommuting words refute the opposite path order. -/
theorem ordered :
    let p := Path.Homotopic.Quotient.mk (Path.segment (-1:ℝ) 1)
    let q := Path.Homotopic.Quotient.mk (Path.segment (1:ℝ) 2)
    sample.atlas.word (p.trans q) = sample.atlas.word q * sample.atlas.word p ∧
    sample.atlas.word (p.trans q) ≠ sample.atlas.word p * sample.atlas.word q := by
  dsimp only
  rw [Atlas.word_trans,reads _ (by norm_num) (by norm_num),reads _ (by norm_num) (by norm_num)]
  refine ⟨rfl,?_⟩
  norm_num [stamp]
  intro e
  exact (show color C (0:Fin 3) ≠ (color A * (color C * (color A)⁻¹)) (0:Fin 3)
    by decide +kernel) (congrArg (fun s : S => s 0) e)

end Knot.Wall.Stress
