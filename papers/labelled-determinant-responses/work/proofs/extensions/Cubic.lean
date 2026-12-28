/-!
  m11 PASS2 core-only certificate for an explicit smooth cubic R3 example.

  No imports are needed.  Integer homogenizations certify the rational polynomial
  evaluations used by the geometric proof in §8.  For example,
  `abPlusNum n d = 96*d^3*ab(13/96,n/d)`, where
  `ab(c,x)=x^3-4*c*x^2+x+c`.  The real-analysis arguments (strict monotonicity,
  concavity and the intermediate value theorem) are proved in the Markdown, not
  claimed to be formalized here.  The row computations use the exact FSwitch
  `late`, reversal and slot formulas.
-/

namespace Pass2CubicR3

/-- `96*d^3 * ab(13/96,n/d)`. -/
def abPlusNum (n d : Int) : Int :=
  96*n^3 - 52*n^2*d + 96*n*d^2 + 13*d^3

/-- `96*d^3 * bc(13/96,n/d)`, where `bc=x^3-4*c*x^2-x+c`. -/
def bcPlusNum (n d : Int) : Int :=
  96*n^3 - 52*n^2*d - 96*n*d^2 + 13*d^3

/-- `96*d^3 * ab(-13/96,n/d)`. -/
def abMinusNum (n d : Int) : Int :=
  96*n^3 + 52*n^2*d + 96*n*d^2 - 13*d^3

/-- `96*d^3 * bc(-13/96,n/d)`. -/
def bcMinusNum (n d : Int) : Int :=
  96*n^3 + 52*n^2*d - 96*n*d^2 - 13*d^3

theorem ab_plus_root : abPlusNum (-1) 8 = 0 := by decide
theorem bc_plus_at_eighth : bcPlusNum 1 8 = 192 := by decide
theorem bc_plus_at_quarter : bcPlusNum 1 4 = -816 := by decide
theorem bc_plus_at_minus_half : bcPlusNum (-1) 2 = 288 := by decide
theorem bc_plus_at_zero : bcPlusNum 0 1 = 13 := by decide

theorem ab_minus_root : abMinusNum 1 8 = 0 := by decide
theorem bc_minus_at_neg_quarter : bcMinusNum (-1) 4 = 816 := by decide
theorem bc_minus_at_neg_eighth : bcMinusNum (-1) 8 = -192 := by decide

/-- Same `late` table as `Knot.Reid.Switch.late`. -/
def late (i j : Fin 3) : Bool := if i = 2 then decide (j = 1) else decide (j = 2)

def bit (b : Bool) : Nat := if b then 1 else 0

/-- Offset induced by `Frame.slot` for the given port and reversal. -/
def offset (rev : Fin 3 → Bool) (side : Bool) (i j : Fin 3) : Nat :=
  bit (late i j ^^ side ^^ rev i)

/-- Patched tag `t xor rev i xor decide(j<i) xor rev j`. -/
def newTag (t : Bool) (rev : Fin 3 → Bool) (i j : Fin 3) : Bool :=
  ((t ^^ rev i) ^^ decide (j < i)) ^^ rev j

def starts : Fin 3 → Nat := fun i => if i = 0 then 0 else if i = 1 then 2 else 4
def rev0 : Fin 3 → Bool := fun _ => false

def row (t side : Bool) (i j : Fin 3) : Nat × Nat × Bool :=
  (starts i + offset rev0 side i j,
   starts j + offset rev0 side j i,
   newTag t rev0 i j)

def diskRows (t side : Bool) : List (Nat × Nat × Bool) :=
  [row t side 0 1, row t side 0 2, row t side 1 2]

def positivePhysicalRows : List (Nat × Nat × Bool) :=
  [(0,2,false), (1,4,false), (3,5,false)]

def negativePhysicalRows : List (Nat × Nat × Bool) :=
  [(1,3,false), (0,5,false), (2,4,false)]

theorem positive_disk_rows : diskRows false false = positivePhysicalRows := by decide
theorem negative_disk_rows : diskRows false true = negativePhysicalRows := by decide

/-- The historical bump has `phi(0)=1`, hence `A_c(0)=(0,c)` while
`B(0)=C(0)=(0,0)`.  In particular the initially proposed persistent-triple
counterexample was false: for nonzero `c`, the center is only a BC crossing. -/
def bumpA0 (c : Int) : Int × Int := (0,c)
def bumpB0 : Int × Int := (0,0)
def bumpC0 : Int × Int := (0,0)

theorem historical_bump_center (c : Int) :
    bumpA0 c = (0,c) ∧ bumpB0 = bumpC0 := by
  simp [bumpA0, bumpB0, bumpC0]

theorem historical_bump_center_separates {c : Int} (h : c ≠ 0) :
    bumpA0 c ≠ bumpB0 := by
  intro e
  have s := congrArg Prod.snd e
  simp [bumpA0, bumpB0] at s
  exact h s

#print axioms ab_plus_root
#print axioms bc_plus_at_eighth
#print axioms bc_plus_at_quarter
#print axioms bc_plus_at_minus_half
#print axioms bc_plus_at_zero
#print axioms ab_minus_root
#print axioms bc_minus_at_neg_quarter
#print axioms bc_minus_at_neg_eighth
#print axioms positive_disk_rows
#print axioms negative_disk_rows
#print axioms historical_bump_center
#print axioms historical_bump_center_separates

end Pass2CubicR3
