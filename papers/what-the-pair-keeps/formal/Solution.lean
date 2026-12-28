import Init

/-!
# What the Pair Keeps

Finite count identities for two classes within a two-by-two tile.
This is a stand-alone calculation. It asserts no independence or physical interpretation.
-/

namespace PairCounts

/-- Two row sums and the first column sum force the signed change of contrast. -/
theorem contrast_change_of_margins (a b c d A B C D : Int)
    (hr : A + B = a + b) (hs : C + D = c + d) (hc : A + C = a + c) :
    B + D = b + d ∧ B = b - (A - a) ∧ C = c - (A - a) ∧ D = d + (A - a) ∧
    (A + D - B - C) - (a + d - b - c) = 4 * (A - a) := by
  omega

/-- Two opposite shifts preserve pooled cells. This is precisely the range
in which all eight resulting counts are nonnegative, including both endpoints. -/
theorem pooled_nonneg_iff (a b c d e f g h x : Int) :
    (0 ≤ a + x ∧ 0 ≤ b - x ∧ 0 ≤ c - x ∧ 0 ≤ d + x ∧
     0 ≤ e - x ∧ 0 ≤ f + x ∧ 0 ≤ g + x ∧ 0 ≤ h - x) ↔
    (max (max (-a) (-d)) (max (-f) (-g)) ≤ x ∧ x ≤ min (min b c) (min e h)) := by
  simp only [Int.max_le, Int.le_min]
  omega

end PairCounts

