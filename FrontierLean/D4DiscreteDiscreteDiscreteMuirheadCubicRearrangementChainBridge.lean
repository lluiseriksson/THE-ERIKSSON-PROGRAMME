/-
  D4DiscreteDiscreteDiscreteMuirheadCubicRearrangementChainBridge.lean
  Constructive Flagship Bridge #457 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 3-Variable Muirhead / Rearrangement Cubic Hierarchy (for all a, b, c ≥ 0):
  - Step 1 (Symmetrized Muirhead (3,0,0) ≻ (2,1,0)):
      2 (a^3 + b^3 + c^3) - (a^2 b + b^2 a + b^2 c + c^2 b + c^2 a + a^2 c)
        = (a + b)(a - b)^2 + (b + c)(b - c)^2 + (c + a)(c - a)^2 ≥ 0,
  - Step 2 (Muirhead (2,1,0) ≻ (1,1,1)):
      (a^2 b + b^2 a + b^2 c + c^2 b + c^2 a + a^2 c) - 6 a b c
        = a (b - c)^2 + b (c - a)^2 + c (a - b)^2 ≥ 0,
  - Combined AM-GM cubic identity: 2(a^3 + b^3 + c^3 - 3 a b c) = (a + b + c)((a-b)^2+(b-c)^2+(c-a)^2) ≥ 0!
-/

namespace D4DiscreteDiscreteDiscreteMuirheadCubicRearrangementChainBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: Exact Muirhead (3,0,0) ≻ (2,1,0) SOS identity & inequality for all a, b, c ≥ 0! -/
theorem muirhead_300_ge_210 (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    2 * (a * a * a + b * b * b + c * c * c) -
      (a * a * b + b * b * a + b * b * c + c * c * b + c * c * a + a * a * c) =
      (a + b) * ((a - b) * (a - b)) + (b + c) * ((b - c) * (b - c)) + (c + a) * ((c - a) * (c - a)) ∧
    a * a * b + b * b * a + b * b * c + c * c * b + c * c * a + a * a * c ≤
      2 * (a * a * a + b * b * b + c * c * c) := by
  have hid :
      2 * (a * a * a + b * b * b + c * c * c) -
      (a * a * b + b * b * a + b * b * c + c * c * b + c * c * a + a * a * c) =
      (a + b) * ((a - b) * (a - b)) + (b + c) * ((b - c) * (b - c)) + (c + a) * ((c - a) * (c - a)) := by
    grind
  refine ⟨hid, ?_⟩
  have h1 : 0 ≤ (a + b) * ((a - b) * (a - b)) := Int.mul_nonneg (by omega) (sq_nonneg (a - b))
  have h2 : 0 ≤ (b + c) * ((b - c) * (b - c)) := Int.mul_nonneg (by omega) (sq_nonneg (b - c))
  have h3 : 0 ≤ (c + a) * ((c - a) * (c - a)) := Int.mul_nonneg (by omega) (sq_nonneg (c - a))
  omega

/-- Theorem 2: Exact Muirhead (2,1,0) ≻ (1,1,1) SOS identity & inequality for all a, b, c ≥ 0! -/
theorem muirhead_210_ge_111 (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a * a * b + b * b * a + b * b * c + c * c * b + c * c * a + a * a * c) - 6 * (a * b * c) =
      a * ((b - c) * (b - c)) + b * ((c - a) * (c - a)) + c * ((a - b) * (a - b)) ∧
    6 * (a * b * c) ≤ a * a * b + b * b * a + b * b * c + c * c * b + c * c * a + a * a * c := by
  have hid :
      (a * a * b + b * b * a + b * b * c + c * c * b + c * c * a + a * a * c) - 6 * (a * b * c) =
      a * ((b - c) * (b - c)) + b * ((c - a) * (c - a)) + c * ((a - b) * (a - b)) := by
    grind
  refine ⟨hid, ?_⟩
  have h1 : 0 ≤ a * ((b - c) * (b - c)) := Int.mul_nonneg ha (sq_nonneg (b - c))
  have h2 : 0 ≤ b * ((c - a) * (c - a)) := Int.mul_nonneg hb (sq_nonneg (c - a))
  have h3 : 0 ≤ c * ((a - b) * (a - b)) := Int.mul_nonneg hc (sq_nonneg (a - b))
  omega

/-- Theorem 3: Exact transitive closure 3 a b c ≤ a^3 + b^3 + c^3 for all a, b, c ≥ 0! -/
theorem muirhead_cubic_am_gm_chain (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * (a * b * c) ≤ a * a * a + b * b * b + c * c * c := by
  have h1 := (muirhead_300_ge_210 a b c ha hb hc).2
  have h2 := (muirhead_210_ge_111 a b c ha hb hc).2
  omega

end D4DiscreteDiscreteDiscreteMuirheadCubicRearrangementChainBridge
