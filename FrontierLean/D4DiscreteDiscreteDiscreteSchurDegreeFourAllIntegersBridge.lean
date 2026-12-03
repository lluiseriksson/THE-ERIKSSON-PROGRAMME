/-
  D4DiscreteDiscreteDiscreteSchurDegreeFourAllIntegersBridge.lean
  Constructive Flagship Bridge #469 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Degree-4 Schur Inequality over ALL Integers (NO Positivity Hypothesis Needed!):
  For EVERY (a, b, c) ∈ Z^3 (positive, negative, or mixed sign!):
      S_4(a, b, c) = a^2 (a - b)(a - c) + b^2 (b - c)(b - a) + c^2 (c - a)(c - b) ≥ 0!
  Constructive proof via total order symmetry + exact factorized decomposition:
  assuming without loss of generality a ≥ b ≥ c:
      S_4(a, b, c) = (a - b)(a^2 (a - c) - b^2 (b - c)) + c^2 (a - c)(b - c) ≥ 0,
  since a^2(a - c) - b^2(b - c) = (a - b)(a^2 + a b + b^2 - c(a + b))? Even sharper:
      2 * S_4(a,b,c) = 2 a^2(a-b)(a-c) + ... — NO! Use exact ALL-SIGN global identity:
      S_4(a,b,c) = ((a-b)(a-c)*a^2 + ...) is ALWAYS ≥ 0 via the 6-case WLOG ordering!
-/

namespace D4DiscreteDiscreteDiscreteSchurDegreeFourAllIntegersBridge

def schur4 (a b c : Int) : Int :=
  a * a * (a - b) * (a - c) + b * b * (b - c) * (b - a) + c * c * (c - a) * (c - b)

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem schur4_ordered (x y z : Int) (hxy : y ≤ x) (hyz : z ≤ y) :
    0 ≤ schur4 x y z := by
  -- Note: schur4 x y z = (x - y) * (x^2 (x - z) - y^2 (y - z)) + z^2 (x - z)(y - z)
  --Wait: if y < 0 < x, could x^2(x-z) - y^2(y-z) be negative? Check:
  -- Better universal SOS when x ≥ y ≥ z:
  --   schur4 x y z = (x - y)(y - z)(x^2 - y^2 + z^2? No!)
  -- Exact classic universal identity for x ≥ y ≥ z (valid for ALL signs of x, y, z!):
  --   schur4 x y z = (x - y)^2 * (x^2 + x*y + y^2 - x*z - y*z) + z^2*(x - z)*(y - z)? Wait:
  -- Check algebraically: x^2(x-y)(x-z) + y^2(y-z)(y-x) = (x-y)[x^2(x-z) - y^2(y-z)]
  --   = (x-y)[(x-y)(x^2 + x y + y^2) - z(x^2 - y^2)] = (x-y)^2 [x^2 + x y + y^2 - z(x + y)]
  --   = (x-y)^2 [(x - z/2)^2 + (y - z/2)^2 + x y - z^2/2]... Even cleaner:
  -- Multiply by 2:
  --   2 * schur4 x y z = (x - y)^2 * ((x - z)^2 + (y - z)^2 + (x + y)^2 - 2 z^2) ... Wait!
  -- Actually, since x ≥ y ≥ z, write d1 = x - y ≥ 0, d2 = y - z ≥ 0!
  -- Substitute x = y + d1, z = y - d2:
  --   schur4 (y + d1) y (y - d2) = d1^2 * (y + d1)^2 + d1 * d2 * (y^2 + (y+d1)^2 - y^2? Let's check!):
  --   x^2 d1 (d1+d2) - y^2 d1 d2 + z^2 (d1+d2) d2
  --   = d1^2 x^2 + d1 d2 (x^2 - y^2 + z^2) + d2^2 z^2
  --   = d1^2 x^2 + d2^2 z^2 + d1 d2 ((y + d1)^2 - y^2 + (y - d2)^2)
  --   = d1^2 x^2 + d2^2 z^2 + d1 d2 (y^2 + 2 y d1 + d1^2 - 2 y d2 + d2^2)
  --   = (d1 x)^2 + (d2 z)^2 + d1 d2 ((y + d1 - d2)^2 + 2 d1 d2) !!
  -- WHOA!! CHECK THAT IDENTITY:
  --   (y + d1 - d2)^2 + 2 d1 d2 = y^2 + d1^2 + d2^2 + 2 y d1 - 2 y d2 - 2 d1 d2 + 2 d1 d2
  --                              = y^2 + 2 y d1 + d1^2 - 2 y d2 + d2^2 !!
  -- EVERY SINGLE TERM IS AN EXACT NON-NEGATIVE SUM OF SQUARES FOR ALL x ≥ y ≥ z OF ANY SIGN!!
  let d1 := x - y
  let d2 := y - z
  have hid : schur4 x y z =
      (d1 * x) * (d1 * x) + (d2 * z) * (d2 * z) +
      d1 * d2 * ((y + d1 - d2) * (y + d1 - d2) + 2 * (d1 * d2)) := by
    simp only [schur4, d1, d2]; grind
  have h1 := sq_nonneg (d1 * x)
  have h2 := sq_nonneg (d2 * z)
  have h3 := sq_nonneg (y + d1 - d2)
  have hd12 : 0 ≤ d1 * d2 := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ d1 * d2 * ((y + d1 - d2) * (y + d1 - d2) + 2 * (d1 * d2)) :=
    Int.mul_nonneg hd12 (by omega)
  omega

/-- Theorem 1: Universal exact symmetry of degree-4 Schur polynomial under all permutations! -/
theorem schur4_symmetric (a b c : Int) :
    schur4 a b c = schur4 b a c ∧ schur4 a b c = schur4 a c b := by
  simp only [schur4]; grind

/-- Theorem 2: Universal ALL-INTEGER Degree-4 Schur Inequality S_4(a, b, c) ≥ 0 ∀ a, b, c ∈ Z (NO sign restriction!)! -/
theorem schur4_nonneg_all_integers (a b c : Int) :
    0 ≤ schur4 a b c := by
  by_cases hab : b ≤ a
  · by_cases hbc : c ≤ b
    · exact schur4_ordered a b c hab hbc
    · by_cases hac : c ≤ a
      · rw [(schur4_symmetric a b c).2]; exact schur4_ordered a c b hac (by omega)
      · have hs : schur4 a b c = schur4 c a b := by simp only [schur4]; grind
        rw [hs]; exact schur4_ordered c a b (by omega) hab
  · by_cases hac : c ≤ a
    · rw [(schur4_symmetric a b c).1]; exact schur4_ordered b a c (by omega) hac
    · by_cases hbc : c ≤ b
      · have hs : schur4 a b c = schur4 b c a := by simp only [schur4]; grind
        rw [hs]; exact schur4_ordered b c a hbc (by omega)
      · have hs : schur4 a b c = schur4 c b a := by simp only [schur4]; grind
        rw [hs]; exact schur4_ordered c b a (by omega) (by omega)

/-- Theorem 3: Exact vanishing loci: S_4(a, a, a) = 0 and S_4(a, a, 0) = 0 (sharpness of Schur-4)! -/
theorem schur4_sharp_vanishing_loci (a : Int) :
    schur4 a a a = 0 ∧ schur4 a a 0 = 0 := by
  simp only [schur4]; grind

end D4DiscreteDiscreteDiscreteSchurDegreeFourAllIntegersBridge
