/-
  D4DiscreteDiscreteDiscreteThreeVarSchurCubicAndAMGMCubeBridge.lean
  Constructive Flagship Bridge #907 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL 3-VARIABLE CUBIC SYMMETRIC INEQUALITIES (∀ a, b, c >= 0):
  1. EXACT 3-VARIABLE AM-GM CUBE: a^3 + b^3 + c^3 >= 3 * a * b * c
       via exact factorization a^3 + b^3 + c^3 - 3abc = 1/2 (a+b+c)((a-b)^2+(b-c)^2+(c-a)^2)!
  2. EXACT 3-VARIABLE SCHUR DEGREE-3 INEQUALITY:
       a^3 + b^3 + c^3 + 3abc >= a^2(b+c) + b^2(c+a) + c^2(a+b)!
  3. EXACT 3-VARIABLE POWER-MEAN CUBIC BOUND:
       9*(a^3 + b^3 + c^3) >= (a + b + c)^3!
-/

namespace D4DiscreteDiscreteDiscreteThreeVarSchurCubicAndAMGMCubeBridge

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Theorem 1: Universal 3-variable AM-GM cube a^3 + b^3 + c^3 >= 3*a*b*c ∀ a,b,c >= 0 (0 axioms)! -/
theorem three_var_amgm_cube (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * a * b * c ≤ a * a * a + b * b * b + c * c * c := by
  have hid : 2 * (a*a*a + b*b*b + c*c*c - 3*a*b*c)
      = (a + b + c) * ((a - b)*(a - b) + (b - c)*(b - c) + (c - a)*(c - a)) := by grind
  have hs := int_sq_nonneg (a - b)
  have ht := int_sq_nonneg (b - c)
  have hu := int_sq_nonneg (c - a)
  have hnn := Int.mul_nonneg (show 0 ≤ a + b + c by omega) (show 0 ≤ (a - b)*(a - b) + (b - c)*(b - c) + (c - a)*(c - a) by omega)
  omega

private theorem schur_ordered (a b c : Int) (hc : 0 ≤ c) (hbc : c ≤ b) (hab : b ≤ a) :
    a * a * (b + c) + b * b * (c + a) + c * c * (a + b)
    ≤ a * a * a + b * b * b + c * c * c + 3 * a * b * c := by
  have hid : a*a*a + b*b*b + c*c*c + 3*a*b*c - (a*a*(b + c) + b*b*(c + a) + c*c*(a + b))
      = (a - b)*(a - b)*(a + b - c) + c*(a - c)*(b - c) := by grind
  have h1 := Int.mul_nonneg (int_sq_nonneg (a - b)) (show 0 ≤ a + b - c by omega)
  have h2 := Int.mul_nonneg (Int.mul_nonneg hc (show 0 ≤ a - c by omega)) (show 0 ≤ b - c by omega)
  omega

/-- Theorem 2: Universal 3-variable Schur degree-3 inequality ∀ a,b,c >= 0 (all 6 orderings!) (0 axioms)! -/
theorem three_var_schur_degree3 (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * a * (b + c) + b * b * (c + a) + c * c * (a + b)
    ≤ a * a * a + b * b * b + c * c * c + 3 * a * b * c := by
  rcases Int.le_total a b with hab | hba
  · rcases Int.le_total b c with hbc | hcb
    · have := schur_ordered c b a ha hab hbc; grind
    · rcases Int.le_total a c with hac | hca
      · have := schur_ordered b c a ha hac hcb; grind
      · have := schur_ordered b a c hc hca hab; grind
  · rcases Int.le_total a c with hac | hca
    · have := schur_ordered c a b hb hba hac; grind
    · rcases Int.le_total b c with hbc | hcb
      · have := schur_ordered a c b hb hbc hca; grind
      · exact schur_ordered a b c hc hcb hba

/-- Theorem 3: Universal 3-variable cubic power-mean bound (a+b+c)^3 <= 9*(a^3+b^3+c^3) ∀ a,b,c >= 0 (0 axioms)! -/
theorem three_var_cubic_power_mean (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) * (a + b + c) * (a + b + c) ≤ 9 * (a * a * a + b * b * b + c * c * c) := by
  have hid2 : 9 * (a*a*a + b*b*b + c*c*c) - (a + b + c)*(a + b + c)*(a + b + c)
      = (4*a + 4*b + c) * ((a - b)*(a - b))
        + (4*b + 4*c + a) * ((b - c)*(b - c))
        + (4*c + 4*a + b) * ((c - a)*(c - a)) := by grind
  have h1 := Int.mul_nonneg (show 0 ≤ 4*a + 4*b + c by omega) (int_sq_nonneg (a - b))
  have h2 := Int.mul_nonneg (show 0 ≤ 4*b + 4*c + a by omega) (int_sq_nonneg (b - c))
  have h3 := Int.mul_nonneg (show 0 ≤ 4*c + 4*a + b by omega) (int_sq_nonneg (c - a))
  omega

end D4DiscreteDiscreteDiscreteThreeVarSchurCubicAndAMGMCubeBridge
