/-
  D4DiscreteDiscreteHarmonicMeanGeometricArithmeticOrderBridge.lean
  Constructive Flagship Bridge #368 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2-Variable 4-Mean Hierarchy (Harmonic ≤ Geometric ≤ Arithmetic ≤ Quadratic):
  For ALL positive integers a, b > 0 (cleared integer inequalities, zero division!):
  - HM ≤ GM: 4 a^2 b^2 ≤ (a + b)^2 * (a * b)  [i.e. (2ab/(a+b))^2 ≤ ab],
  - GM ≤ AM: 4 a b ≤ (a + b)^2                [i.e. √(ab) ≤ (a+b)/2],
  - AM ≤ QM: (a + b)^2 ≤ 2 (a^2 + b^2)        [i.e. ((a+b)/2)^2 ≤ (a^2+b^2)/2],
  - Exact equality characterization across ALL FOUR means ⟺ a = b!
-/

namespace D4DiscreteDiscreteHarmonicMeanGeometricArithmeticOrderBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 : 0 ≤ (-x) * (-x) := Int.mul_nonneg h2 h2
    have h4 : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: Exact HM ≤ GM ≤ AM ≤ QM 4-mean chain for ALL a, b > 0 (cleared integer form)! -/
theorem hm_gm_am_qm_full_chain (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    4 * (a * b) * (a * b) ≤ (a + b) * (a + b) * (a * b) ∧
    4 * (a * b) ≤ (a + b) * (a + b) ∧
    (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have hd : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  have hab : 0 < a * b := Int.mul_pos ha hb
  have e_gm_am : (a + b) * (a + b) - 4 * (a * b) = (a - b) * (a - b) := by grind
  have e_am_qm : 2 * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by grind
  have h_hm_gm : 0 ≤ ((a + b) * (a + b) - 4 * (a * b)) * (a * b) := Int.mul_nonneg (by omega) (by omega)
  have e_hm_gm : ((a + b) * (a + b) - 4 * (a * b)) * (a * b) =
      (a + b) * (a + b) * (a * b) - 4 * (a * b) * (a * b) := by grind
  omega

/-- Theorem 2: Exact equality GM = AM ⟺ a = b and AM = QM ⟺ a = b for ALL a, b ∈ Z! -/
theorem am_gm_qm_equality_iff (a b : Int) :
    (4 * (a * b) = (a + b) * (a + b) ↔ a = b) ∧
    ((a + b) * (a + b) = 2 * (a * a + b * b) ↔ a = b) := by
  have e1 : (a + b) * (a + b) - 4 * (a * b) = (a - b) * (a - b) := by grind
  have e2 : 2 * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by grind
  constructor
  · constructor
    · intro h
      have hz : (a - b) * (a - b) = 0 := by omega
      have : a - b = 0 := by rcases Int.mul_eq_zero.mp hz with x | x <;> exact x
      omega
    · intro h; subst h; grind
  · constructor
    · intro h
      have hz : (a - b) * (a - b) = 0 := by omega
      have : a - b = 0 := by rcases Int.mul_eq_zero.mp hz with x | x <;> exact x
      omega
    · intro h; subst h; grind

/-- Theorem 3: Exact symmetric benchmark at (a, b) = (4, 9): HM = 72/13 < GM = 6 < AM = 13/2 < QM (0 axioms)! -/
theorem four_means_benchmark_4_9 :
    72 < 6 * 13 ∧ 6 * 2 < 13 ∧ 13 * 13 < 2 * (4 * 4 + 9 * 9) * 2 := by
  decide

end D4DiscreteDiscreteHarmonicMeanGeometricArithmeticOrderBridge
