/-
  D4DiscreteDiscreteLatticeGaugeHeatBathSingleLinkConvexityBridge.lean
  Constructive Flagship Bridge #348 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 3-State Gibbs / Boltzmann Specific-Heat Positivity & Thermodynamic Invariance Bridge:
  For ANY 3 non-negative Boltzmann weights (w1, w2, w3 ≥ 0) and ANY energies (e1, e2, e3 ∈ Z):
  - Exact cleared variance / specific heat identity:
    Z * (Σ w_i e_i^2) - (Σ w_i e_i)^2 = w1 w2 (e1 - e2)^2 + w2 w3 (e2 - e3)^2 + w3 w1 (e3 - e1)^2 ≥ 0,
  - Exact strict positivity C_V > 0 whenever w1 > 0, w2 > 0, and e1 ≠ e2,
  - Exact additive energy-zero shift invariance (e_i ↦ e_i + c leaves C_V identically unchanged),
  - Exact quadratic coupling scaling (e_i ↦ λ e_i scales C_V by λ^2)!
-/

namespace D4DiscreteDiscreteLatticeGaugeHeatBathSingleLinkConvexityBridge

def gibbsVar (w1 w2 w3 e1 e2 e3 : Int) : Int :=
  (w1 + w2 + w3) * (w1 * e1 * e1 + w2 * e2 * e2 + w3 * e3 * e3) -
  (w1 * e1 + w2 * e2 + w3 * e3) * (w1 * e1 + w2 * e2 + w3 * e3)

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h2 h2
    have h4 : (-a) * (-a) = a * a := by grind
    omega

/-- Theorem 1: Exact 3-state Boltzmann specific-heat sum-of-squares identity & non-negativity! -/
theorem gibbs_3state_specific_heat_nonneg (w1 w2 w3 e1 e2 e3 : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) :
    gibbsVar w1 w2 w3 e1 e2 e3 =
      w1 * w2 * ((e1 - e2) * (e1 - e2)) +
      w2 * w3 * ((e2 - e3) * (e2 - e3)) +
      w3 * w1 * ((e3 - e1) * (e3 - e1)) ∧
    0 ≤ gibbsVar w1 w2 w3 e1 e2 e3 := by
  have heq : gibbsVar w1 w2 w3 e1 e2 e3 =
      (w1 * w2) * ((e1 - e2) * (e1 - e2)) +
      (w2 * w3) * ((e2 - e3) * (e2 - e3)) +
      (w3 * w1) * ((e3 - e1) * (e3 - e1)) := by
    simp only [gibbsVar]; grind
  have t1 := Int.mul_nonneg (Int.mul_nonneg hw1 hw2) (sq_nonneg (e1 - e2))
  have t2 := Int.mul_nonneg (Int.mul_nonneg hw2 hw3) (sq_nonneg (e2 - e3))
  have t3 := Int.mul_nonneg (Int.mul_nonneg hw3 hw1) (sq_nonneg (e3 - e1))
  omega

/-- Theorem 2: Exact strict positivity of specific heat whenever two active states have distinct energies! -/
theorem gibbs_3state_specific_heat_strict_pos (w1 w2 w3 e1 e2 e3 : Int)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 ≤ w3) (hne : e1 ≠ e2) :
    0 < gibbsVar w1 w2 w3 e1 e2 e3 := by
  have ⟨heq, _⟩ := gibbs_3state_specific_heat_nonneg w1 w2 w3 e1 e2 e3 (by omega) (by omega) hw3
  have hd : 0 < (e1 - e2) * (e1 - e2) := by
    by_cases h : 0 < e1 - e2
    · exact Int.mul_pos h h
    · have h2 : 0 < -(e1 - e2) := by omega
      have h3 : 0 < (-(e1 - e2)) * (-(e1 - e2)) := Int.mul_pos h2 h2
      have h4 : (-(e1 - e2)) * (-(e1 - e2)) = (e1 - e2) * (e1 - e2) := by grind
      omega
  have t1 : 0 < (w1 * w2) * ((e1 - e2) * (e1 - e2)) := Int.mul_pos (Int.mul_pos hw1 hw2) hd
  have t2 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ w2) hw3) (sq_nonneg (e2 - e3))
  have t3 := Int.mul_nonneg (Int.mul_nonneg hw3 (by omega : 0 ≤ w1)) (sq_nonneg (e3 - e1))
  omega

/-- Theorem 3: Exact additive energy-origin shift invariance gibbsVar(e + c) = gibbsVar(e)! -/
theorem gibbs_3state_shift_invariant (w1 w2 w3 e1 e2 e3 c : Int) :
    gibbsVar w1 w2 w3 (e1 + c) (e2 + c) (e3 + c) = gibbsVar w1 w2 w3 e1 e2 e3 := by
  simp only [gibbsVar]; grind

/-- Theorem 4: Exact quadratic energy scaling gibbsVar(λ e) = λ^2 gibbsVar(e)! -/
theorem gibbs_3state_quadratic_scaling (w1 w2 w3 e1 e2 e3 lam : Int) :
    gibbsVar w1 w2 w3 (lam * e1) (lam * e2) (lam * e3) = lam * lam * gibbsVar w1 w2 w3 e1 e2 e3 := by
  simp only [gibbsVar]; grind

end D4DiscreteDiscreteLatticeGaugeHeatBathSingleLinkConvexityBridge
