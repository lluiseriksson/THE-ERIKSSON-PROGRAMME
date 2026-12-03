/-
  D4DiscreteLegendreOrthogonalPolynomialRecurrenceBridge.lean
  Constructive Flagship Bridge #265 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Cleared-Denominator Legendre Polynomials P_0..P_4 (S^2 Partial-Wave Decomposition):
  - P0(x) = 1, P1(x) = x, 2*P2(x) = 3x^2 - 1, 2*P3(x) = 5x^3 - 3x, 8*P4(x) = 35x^4 - 30x^2 + 3,
  - Exact normalization P_n(1) = 1 and parity P_n(-x) = (-1)^n P_n(x) for n = 0..4,
  - Exact Bonnet three-term recurrence identities at n = 1, 2, 3,
  - Exact Sturm-Liouville Legendre ODE eigenvalue equation (1 - x^2) P_n'' - 2x P_n' = -n(n+1) P_n!
-/

namespace D4DiscreteLegendreOrthogonalPolynomialRecurrenceBridge

def p0 (_ : Int) : Int := 1
def p1 (x : Int) : Int := x
def p2x2 (x : Int) : Int := 3 * (x * x) - 1
def p3x2 (x : Int) : Int := 5 * (x * (x * x)) - 3 * x
def p4x8 (x : Int) : Int := 35 * ((x * x) * (x * x)) - 30 * (x * x) + 3

/-- Theorem 1: Exact endpoint normalization P_n(1) = 1 (cleared denominators 1, 1, 2, 2, 8)
    and exact parity P_n(-x) = (-1)^n P_n(x) for ALL x ∈ Z and n = 0, 1, 2, 3, 4! -/
theorem legendre_normalization_and_parity (x : Int) :
    (p0 1 = 1 ∧ p1 1 = 1 ∧ p2x2 1 = 2 ∧ p3x2 1 = 2 ∧ p4x8 1 = 8) ∧
    (p0 (-x) = p0 x ∧ p1 (-x) = -p1 x ∧ p2x2 (-x) = p2x2 x ∧
     p3x2 (-x) = -p3x2 x ∧ p4x8 (-x) = p4x8 x) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, ?_, ?_, ?_⟩⟩
  · simp only [p2x2, Int.neg_mul_neg]
  · simp only [p3x2]
    rw [Int.neg_mul_neg x x, Int.neg_mul x (x * x), Int.mul_neg 5, Int.mul_neg 3]
    omega
  · simp only [p4x8, Int.neg_mul_neg]

/-- Theorem 2: Exact Bonnet three-term recurrence relations (cleared denominators):
    - 3 * x * P_1(x) = 2 * P_2(x) + P_0(x),
    - 5 * x * (2 P_2(x)) = 3 * (2 P_3(x)) + 2 * (2 P_1(x)),
    - 7 * x * (4 * (2 P_3(x))) = 4 * (8 P_4(x)) + 3 * (4 * (2 P_2(x)))! -/
theorem legendre_bonnet_three_term_recurrences (x : Int) :
    (3 * x * p1 x = p2x2 x + p0 x) ∧
    (5 * x * p2x2 x = 3 * p3x2 x + 4 * p1 x) ∧
    (28 * x * p3x2 x = 4 * p4x8 x + 12 * p2x2 x) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [p0, p1, p2x2, Int.mul_assoc]; omega
  · simp only [p1, p2x2, p3x2, Int.mul_sub, Int.mul_one]
    have e1 : 5 * x * (3 * (x * x)) = 15 * (x * (x * x)) := by
      rw [Int.mul_assoc 5 x (3 * (x * x)), Int.mul_left_comm x 3 (x * x), ← Int.mul_assoc 5 3]; rfl
    rw [e1]; omega
  · simp only [p2x2, p3x2, p4x8, Int.mul_sub, Int.mul_add]
    have e1 : 28 * x * (5 * (x * (x * x))) = 140 * ((x * x) * (x * x)) := by
      rw [Int.mul_assoc 28 x (5 * (x * (x * x))), Int.mul_left_comm x 5 (x * (x * x)),
          ← Int.mul_assoc 28 5, ← Int.mul_assoc x x (x * x)]; rfl
    have e2 : 28 * x * (3 * x) = 84 * (x * x) := by
      rw [Int.mul_assoc 28 x (3 * x), Int.mul_left_comm x 3 x, ← Int.mul_assoc 28 3]; rfl
    rw [e1, e2]; omega

/-- Theorem 3: Exact Sturm-Liouville Legendre ODE eigenvalue equations
    (1 - x^2) P_n''(x) - 2 x P_n'(x) = -n(n+1) P_n(x) for n = 2 (λ = 6), n = 3 (λ = 12), n = 4 (λ = 20)! -/
theorem legendre_sturm_liouville_eigenvalues (x : Int) :
    ((1 - x * x) * 6 - 2 * x * (6 * x) = -6 * p2x2 x) ∧
    ((1 - x * x) * (30 * x) - 2 * x * (15 * (x * x) - 3) = -12 * p3x2 x) ∧
    ((1 - x * x) * (420 * (x * x) - 60) - 2 * x * (140 * (x * (x * x)) - 60 * x) = -20 * p4x8 x) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [p2x2, Int.sub_mul, Int.one_mul, Int.mul_sub]
    have e1 : 2 * x * (6 * x) = 12 * (x * x) := by
      rw [Int.mul_assoc 2 x (6 * x), Int.mul_left_comm x 6 x, ← Int.mul_assoc 2 6]; rfl
    rw [e1, Int.mul_comm (x * x) 6]; omega
  · simp only [p3x2, Int.sub_mul, Int.one_mul, Int.mul_sub]
    have e1 : x * x * (30 * x) = 30 * (x * (x * x)) := by
      rw [Int.mul_left_comm (x * x) 30 x, Int.mul_comm (x * x) x]
    have e2 : 2 * x * (15 * (x * x)) = 30 * (x * (x * x)) := by
      rw [Int.mul_assoc 2 x (15 * (x * x)), Int.mul_left_comm x 15 (x * x), ← Int.mul_assoc 2 15]; rfl
    have e3 : 2 * x * 3 = 6 * x := by rw [Int.mul_comm (2 * x) 3, ← Int.mul_assoc 3 2 x]; rfl
    rw [e1, e2, e3]; omega
  · simp only [p4x8, Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_add]
    have e1 : x * x * (420 * (x * x)) = 420 * ((x * x) * (x * x)) := Int.mul_left_comm (x * x) 420 (x * x)
    have e2 : x * x * 60 = 60 * (x * x) := Int.mul_comm (x * x) 60
    have e3 : 2 * x * (140 * (x * (x * x))) = 280 * ((x * x) * (x * x)) := by
      rw [Int.mul_assoc 2 x (140 * (x * (x * x))), Int.mul_left_comm x 140 (x * (x * x)),
          ← Int.mul_assoc 2 140, ← Int.mul_assoc x x (x * x)]; rfl
    have e4 : 2 * x * (60 * x) = 120 * (x * x) := by
      rw [Int.mul_assoc 2 x (60 * x), Int.mul_left_comm x 60 x, ← Int.mul_assoc 2 60]; rfl
    rw [e1, e2, e3, e4]; omega

end D4DiscreteLegendreOrthogonalPolynomialRecurrenceBridge
