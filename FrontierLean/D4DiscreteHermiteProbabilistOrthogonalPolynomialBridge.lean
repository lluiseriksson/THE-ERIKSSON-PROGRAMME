/-
  D4DiscreteHermiteProbabilistOrthogonalPolynomialBridge.lean
  Constructive Flagship Bridge #296 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Probabilist Hermite Polynomials He_0..He_4 (Gaussian Free Field / Wick Basis):
  - He_0(x) = 1, He_1(x) = x, He_2(x) = x^2 - 1, He_3(x) = x^3 - 3x, He_4(x) = x^4 - 6x^2 + 3,
  - Exact three-term recurrence He_{n+1}(x) = x * He_n(x) - n * He_{n-1}(x) for n = 1, 2, 3,
  - Exact Ornstein-Uhlenbeck / Bakry-Émery generator eigenvalue equation:
      He_n''(x) - x * He_n'(x) = -n * He_n(x)  for n = 1, 2, 3, 4 (exact spectral gap λ_1 = 1!),
  - Exact parity He_n(-x) = (-1)^n He_n(x)!
-/

namespace D4DiscreteHermiteProbabilistOrthogonalPolynomialBridge

def he0 (_ : Int) : Int := 1
def he1 (x : Int) : Int := x
def he2 (x : Int) : Int := x * x - 1
def he3 (x : Int) : Int := x * (x * x) - 3 * x
def he4 (x : Int) : Int := (x * x) * (x * x) - 6 * (x * x) + 3

/-- Theorem 1: Exact Hermite three-term recurrence He_{n+1}(x) = x * He_n(x) - n * He_{n-1}(x)
    for n = 1, 2, 3 and ALL x ∈ Z! -/
theorem hermite_three_term_recurrence (x : Int) :
    (he2 x = x * he1 x - 1 * he0 x) ∧
    (he3 x = x * he2 x - 2 * he1 x) ∧
    (he4 x = x * he3 x - 3 * he2 x) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [he0, he1, he2]; omega
  · simp only [he1, he2, he3, Int.mul_sub, Int.mul_one]; omega
  · simp only [he2, he3, he4, Int.mul_sub, Int.mul_one]
    have e1 : x * (x * (x * x)) = (x * x) * (x * x) := (Int.mul_assoc x x (x * x)).symm
    have e2 : x * (3 * x) = 3 * (x * x) := Int.mul_left_comm x 3 x
    rw [e1, e2]; omega

/-- Theorem 2: Exact Ornstein-Uhlenbeck / Bakry-Émery spectral-gap eigenvalue equations
    L_OU(He_n) = He_n''(x) - x * He_n'(x) = -n * He_n(x) for n = 1, 2, 3, 4! -/
theorem hermite_ornstein_uhlenbeck_eigenvalues (x : Int) :
    (0 - x * 1 = -1 * he1 x) ∧
    (2 - x * (2 * x) = -2 * he2 x) ∧
    (6 * x - x * (3 * (x * x) - 3) = -3 * he3 x) ∧
    ((12 * (x * x) - 12) - x * (4 * (x * (x * x)) - 12 * x) = -4 * he4 x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [he1, Int.mul_one]; omega
  · simp only [he2, Int.mul_sub, Int.mul_one]
    rw [Int.mul_left_comm x 2 x]; omega
  · simp only [he3, Int.mul_sub]
    have e1 : x * (3 * (x * x)) = 3 * (x * (x * x)) := Int.mul_left_comm x 3 (x * x)
    have e2 : x * 3 = 3 * x := Int.mul_comm x 3
    rw [e1, e2]; omega
  · simp only [he4, Int.mul_sub, Int.mul_add]
    have e1 : x * (4 * (x * (x * x))) = 4 * ((x * x) * (x * x)) := by
      rw [Int.mul_left_comm x 4 (x * (x * x)), ← Int.mul_assoc x x (x * x)]
    have e2 : x * (12 * x) = 12 * (x * x) := Int.mul_left_comm x 12 x
    rw [e1, e2]; omega

/-- Theorem 3: Exact Hermite parity He_n(-x) = (-1)^n He_n(x) for n = 0..4 and ALL x ∈ Z! -/
theorem hermite_parity_exact (x : Int) :
    (he0 (-x) = he0 x) ∧
    (he1 (-x) = -he1 x) ∧
    (he2 (-x) = he2 x) ∧
    (he3 (-x) = -he3 x) ∧
    (he4 (-x) = he4 x) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · simp only [he2, Int.neg_mul_neg]
  · simp only [he3]
    rw [Int.neg_mul_neg x x, Int.neg_mul x (x * x), Int.mul_neg 3 x]; omega
  · simp only [he4, Int.neg_mul_neg]

end D4DiscreteHermiteProbabilistOrthogonalPolynomialBridge
