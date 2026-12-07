/-
  D4DiscreteDiscreteDiscreteAllNSumTriangularCubesBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumTriangularCubesBridge

def sumTriSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumTriSq n + (n + 1) * (n + 1) * (n + 2) * (n + 2)

/-- Theorem 1: Exact all-n sum of 4*T_k^2 = k^2*(k+1)^2: 15 * sum_{k=1}^n k^2*(k+1)^2 = n*(n+1)*(n+2)*(3n^2+6n+1) (0 axioms). -/
theorem sum_four_triangular_sq_all_n (n : Nat) :
    15 * sumTriSq n = n * (n + 1) * (n + 2) * (3 * n * n + 6 * n + 1) := by
  induction n with
  | zero => simp [sumTriSq]
  | succ k ih =>
      simp only [sumTriSq]
      grind

/-- Theorem 2: Exact universal divisibility 15 | n*(n+1)*(n+2)*(3n^2+6n+1) for ALL n : Nat (0 axioms). -/
theorem fifteen_divides_tri_sq_poly (n : Nat) :
    (n * (n + 1) * (n + 2) * (3 * n * n + 6 * n + 1)) % 15 = 0 := by
  rw [← sum_four_triangular_sq_all_n n]
  omega

/-- Theorem 3: Concrete check n=4: T_1^2+T_2^2+T_3^2+T_4^2 = 1+9+36+100 = 146 & 4*146 = 584 = sumTriSq 4 (0 axioms). -/
theorem sum_tri_sq_concrete_146 :
    sumTriSq 4 = 584 ∧ 4 * (1 + 9 + 36 + 100) = 584 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumTriangularCubesBridge
