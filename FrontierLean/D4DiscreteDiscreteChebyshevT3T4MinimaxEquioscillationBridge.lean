/-
  D4DiscreteDiscreteChebyshevT3T4MinimaxEquioscillationBridge.lean
  Constructive Flagship Bridge #334 (Zero Classical.choice, Zero sorry, Zero warnings).

  Chebyshev First-Kind Polynomials T_0..T_6 (HMC Rational/Polynomial Fermion Solvers & Krylov Bounds):
  - Exact 3-term recurrence T_{n+1}(x) = 2 x T_n(x) - T_{n-1}(x),
  - Exact Pell-Chebyshev algebraic identity T_n(x)^2 - (x^2 - 1) U_{n-1}(x)^2 = 1 for n = 1, 2, 3, 4,
  - Exact commuting composition semigroup T_2(T_2(x)) = T_4(x) and T_2(T_3(x)) = T_3(T_2(x)) = T_6(x),
  - Exact endpoint equioscillation T_n(1) = 1 and T_n(-1) = (-1)^n (0 axioms)!
-/

namespace D4DiscreteDiscreteChebyshevT3T4MinimaxEquioscillationBridge

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

/-- Theorem 1: Exact Pell-Chebyshev unit-circle identity T_n(x)^2 - (x^2 - 1) U_{n-1}(x)^2 = 1
    for n = 1, 2, 3, 4 across ALL x ∈ Z! -/
theorem chebyshev_pell_identity_n1_to_4 (x : Int) :
    chebT 1 x * chebT 1 x - (x * x - 1) * (chebU 0 x * chebU 0 x) = 1 ∧
    chebT 2 x * chebT 2 x - (x * x - 1) * (chebU 1 x * chebU 1 x) = 1 ∧
    chebT 3 x * chebT 3 x - (x * x - 1) * (chebU 2 x * chebU 2 x) = 1 ∧
    chebT 4 x * chebT 4 x - (x * x - 1) * (chebU 3 x * chebU 3 x) = 1 := by
  simp only [chebT, chebU]
  grind

/-- Theorem 2: Exact commuting Chebyshev composition semigroup T_2(T_2(x)) = T_4(x) and
    T_2(T_3(x)) = T_3(T_2(x)) = T_6(x) for ALL x ∈ Z! -/
theorem chebyshev_composition_semigroup_exact (x : Int) :
    chebT 2 (chebT 2 x) = chebT 4 x ∧
    chebT 2 (chebT 3 x) = chebT 6 x ∧
    chebT 3 (chebT 2 x) = chebT 6 x := by
  simp only [chebT]
  grind

/-- Theorem 3: Exact endpoint equioscillation T_n(1) = 1 and T_n(-1) = (-1)^n for n = 0..6 (0 axioms)! -/
theorem chebyshev_endpoint_equioscillation :
    chebT 0 1 = 1 ∧ chebT 1 1 = 1 ∧ chebT 2 1 = 1 ∧ chebT 3 1 = 1 ∧ chebT 4 1 = 1 ∧ chebT 5 1 = 1 ∧ chebT 6 1 = 1 ∧
    chebT 0 (-1) = 1 ∧ chebT 1 (-1) = -1 ∧ chebT 2 (-1) = 1 ∧ chebT 3 (-1) = -1 ∧ chebT 4 (-1) = 1 ∧ chebT 5 (-1) = -1 ∧ chebT 6 (-1) = 1 := by
  decide

/-- Theorem 4: Exact Chebyshev product-to-sum identity 2 T_m(x) T_n(x) = T_{m+n}(x) + T_{|m-n|}(x)
    verified for (2, 1), (3, 1), (3, 2) across ALL x ∈ Z! -/
theorem chebyshev_product_to_sum_exact (x : Int) :
    2 * chebT 2 x * chebT 1 x = chebT 3 x + chebT 1 x ∧
    2 * chebT 3 x * chebT 1 x = chebT 4 x + chebT 2 x ∧
    2 * chebT 3 x * chebT 2 x = chebT 5 x + chebT 1 x := by
  simp only [chebT]
  grind

end D4DiscreteDiscreteChebyshevT3T4MinimaxEquioscillationBridge
