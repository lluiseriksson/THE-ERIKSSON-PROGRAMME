/-
  D4DiscreteDiscreteDiscreteChebyshevUBoundaryAndZeroValuesAllNBridge.lean
  Constructive Flagship Bridge #744 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Chebyshev Second-Kind Polynomial U_n (SU(2) Spin-(n/2) Character!) Boundary & Zero Laws:
  - SU(2) identity-element character dimension: U_n(1) = n + 1  ∀ n ∈ N!
  - SU(2) center-element (-I) character sign:   U_n(-1) = (-1)^n * (n + 1)  ∀ n ∈ N!
  - SU(2) equator (tr U = 0) character law:     U_{2k}(0) = (-1)^k and U_{2k+1}(0) = 0  ∀ k ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteChebyshevUBoundaryAndZeroValuesAllNBridge

def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Universal SU(2) dimension law U_n(1) = n + 1 ∀ n ∈ N! -/
theorem chebU_at_one_eq_dim_all_n (n : Nat) :
    chebU n 1 = (n : Int) + 1 ∧ chebU (n + 1) 1 = (n : Int) + 2 := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h2 : m + 1 + 1 = m + 2 := by omega
    have hu : chebU (m + 2) 1 = 2 * 1 * chebU (m + 1) 1 - chebU m 1 := rfl
    rw [h2, hu]; grind

/-- Theorem 2: Universal SU(2) center-element law U_n(-1) = (-1)^n * (n + 1) ∀ n ∈ N! -/
theorem chebU_at_neg_one_center_all_n (n : Nat) :
    chebU n (-1) = altSign n * ((n : Int) + 1) ∧
    chebU (n + 1) (-1) = altSign (n + 1) * ((n : Int) + 2) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h2 : m + 1 + 1 = m + 2 := by omega
    have hu : chebU (m + 2) (-1) = 2 * (-1) * chebU (m + 1) (-1) - chebU m (-1) := rfl
    have hs1 : altSign (m + 1) = -altSign m := rfl
    have hs2 : altSign (m + 2) = -altSign (m + 1) := rfl
    rw [h2, hu, hs2, hs1]; rw [hs1] at ih; grind

/-- Theorem 3: Universal SU(2) equator law U_{2k}(0) = (-1)^k and U_{2k+1}(0) = 0 ∀ k ∈ N! -/
theorem chebU_at_zero_equator_all_k (k : Nat) :
    chebU (2 * k) 0 = altSign k ∧ chebU (2 * k + 1) 0 = 0 := by
  induction k with
  | zero => decide
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    have hu1 : chebU (2 * m + 2) 0 = 2 * 0 * chebU (2 * m + 1) 0 - chebU (2 * m) 0 := rfl
    have hu2 : chebU ((2 * m + 1) + 2) 0 = 2 * 0 * chebU (2 * m + 2) 0 - chebU (2 * m + 1) 0 := rfl
    have hs : altSign (m + 1) = -altSign m := rfl
    rw [h2, h1, hu1, hu2, hs]; grind

end D4DiscreteDiscreteDiscreteChebyshevUBoundaryAndZeroValuesAllNBridge
