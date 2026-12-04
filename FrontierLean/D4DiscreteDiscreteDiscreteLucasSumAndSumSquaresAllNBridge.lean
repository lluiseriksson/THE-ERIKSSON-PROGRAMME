/-
  D4DiscreteDiscreteDiscreteLucasSumAndSumSquaresAllNBridge.lean
  Constructive Flagship Bridge #772 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Lucas-Sequence Summation & Golden-Square Identities (Constructive Induction):
  - Prefix sum:      Σ_{k=0}^n L_k   = L_{n+2} - 1     ∀ n ∈ N!
  - Sum of squares:  Σ_{k=0}^n L_k^2 = L_n * L_{n+1} + 2 ∀ n ∈ N!
  - Odd-index sum:   Σ_{k=0}^{n-1} L_{2k+1} = L_{2n} - 2 ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteLucasSumAndSumSquaresAllNBridge

def lucas : Nat → Nat
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

def sumLuc : Nat → Nat
  | 0 => lucas 0
  | n + 1 => sumLuc n + lucas (n + 1)

def sumLucSq : Nat → Nat
  | 0 => lucas 0 * lucas 0
  | n + 1 => sumLucSq n + lucas (n + 1) * lucas (n + 1)

def sumOddLuc : Nat → Nat
  | 0 => 0
  | n + 1 => sumOddLuc n + lucas (2 * n + 1)

/-- Theorem 1: Universal Lucas prefix sum Σ_{k=0}^n L_k + 1 = L_{n+2} ∀ n ∈ N! -/
theorem lucas_prefix_sum_all_n (n : Nat) :
    sumLuc n + 1 = lucas (n + 2) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hs : sumLuc (m + 1) = sumLuc m + lucas (m + 1) := rfl
    have h3 : m + 1 + 2 = m + 3 := by omega
    have hl : lucas (m + 3) = lucas (m + 2) + lucas (m + 1) := rfl
    rw [hs, h3, hl]; omega

/-- Theorem 2: Universal Lucas sum of squares Σ_{k=0}^n L_k^2 = L_n * L_{n+1} + 2 ∀ n ∈ N! -/
theorem lucas_sum_squares_all_n (n : Nat) :
    sumLucSq n = lucas n * lucas (n + 1) + 2 := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hs : sumLucSq (m + 1) = sumLucSq m + lucas (m + 1) * lucas (m + 1) := rfl
    have h2 : m + 1 + 1 = m + 2 := by omega
    have hl : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
    rw [hs, ih, h2, hl]; grind

/-- Theorem 3: Universal odd-index Lucas sum Σ_{k=0}^{n-1} L_{2k+1} + 2 = L_{2n} ∀ n ∈ N! -/
theorem lucas_odd_index_sum_all_n (n : Nat) :
    sumOddLuc n + 2 = lucas (2 * n) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hs : sumOddLuc (m + 1) = sumOddLuc m + lucas (2 * m + 1) := rfl
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    have hl : lucas (2 * m + 2) = lucas (2 * m + 1) + lucas (2 * m) := rfl
    rw [hs, h2, hl]; omega

end D4DiscreteDiscreteDiscreteLucasSumAndSumSquaresAllNBridge
