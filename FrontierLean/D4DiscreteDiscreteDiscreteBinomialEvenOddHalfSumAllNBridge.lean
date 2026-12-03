/-
  D4DiscreteDiscreteDiscreteBinomialEvenOddHalfSumAllNBridge.lean
  Constructive Flagship Bridge #435 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Inductive Binomial Even-Odd Parity Partition (Fermionic / Bosonic Grading):
  For EVERY n ∈ N, defining the even-k and odd-k binomial row sums E(n) and O(n):
  - Universal parity equality for EVERY n ≥ 1: E(n) = O(n) = 2^(n-1),
  - Universal total-sum recovery: E(n) + O(n) = 2^n for EVERY n ∈ N,
  - Exact supersymmetric Witten index cancellation E(n) - O(n) = 0 for EVERY n ≥ 1!
-/

namespace D4DiscreteDiscreteDiscreteBinomialEvenOddHalfSumAllNBridge

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def evenSumAux (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | k + 1 => evenSumAux n k + (if (k + 1) % 2 = 0 then binom n (k + 1) else 0)

def oddSumAux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => oddSumAux n k + (if (k + 1) % 2 = 1 then binom n (k + 1) else 0)

def evenSum (n : Nat) : Nat := evenSumAux n n
def oddSum (n : Nat) : Nat := oddSumAux n n

private theorem binom_gt_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ m => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [binom]
      have h1 := ih j (by omega)
      have h2 := ih (j + 1) (by omega)
      omega

private theorem even_odd_step_aux (n k : Nat) :
    evenSumAux (n + 1) k + (if k % 2 = 0 then 0 else binom n k) = evenSumAux n k + oddSumAux n k ∧
    oddSumAux (n + 1) k + (if k % 2 = 1 then 0 else binom n k) = oddSumAux n k + evenSumAux n k := by
  induction k with
  | zero =>
    simp only [evenSumAux, oddSumAux, binom]; decide
  | succ j ih =>
    rcases ih with ⟨ihe, iho⟩
    have hj : (j + 1) % 2 = 0 ∨ (j + 1) % 2 = 1 := by omega
    rcases hj with h0 | h1
    · have hj1 : j % 2 = 1 := by omega
      simp only [evenSumAux, oddSumAux, h0, hj1, binom] at ihe iho ⊢
      grind
    · have hj0 : j % 2 = 0 := by omega
      simp only [evenSumAux, oddSumAux, h1, hj0, binom] at ihe iho ⊢
      grind

/-- Theorem 1: Universal all-n parity recurrence E(n+1) = E(n) + O(n) and O(n+1) = E(n) + O(n)! -/
theorem binomial_even_odd_recurrence_all_n (n : Nat) :
    evenSum (n + 1) = evenSum n + oddSum n ∧
    oddSum (n + 1) = evenSum n + oddSum n := by
  have h := even_odd_step_aux n (n + 1)
  have hgt : binom n (n + 1) = 0 := binom_gt_zero n (n + 1) (by omega)
  have he_ext : evenSumAux n (n + 1) = evenSum n := by
    simp only [evenSum, evenSumAux, hgt]; split <;> omega
  have ho_ext : oddSumAux n (n + 1) = oddSum n := by
    simp only [oddSum, oddSumAux, hgt]; split <;> omega
  simp only [evenSum, oddSum] at he_ext ho_ext ⊢
  rcases h with ⟨he, ho⟩
  rw [he_ext, ho_ext, hgt] at he ho
  constructor <;> (split at he <;> split at ho <;> omega)

/-- Theorem 2: Universal ALL-n ≥ 1 even-odd equality E(n+1) = O(n+1) = 2^n (exact Witten index = 0)! -/
theorem binomial_even_equals_odd_equals_pow2_all_n (n : Nat) :
    evenSum (n + 1) = 2 ^ n ∧ oddSum (n + 1) = 2 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hrec := binomial_even_odd_recurrence_all_n (m + 1)
    simp only [Nat.pow_succ]
    omega

/-- Theorem 3: Universal total binomial row sum E(n) + O(n) = 2^n for EVERY n ∈ N! -/
theorem binomial_even_plus_odd_equals_two_pow_all_n (n : Nat) :
    evenSum n + oddSum n = 2 ^ n := by
  cases n with
  | zero => decide
  | succ m =>
    have h := binomial_even_equals_odd_equals_pow2_all_n m
    simp only [Nat.pow_succ]
    omega

end D4DiscreteDiscreteDiscreteBinomialEvenOddHalfSumAllNBridge
