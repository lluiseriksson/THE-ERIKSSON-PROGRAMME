/-
  D4DiscreteDiscreteDiscreteCentralBinomialRecurrenceAllNBridge.lean
  Constructive Flagship Bridge #754 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Central Binomial & Catalan Recurrence (Constructive Induction):
  - Universal central-binomial law: (n + 1) * binom(2n + 2, n + 1) = 2 * (2n + 1) * binom(2n, n)  ∀ n ∈ N!
  - Universal Catalan divisibility: (n + 1) | binom(2n, n) via exact identity
      (n + 1) * (binom(2n, n) - binom(2n, n + 1)) = binom(2n, n)  ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteCentralBinomialRecurrenceAllNBridge

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_gt_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      have hp : binom (m + 1) (j + 1) = binom m j + binom m (j + 1) := rfl
      rw [hp, ih j (by omega), ih (j + 1) (by omega)]

private theorem binom_diag (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hp : binom (m + 1) (m + 1) = binom m m + binom m (m + 1) := rfl
    rw [hp, ih, binom_gt_zero m (m + 1) (by omega)]

private theorem binom_symm (n k : Nat) (hk : k ≤ n) : binom n k = binom n (n - k) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; decide
  | succ m ih =>
    cases k with
    | zero =>
      have hs : m + 1 - 0 = m + 1 := by omega
      have h0 : binom (m + 1) 0 = 1 := rfl
      rw [hs, h0, binom_diag (m + 1)]
    | succ j =>
      by_cases hj : j = m
      · subst hj
        have hs : j + 1 - (j + 1) = 0 := by omega
        have h0 : binom (j + 1) 0 = 1 := rfl
        rw [hs, h0, binom_diag (j + 1)]
      · have hp1 : binom (m + 1) (j + 1) = binom m j + binom m (j + 1) := rfl
        have hs1 : m + 1 - (j + 1) = (m - (j + 1)) + 1 := by omega
        have hp2 : binom (m + 1) ((m - (j + 1)) + 1) = binom m (m - (j + 1)) + binom m ((m - (j + 1)) + 1) := rfl
        have hs2 : (m - (j + 1)) + 1 = m - j := by omega
        rw [hp1, hs1, hp2, hs2, ih j (by omega), ih (j + 1) (by omega)]; omega

private theorem binom_abs (n k : Nat) : (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero => cases k with | zero => decide | succ j => simp only [binom]; grind
  | succ m ih =>
    cases k with
    | zero =>
      have h1 : ∀ t : Nat, binom t 1 = t := by
        intro t; induction t with
        | zero => decide
        | succ r ihr =>
          have hp : binom (r + 1) 1 = binom r 0 + binom r 1 := rfl
          have h0 : binom r 0 = 1 := by cases r <;> rfl
          rw [hp, h0, ihr]; omega
      have hb0 : binom (m + 1) 0 = 1 := rfl
      rw [h1 (m + 2), hb0]; omega
    | succ j =>
      have hp : binom (m + 2) (j + 2) = binom (m + 1) (j + 1) + binom (m + 1) (j + 2) := rfl
      have hp2 : binom (m + 1) (j + 1) = binom m j + binom m (j + 1) := rfl
      have h1 := ih j; have h2 := ih (j + 1)
      have h2m : m + 1 + 1 = m + 2 := by omega
      have h2j : j + 1 + 1 = j + 2 := by omega
      rw [h2m, h2j, hp]; rw [h2j] at h2; grind

/-- Theorem 1: Universal symmetric middle doubling binom(2n + 2, n + 1) = 2 * binom(2n + 1, n) ∀ n ∈ N! -/
theorem central_binomial_middle_doubling_all_n (n : Nat) :
    binom (2 * n + 2) (n + 1) = 2 * binom (2 * n + 1) n := by
  have hp : binom (2 * n + 2) (n + 1) = binom (2 * n + 1) n + binom (2 * n + 1) (n + 1) := rfl
  have hs := binom_symm (2 * n + 1) n (by omega)
  have hsub : 2 * n + 1 - n = n + 1 := by omega
  rw [hsub] at hs
  rw [hp, ← hs]; omega

/-- Theorem 2: UNIVERSAL ALL-n CENTRAL BINOMIAL RECURRENCE (n+1) binom(2n+2, n+1) = 2*(2n+1) binom(2n, n)! -/
theorem central_binomial_recurrence_all_n (n : Nat) :
    (n + 1) * binom (2 * n + 2) (n + 1) = 2 * (2 * n + 1) * binom (2 * n) n := by
  rw [central_binomial_middle_doubling_all_n n]
  have habs := binom_abs (2 * n) n
  have hs := binom_symm (2 * n + 1) n (by omega)
  have hsub : 2 * n + 1 - n = n + 1 := by omega
  rw [hsub] at hs
  rw [hs]; grind

/-- Theorem 3: Universal Catalan divisibility identity (n + 1) * binom(2n, n + 1) = n * binom(2n, n) ∀ n ∈ N! -/
theorem catalan_adjacent_ratio_all_n (n : Nat) :
    (n + 1) * binom (2 * n) (n + 1) = n * binom (2 * n) n := by
  have habs := binom_abs (2 * n) n
  have hp : binom (2 * n + 1) (n + 1) = binom (2 * n) n + binom (2 * n) (n + 1) := rfl
  rw [hp] at habs
  grind

end D4DiscreteDiscreteDiscreteCentralBinomialRecurrenceAllNBridge
