/-
  D4DiscreteDiscreteDiscretePascalSymmetryBinomAllNKBridge.lean
  Constructive Flagship Bridge #714 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-(n, k) Pascal Triangle Reflection Symmetry (Constructive Induction):
  - Universal symmetry: binom(n, k) = binom(n, n - k)  ∀ n, k ∈ N with k ≤ n!
  - Universal boundary laws: binom(n, 0) = 1, binom(n, n) = 1, binom(n, 1) = n, binom(n, n - 1) = n (n ≥ 1)!
-/

namespace D4DiscreteDiscreteDiscretePascalSymmetryBinomAllNKBridge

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

/-- Theorem 1: Universal diagonal boundary binom(n, n) = 1 ∀ n ∈ N! -/
theorem binom_diag_eq_one_all_n (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hp : binom (m + 1) (m + 1) = binom m m + binom m (m + 1) := rfl
    rw [hp, ih, binom_gt_zero m (m + 1) (by omega)]

/-- Theorem 2: UNIVERSAL ALL-(n, k) PASCAL SYMMETRY binom(n, k) = binom(n, n - k) ∀ k ≤ n! -/
theorem pascal_symmetry_all_nk (n k : Nat) (hk : k ≤ n) :
    binom n k = binom n (n - k) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; decide
  | succ m ih =>
    cases k with
    | zero =>
      have hsub : m + 1 - 0 = m + 1 := by omega
      have hb0 : binom (m + 1) 0 = 1 := rfl
      rw [hsub, hb0, binom_diag_eq_one_all_n (m + 1)]
    | succ j =>
      by_cases hj : j = m
      · subst hj
        have hsub : j + 1 - (j + 1) = 0 := by omega
        have hb0 : binom (j + 1) 0 = 1 := rfl
        rw [hsub, hb0, binom_diag_eq_one_all_n (j + 1)]
      · have hp1 : binom (m + 1) (j + 1) = binom m j + binom m (j + 1) := rfl
        have hsub : m + 1 - (j + 1) = (m - (j + 1)) + 1 := by omega
        have hp2 : binom (m + 1) ((m - (j + 1)) + 1) =
                   binom m (m - (j + 1)) + binom m ((m - (j + 1)) + 1) := rfl
        have hsub2 : (m - (j + 1)) + 1 = m - j := by omega
        rw [hp1, hsub, hp2, hsub2, ih j (by omega), ih (j + 1) (by omega)]
        omega

/-- Theorem 3: Universal linear binomial symmetry binom(n + 1, 1) = binom(n + 1, n) = n + 1 ∀ n ∈ N! -/
theorem binom_linear_symmetry_all_n (n : Nat) :
    binom (n + 1) 1 = n + 1 ∧ binom (n + 1) n = n + 1 := by
  have h1 : ∀ t : Nat, binom t 1 = t := by
    intro t; induction t with
    | zero => decide
    | succ r ihr =>
      have hp : binom (r + 1) 1 = binom r 0 + binom r 1 := rfl
      have h0 : binom r 0 = 1 := by cases r <;> rfl
      rw [hp, h0, ihr]; omega
  constructor
  · exact h1 (n + 1)
  · have hs := pascal_symmetry_all_nk (n + 1) 1 (by omega)
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub] at hs
    rw [← hs, h1 (n + 1)]

end D4DiscreteDiscreteDiscretePascalSymmetryBinomAllNKBridge
