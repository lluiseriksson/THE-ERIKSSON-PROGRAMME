/-
  D4DiscreteDiscreteDiscreteBinomialThirdMomentZeroSkewnessAllNBridge.lean
  Constructive Flagship Bridge #722 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Binomial Third-Moment & Exact Zero-Skewness Theorem (Constructive Induction):
  - Exact third moment:   8 * Σ_{k=0}^n k^3 * binom(n, k) = n^2 * (n + 3) * 2^n   ∀ n ∈ N!
  - Exact second moment:  4 * Σ_{k=0}^n k^2 * binom(n, k) = n * (n + 1) * 2^n     ∀ n ∈ N!
  - Exact zero skewness:  8 * thirdMom(n) - 12 * n * secondMom(n) + 6 * n^2 * firstMom(n) - n^3 * 2^n = 0 ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteBinomialThirdMomentZeroSkewnessAllNBridge

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

def rowSum (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | k + 1 => rowSum n k + binom n (k + 1)

def firstMom (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => firstMom n k + (k + 1) * binom n (k + 1)

def secondMom (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => secondMom n k + (k + 1) * (k + 1) * binom n (k + 1)

def thirdMom (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => thirdMom n k + (k + 1) * (k + 1) * (k + 1) * binom n (k + 1)

private theorem binom_gt_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      have hp : binom (m + 1) (j + 1) = binom m j + binom m (j + 1) := rfl
      rw [hp, ih j (by omega), ih (j + 1) (by omega)]

private theorem rowSum_eq_pow2 (n : Nat) : rowSum n n = pow2 n := by
  have hstep : ∀ m k : Nat, rowSum (m + 1) (k + 1) = rowSum m k + rowSum m (k + 1) := by
    intro m k; induction k with
    | zero =>
      simp only [rowSum]
      have h0 : binom (m + 1) 0 = 1 := rfl
      have h1 : binom m 0 = 1 := by cases m <;> rfl
      have hp : binom (m + 1) 1 = binom m 0 + binom m 1 := rfl
      rw [h0, hp, h1]
    | succ j ih =>
      have ha : rowSum (m + 1) (j + 2) = rowSum (m + 1) (j + 1) + binom (m + 1) (j + 2) := rfl
      have hb : rowSum m (j + 1) = rowSum m j + binom m (j + 1) := rfl
      have hc : rowSum m (j + 2) = rowSum m (j + 1) + binom m (j + 2) := rfl
      have hp : binom (m + 1) (j + 2) = binom m (j + 1) + binom m (j + 2) := rfl
      have h2 : j + 1 + 1 = j + 2 := by omega
      rw [h2, ha, ih, hb, hc, hp]; omega
  induction n with
  | zero => decide
  | succ m ih =>
    rw [hstep m m]
    have hc : rowSum m (m + 1) = rowSum m m + binom m (m + 1) := rfl
    have hp : pow2 (m + 1) = 2 * pow2 m := rfl
    rw [hc, binom_gt_zero m (m + 1) (by omega), ih, hp]; omega

private theorem firstMom_step (m k : Nat) :
    firstMom (m + 1) (k + 1) = firstMom m (k + 1) + firstMom m k + rowSum m k := by
  induction k with
  | zero =>
    simp only [firstMom, rowSum, Nat.zero_add]
    have hp : binom (m + 1) 1 = binom m 0 + binom m 1 := rfl
    rw [hp]; omega
  | succ j ih =>
    have hf1 : firstMom (m + 1) (j + 2) = firstMom (m + 1) (j + 1) + (j + 2) * binom (m + 1) (j + 2) := rfl
    have hf2 : firstMom m (j + 2) = firstMom m (j + 1) + (j + 2) * binom m (j + 2) := rfl
    have hf3 : firstMom m (j + 1) = firstMom m j + (j + 1) * binom m (j + 1) := rfl
    have hr : rowSum m (j + 1) = rowSum m j + binom m (j + 1) := rfl
    have hp : binom (m + 1) (j + 2) = binom m (j + 1) + binom m (j + 2) := rfl
    have h2 : j + 1 + 1 = j + 2 := by omega
    rw [h2, hf1, ih, hf2, hf3, hr, hp]; grind

private theorem secondMom_step (m k : Nat) :
    secondMom (m + 1) (k + 1) =
    secondMom m (k + 1) + secondMom m k + 2 * firstMom m k + rowSum m k := by
  induction k with
  | zero =>
    simp only [secondMom, firstMom, rowSum, Nat.zero_add]
    have hp : binom (m + 1) 1 = binom m 0 + binom m 1 := rfl
    rw [hp]; omega
  | succ j ih =>
    have hs1 : secondMom (m + 1) (j + 2) = secondMom (m + 1) (j + 1) + (j + 2) * (j + 2) * binom (m + 1) (j + 2) := rfl
    have hs2 : secondMom m (j + 2) = secondMom m (j + 1) + (j + 2) * (j + 2) * binom m (j + 2) := rfl
    have hs3 : secondMom m (j + 1) = secondMom m j + (j + 1) * (j + 1) * binom m (j + 1) := rfl
    have hf : firstMom m (j + 1) = firstMom m j + (j + 1) * binom m (j + 1) := rfl
    have hr : rowSum m (j + 1) = rowSum m j + binom m (j + 1) := rfl
    have hp : binom (m + 1) (j + 2) = binom m (j + 1) + binom m (j + 2) := rfl
    have h2 : j + 1 + 1 = j + 2 := by omega
    rw [h2, hs1, ih, hs2, hs3, hf, hr, hp]; grind

private theorem thirdMom_step (m k : Nat) :
    thirdMom (m + 1) (k + 1) =
    thirdMom m (k + 1) + thirdMom m k + 3 * secondMom m k + 3 * firstMom m k + rowSum m k := by
  induction k with
  | zero =>
    simp only [thirdMom, secondMom, firstMom, rowSum, Nat.zero_add]
    have hp : binom (m + 1) 1 = binom m 0 + binom m 1 := rfl
    rw [hp]; omega
  | succ j ih =>
    have ht1 : thirdMom (m + 1) (j + 2) = thirdMom (m + 1) (j + 1) + (j + 2) * (j + 2) * (j + 2) * binom (m + 1) (j + 2) := rfl
    have ht2 : thirdMom m (j + 2) = thirdMom m (j + 1) + (j + 2) * (j + 2) * (j + 2) * binom m (j + 2) := rfl
    have ht3 : thirdMom m (j + 1) = thirdMom m j + (j + 1) * (j + 1) * (j + 1) * binom m (j + 1) := rfl
    have hs : secondMom m (j + 1) = secondMom m j + (j + 1) * (j + 1) * binom m (j + 1) := rfl
    have hf : firstMom m (j + 1) = firstMom m j + (j + 1) * binom m (j + 1) := rfl
    have hr : rowSum m (j + 1) = rowSum m j + binom m (j + 1) := rfl
    have hp : binom (m + 1) (j + 2) = binom m (j + 1) + binom m (j + 2) := rfl
    have h2 : j + 1 + 1 = j + 2 := by omega
    rw [h2, ht1, ih, ht2, ht3, hs, hf, hr, hp]; grind

private theorem firstMom_exact (n : Nat) : 2 * firstMom n n = n * pow2 n := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [firstMom_step m m]
    have hf : firstMom m (m + 1) = firstMom m m + (m + 1) * binom m (m + 1) := rfl
    have hp : pow2 (m + 1) = 2 * pow2 m := rfl
    rw [hf, binom_gt_zero m (m + 1) (by omega), rowSum_eq_pow2 m, hp]; grind

/-- Theorem 1: Universal binomial second moment 4 * secondMom n n = n * (n + 1) * 2^n ∀ n ∈ N! -/
theorem binomial_second_moment_exact_all_n (n : Nat) :
    4 * secondMom n n = n * (n + 1) * pow2 n := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [secondMom_step m m]
    have hs : secondMom m (m + 1) = secondMom m m + (m + 1) * (m + 1) * binom m (m + 1) := rfl
    have hp : pow2 (m + 1) = 2 * pow2 m := rfl
    have h1 := firstMom_exact m
    rw [hs, binom_gt_zero m (m + 1) (by omega), rowSum_eq_pow2 m, hp]; grind

/-- Theorem 2: UNIVERSAL ALL-n BINOMIAL THIRD MOMENT 8 * Σ k^3 binom(n, k) = n^2 * (n + 3) * 2^n! -/
theorem binomial_third_moment_exact_all_n (n : Nat) :
    8 * thirdMom n n = n * n * (n + 3) * pow2 n := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [thirdMom_step m m]
    have ht : thirdMom m (m + 1) = thirdMom m m + (m + 1) * (m + 1) * (m + 1) * binom m (m + 1) := rfl
    have hp : pow2 (m + 1) = 2 * pow2 m := rfl
    have h1 := firstMom_exact m
    have h2 := binomial_second_moment_exact_all_n m
    rw [ht, binom_gt_zero m (m + 1) (by omega), rowSum_eq_pow2 m, hp]; grind

/-- Theorem 3: EXACT ZERO THIRD CENTRAL MOMENT (SYMMETRY SKEWNESS = 0) FOR ALL n ∈ N! -/
theorem binomial_exact_zero_skewness_all_n (n : Nat) :
    8 * thirdMom n n + 6 * n * n * firstMom n n =
    12 * n * secondMom n n + n * n * n * pow2 n := by
  have h1 := firstMom_exact n
  have h2 := binomial_second_moment_exact_all_n n
  have h3 := binomial_third_moment_exact_all_n n
  grind

end D4DiscreteDiscreteDiscreteBinomialThirdMomentZeroSkewnessAllNBridge
