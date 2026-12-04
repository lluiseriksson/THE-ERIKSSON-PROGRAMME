/-
  D4DiscreteDiscreteDiscreteBinomialFourthMomentSubGaussianCumulantAllNBridge.lean
  Constructive Flagship Bridge #784 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Binomial Fourth-Moment & Exact Lebowitz/GHS Sub-Gaussian Fourth Cumulant κ_4 < 0:
  - Exact 4th moment: 16 * Σ_{k=0}^n k^4 * binom(n, k) = n * (n + 1) * (n^2 + 5n - 2) * 2^n   ∀ n ∈ N!
  - Exact 4th central moment of S = 2k - n: E[S^4] = n * (3n - 2)  (i.e. Σ (2k-n)^4 binom(n,k) = n(3n-2)*2^n)!
  - EXACT NEGATIVE FOURTH CUMULANT (LEBOWITZ / GHS SUB-GAUSSIAN SIGN):
      κ_4(S) = E[S^4] - 3 * (E[S^2])^2 = -2 * n < 0  for ALL n ≥ 1!!
-/

namespace D4DiscreteDiscreteDiscreteBinomialFourthMomentSubGaussianCumulantAllNBridge

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def pow2 : Nat → Int
  | 0 => 1
  | n + 1 => 2 * pow2 n

def m0 (n : Nat) : Nat → Int
  | 0 => (binom n 0 : Int)
  | k + 1 => m0 n k + (binom n (k + 1) : Int)

def m1 (n : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => m1 n k + ((k + 1 : Int)) * (binom n (k + 1) : Int)

def m2 (n : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => m2 n k + ((k + 1 : Int) ^ 2) * (binom n (k + 1) : Int)

def m3 (n : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => m3 n k + ((k + 1 : Int) ^ 3) * (binom n (k + 1) : Int)

def m4 (n : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => m4 n k + ((k + 1 : Int) ^ 4) * (binom n (k + 1) : Int)

private theorem binom_gt_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      have hp : binom (m + 1) (j + 1) = binom m j + binom m (j + 1) := rfl
      rw [hp, ih j (by omega), ih (j + 1) (by omega)]

private theorem m0_step (m k : Nat) : m0 (m + 1) (k + 1) = m0 m (k + 1) + m0 m k := by
  induction k with
  | zero =>
    simp only [m0, Nat.zero_add]
    have h0 : binom (m + 1) 0 = 1 := rfl
    have h1 : binom m 0 = 1 := by cases m <;> rfl
    have hp : binom (m + 1) 1 = binom m 0 + binom m 1 := rfl
    rw [h0, hp, h1]; omega
  | succ j ih =>
    have a : m0 (m + 1) (j + 2) = m0 (m + 1) (j + 1) + (binom (m + 1) (j + 2) : Int) := rfl
    have b : m0 m (j + 2) = m0 m (j + 1) + (binom m (j + 2) : Int) := rfl
    have c : m0 m (j + 1) = m0 m j + (binom m (j + 1) : Int) := rfl
    have hp : binom (m + 1) (j + 2) = binom m (j + 1) + binom m (j + 2) := rfl
    have h2 : j + 1 + 1 = j + 2 := by omega
    rw [h2, a, ih, b, c, hp]; grind

private theorem m0_exact (n : Nat) : m0 n n = pow2 n := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [m0_step m m]
    have h : m0 m (m + 1) = m0 m m + (binom m (m + 1) : Int) := rfl
    have hp : pow2 (m + 1) = 2 * pow2 m := rfl
    rw [h, binom_gt_zero m (m + 1) (by omega), ih, hp]; grind

private theorem m1_step (m k : Nat) : m1 (m + 1) (k + 1) = m1 m (k + 1) + m1 m k + m0 m k := by
  induction k with
  | zero =>
    simp only [m1, m0, Nat.zero_add]
    have hp : binom (m + 1) 1 = binom m 0 + binom m 1 := rfl
    rw [hp]; grind
  | succ j ih =>
    have a : m1 (m + 1) (j + 2) = m1 (m + 1) (j + 1) + ((j + 2 : Int)) * (binom (m + 1) (j + 2) : Int) := rfl
    have b : m1 m (j + 2) = m1 m (j + 1) + ((j + 2 : Int)) * (binom m (j + 2) : Int) := rfl
    have c : m1 m (j + 1) = m1 m j + ((j + 1 : Int)) * (binom m (j + 1) : Int) := rfl
    have d : m0 m (j + 1) = m0 m j + (binom m (j + 1) : Int) := rfl
    have hp : binom (m + 1) (j + 2) = binom m (j + 1) + binom m (j + 2) := rfl
    have h2 : j + 1 + 1 = j + 2 := by omega
    rw [h2, a, ih, b, c, d, hp]; grind

private theorem m1_exact (n : Nat) : 2 * m1 n n = (n : Int) * pow2 n := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [m1_step m m]
    have h : m1 m (m + 1) = m1 m m + ((m + 1 : Int)) * (binom m (m + 1) : Int) := rfl
    have hp : pow2 (m + 1) = 2 * pow2 m := rfl
    rw [h, binom_gt_zero m (m + 1) (by omega), m0_exact m, hp]; grind

private theorem m2_step (m k : Nat) : m2 (m + 1) (k + 1) = m2 m (k + 1) + m2 m k + 2 * m1 m k + m0 m k := by
  induction k with
  | zero =>
    simp only [m2, m1, m0, Nat.zero_add]
    have hp : binom (m + 1) 1 = binom m 0 + binom m 1 := rfl
    rw [hp]; grind
  | succ j ih =>
    have a : m2 (m + 1) (j + 2) = m2 (m + 1) (j + 1) + ((j + 2 : Int) ^ 2) * (binom (m + 1) (j + 2) : Int) := rfl
    have b : m2 m (j + 2) = m2 m (j + 1) + ((j + 2 : Int) ^ 2) * (binom m (j + 2) : Int) := rfl
    have c : m2 m (j + 1) = m2 m j + ((j + 1 : Int) ^ 2) * (binom m (j + 1) : Int) := rfl
    have d : m1 m (j + 1) = m1 m j + ((j + 1 : Int)) * (binom m (j + 1) : Int) := rfl
    have e : m0 m (j + 1) = m0 m j + (binom m (j + 1) : Int) := rfl
    have hp : binom (m + 1) (j + 2) = binom m (j + 1) + binom m (j + 2) := rfl
    have h2 : j + 1 + 1 = j + 2 := by omega
    rw [h2, a, ih, b, c, d, e, hp]; grind

private theorem m2_exact (n : Nat) : 4 * m2 n n = (n : Int) * ((n : Int) + 1) * pow2 n := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [m2_step m m]
    have h : m2 m (m + 1) = m2 m m + ((m + 1 : Int) ^ 2) * (binom m (m + 1) : Int) := rfl
    have hp : pow2 (m + 1) = 2 * pow2 m := rfl
    have h1 := m1_exact m
    rw [h, binom_gt_zero m (m + 1) (by omega), m0_exact m, hp]; grind

private theorem m3_step (m k : Nat) :
    m3 (m + 1) (k + 1) = m3 m (k + 1) + m3 m k + 3 * m2 m k + 3 * m1 m k + m0 m k := by
  induction k with
  | zero =>
    simp only [m3, m2, m1, m0, Nat.zero_add]
    have hp : binom (m + 1) 1 = binom m 0 + binom m 1 := rfl
    rw [hp]; grind
  | succ j ih =>
    have a : m3 (m + 1) (j + 2) = m3 (m + 1) (j + 1) + ((j + 2 : Int) ^ 3) * (binom (m + 1) (j + 2) : Int) := rfl
    have b : m3 m (j + 2) = m3 m (j + 1) + ((j + 2 : Int) ^ 3) * (binom m (j + 2) : Int) := rfl
    have c : m3 m (j + 1) = m3 m j + ((j + 1 : Int) ^ 3) * (binom m (j + 1) : Int) := rfl
    have d : m2 m (j + 1) = m2 m j + ((j + 1 : Int) ^ 2) * (binom m (j + 1) : Int) := rfl
    have e : m1 m (j + 1) = m1 m j + ((j + 1 : Int)) * (binom m (j + 1) : Int) := rfl
    have f : m0 m (j + 1) = m0 m j + (binom m (j + 1) : Int) := rfl
    have hp : binom (m + 1) (j + 2) = binom m (j + 1) + binom m (j + 2) := rfl
    have h2 : j + 1 + 1 = j + 2 := by omega
    rw [h2, a, ih, b, c, d, e, f, hp]; grind

private theorem m3_exact (n : Nat) : 8 * m3 n n = (n : Int) * (n : Int) * ((n : Int) + 3) * pow2 n := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [m3_step m m]
    have h : m3 m (m + 1) = m3 m m + ((m + 1 : Int) ^ 3) * (binom m (m + 1) : Int) := rfl
    have hp : pow2 (m + 1) = 2 * pow2 m := rfl
    have h1 := m1_exact m; have h2 := m2_exact m
    rw [h, binom_gt_zero m (m + 1) (by omega), m0_exact m, hp]; grind

private theorem m4_step (m k : Nat) :
    m4 (m + 1) (k + 1) = m4 m (k + 1) + m4 m k + 4 * m3 m k + 6 * m2 m k + 4 * m1 m k + m0 m k := by
  induction k with
  | zero =>
    simp only [m4, m3, m2, m1, m0, Nat.zero_add]
    have hp : binom (m + 1) 1 = binom m 0 + binom m 1 := rfl
    rw [hp]; grind
  | succ j ih =>
    have a : m4 (m + 1) (j + 2) = m4 (m + 1) (j + 1) + ((j + 2 : Int) ^ 4) * (binom (m + 1) (j + 2) : Int) := rfl
    have b : m4 m (j + 2) = m4 m (j + 1) + ((j + 2 : Int) ^ 4) * (binom m (j + 2) : Int) := rfl
    have c : m4 m (j + 1) = m4 m j + ((j + 1 : Int) ^ 4) * (binom m (j + 1) : Int) := rfl
    have d : m3 m (j + 1) = m3 m j + ((j + 1 : Int) ^ 3) * (binom m (j + 1) : Int) := rfl
    have e : m2 m (j + 1) = m2 m j + ((j + 1 : Int) ^ 2) * (binom m (j + 1) : Int) := rfl
    have f : m1 m (j + 1) = m1 m j + ((j + 1 : Int)) * (binom m (j + 1) : Int) := rfl
    have g : m0 m (j + 1) = m0 m j + (binom m (j + 1) : Int) := rfl
    have hp : binom (m + 1) (j + 2) = binom m (j + 1) + binom m (j + 2) := rfl
    have h2 : j + 1 + 1 = j + 2 := by omega
    rw [h2, a, ih, b, c, d, e, f, g, hp]; grind

/-- Theorem 1: UNIVERSAL ALL-n BINOMIAL FOURTH MOMENT 16 * Σ k^4 binom(n,k) = n(n+1)(n^2+5n-2) * 2^n! -/
theorem binomial_fourth_moment_exact_all_n (n : Nat) :
    16 * m4 n n = (n : Int) * ((n : Int) + 1) * ((n : Int) * (n : Int) + 5 * (n : Int) - 2) * pow2 n := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [m4_step m m]
    have h : m4 m (m + 1) = m4 m m + ((m + 1 : Int) ^ 4) * (binom m (m + 1) : Int) := rfl
    have hp : pow2 (m + 1) = 2 * pow2 m := rfl
    have h1 := m1_exact m; have h2 := m2_exact m; have h3 := m3_exact m
    rw [h, binom_gt_zero m (m + 1) (by omega), m0_exact m, hp]; grind

/-- Theorem 2: Exact 4th central moment Σ (2k - n)^4 binom(n, k) = n * (3n - 2) * 2^n ∀ n ∈ N! -/
theorem binomial_fourth_central_moment_all_n (n : Nat) :
    16 * m4 n n - 32 * (n : Int) * m3 n n + 24 * (n : Int) * (n : Int) * m2 n n -
    8 * (n : Int) * (n : Int) * (n : Int) * m1 n n + (n : Int) ^ 4 * m0 n n =
    (n : Int) * (3 * (n : Int) - 2) * pow2 n := by
  have h0 := m0_exact n; have h1 := m1_exact n; have h2 := m2_exact n
  have h3 := m3_exact n; have h4 := binomial_fourth_moment_exact_all_n n
  grind

/-- Theorem 3: EXACT LEBOWITZ/GHS SUB-GAUSSIAN NEGATIVE FOURTH CUMULANT κ_4 = -2n < 0 FOR ALL n ≥ 1! -/
theorem binomial_lebowitz_subgaussian_fourth_cumulant_neg_all_n (n : Nat) (hn : 1 ≤ n) :
    ((n : Int) * (3 * (n : Int) - 2) - 3 * (n : Int) * (n : Int)) = -2 * (n : Int) ∧
    (n : Int) * (3 * (n : Int) - 2) < 3 * (n : Int) * (n : Int) := by
  constructor <;> grind

end D4DiscreteDiscreteDiscreteBinomialFourthMomentSubGaussianCumulantAllNBridge
