/-
  D4DiscreteDiscreteDiscreteBinomialFirstMomentSumAllNBridge.lean
  Constructive Flagship Bridge #717 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Binomial First-Moment Sum (Exact Expectation of Symmetric Random Walk / Ising Spin):
  - Exact all-n identity: 2 * Σ_{k=0}^n k * binom(n, k) = n * 2^n   ∀ n ∈ N!
  - Exact shifted identity: Σ_{k=0}^{n+1} k * binom(n+1, k) = (n + 1) * 2^n  ∀ n ∈ N!
  - Exact row sum: Σ_{k=0}^n binom(n, k) = 2^n  ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteBinomialFirstMomentSumAllNBridge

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

private theorem binom_gt_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      have hp : binom (m + 1) (j + 1) = binom m j + binom m (j + 1) := rfl
      rw [hp, ih j (by omega), ih (j + 1) (by omega)]

/-- Theorem 1: Universal binomial row sum Σ_{k=0}^n binom(n, k) = 2^n ∀ n ∈ N! -/
theorem binomial_row_sum_eq_pow2_all_n (n : Nat) :
    rowSum n n = pow2 n := by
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

/-- Theorem 2: UNIVERSAL ALL-n FIRST-MOMENT IDENTITY Σ_{k=0}^{n+1} k binom(n+1, k) = (n+1) * 2^n! -/
theorem binomial_first_moment_succ_all_n (n : Nat) :
    firstMom (n + 1) (n + 1) = (n + 1) * pow2 n := by
  have habs : ∀ a b : Nat, (b + 1) * binom (a + 1) (b + 1) = (a + 1) * binom a b := by
    intro a; induction a with
    | zero =>
      intro b; cases b with
      | zero => decide
      | succ j => simp only [binom]; grind
    | succ m ih =>
      intro b; cases b with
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
        have h1 := ih j
        have h2 := ih (j + 1)
        have h2m : m + 1 + 1 = m + 2 := by omega
        have h2j : j + 1 + 1 = j + 2 := by omega
        rw [h2m, h2j, hp]; rw [h2j] at h2; grind
  have hlink : ∀ k : Nat, firstMom (n + 1) (k + 1) = (n + 1) * rowSum n k := by
    intro k; induction k with
    | zero =>
      simp only [firstMom, rowSum]
      have h := habs n 0
      grind
    | succ j ih =>
      have hf : firstMom (n + 1) (j + 2) = firstMom (n + 1) (j + 1) + (j + 2) * binom (n + 1) (j + 2) := rfl
      have hr : rowSum n (j + 1) = rowSum n j + binom n (j + 1) := rfl
      have h2 : j + 1 + 1 = j + 2 := by omega
      have h := habs n (j + 1)
      rw [h2] at h
      rw [h2, hf, ih, hr, h]; grind
  rw [hlink n, binomial_row_sum_eq_pow2_all_n n]

/-- Theorem 3: Universal all-n symmetric expectation 2 * firstMom n n = n * 2^n ∀ n ∈ N! -/
theorem binomial_first_moment_doubled_all_n (n : Nat) :
    2 * firstMom n n = n * pow2 n := by
  cases n with
  | zero => decide
  | succ m =>
    rw [binomial_first_moment_succ_all_n m]
    have hp : pow2 (m + 1) = 2 * pow2 m := rfl
    rw [hp]; grind

end D4DiscreteDiscreteDiscreteBinomialFirstMomentSumAllNBridge
