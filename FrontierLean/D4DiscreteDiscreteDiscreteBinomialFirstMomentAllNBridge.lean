/-
  D4DiscreteDiscreteDiscreteBinomialFirstMomentAllNBridge.lean
  Constructive Flagship Bridge #463 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Inductive Binomial First-Moment Law (Exact Mean Magnetization / Occupation):
  - Exact absorption identity: (k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k) for EVERY n, k ∈ N,
  - Universal first-moment sum: Σ_{k=0}^{n+1} k * C(n + 1, k) = (n + 1) * 2^n for EVERY n ∈ N,
  - Universal doubled form (no subtraction): 2 * Σ_{k=0}^n k * C(n, k) = n * 2^n for EVERY n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteBinomialFirstMomentAllNBridge

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def rowSumAux (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | k + 1 => rowSumAux n k + binom n (k + 1)

def moment1Aux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => moment1Aux n k + (k + 1) * binom n (k + 1)

private theorem binom_gt_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j => simp only [binom]; have h1 := ih j (by omega); have h2 := ih (j + 1) (by omega); omega

/-- Theorem 1: Universal Pascal absorption identity (k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k) ∀ n, k ∈ N! -/
theorem binom_absorption_all_n_k (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ j => simp only [binom]; omega
  | succ m ih =>
    cases k with
    | zero =>
      have h0 : binom (m + 1) 0 = 1 := rfl
      have h1 : binom (m + 2) 1 = binom (m + 1) 0 + binom (m + 1) 1 := rfl
      have hm := ih 0
      simp only [binom] at hm h1 ⊢
      omega
    | succ j =>
      have h1 : binom (m + 2) (j + 2) = binom (m + 1) (j + 1) + binom (m + 1) (j + 2) := rfl
      have h2 : binom (m + 1) (j + 1) = binom m j + binom m (j + 1) := rfl
      have ha := ih j
      have hb := ih (j + 1)
      rw [h1]
      have hcalc : (j + 1 + 1) * (binom (m + 1) (j + 1) + binom (m + 1) (j + 2)) =
          (j + 1) * binom (m + 1) (j + 1) + binom (m + 1) (j + 1) + (j + 1 + 1) * binom (m + 1) (j + 1 + 1) := by
        grind
      rw [hcalc, ha, hb]
      grind

private theorem rowSum_all_n (n : Nat) : rowSumAux n n = 2 ^ n := by
  have hstep : ∀ m k, rowSumAux (m + 1) k + binom m k = 2 * rowSumAux m k := by
    intro m k
    induction k with
    | zero => simp only [rowSumAux, binom]
    | succ j ih => simp only [rowSumAux, binom]; omega
  induction n with
  | zero => decide
  | succ m ih =>
    have hgt : binom m (m + 1) = 0 := binom_gt_zero m (m + 1) (by omega)
    have h1 := hstep m (m + 1)
    have h2 : rowSumAux m (m + 1) = rowSumAux m m := by simp only [rowSumAux, hgt]; omega
    rw [hgt, h2, ih] at h1
    simp only [Nat.pow_succ]
    omega

/-- Theorem 2: Universal binomial first moment Σ_{k=0}^{n+1} k * C(n + 1, k) = (n + 1) * 2^n ∀ n ∈ N! -/
theorem binom_first_moment_succ_all_n (n : Nat) :
    moment1Aux (n + 1) (n + 1) = (n + 1) * 2 ^ n := by
  have haux : ∀ k, moment1Aux (n + 1) (k + 1) = (n + 1) * rowSumAux n k := by
    intro k
    induction k with
    | zero =>
      have hm : moment1Aux (n + 1) 1 = 0 + 1 * binom (n + 1) 1 := rfl
      have hr : rowSumAux n 0 = binom n 0 := rfl
      have hab := binom_absorption_all_n_k n 0
      rw [hm, hr, Nat.zero_add]; exact hab
    | succ j ih =>
      have hm : moment1Aux (n + 1) (j + 2) = moment1Aux (n + 1) (j + 1) + (j + 2) * binom (n + 1) (j + 2) := rfl
      have hr : rowSumAux n (j + 1) = rowSumAux n j + binom n (j + 1) := rfl
      have hab := binom_absorption_all_n_k n (j + 1)
      rw [hm, hr, ih]
      grind
  rw [haux n, rowSum_all_n n]

/-- Theorem 3: Universal subtraction-free form 2 * Σ_{k=0}^n k * C(n, k) = n * 2^n ∀ n ∈ N! -/
theorem binom_first_moment_doubled_all_n (n : Nat) :
    2 * moment1Aux n n = n * 2 ^ n := by
  cases n with
  | zero => decide
  | succ m =>
    rw [binom_first_moment_succ_all_n m]
    simp only [Nat.pow_succ]
    grind

end D4DiscreteDiscreteDiscreteBinomialFirstMomentAllNBridge
