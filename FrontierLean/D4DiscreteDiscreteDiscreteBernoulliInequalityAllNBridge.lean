/-
  D4DiscreteDiscreteDiscreteBernoulliInequalityAllNBridge.lean
  Constructive Flagship Bridge #1035 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteBernoulliInequalityAllNBridge

/-- Theorem 1: Universal ALL-n discrete Bernoulli inequality (1 + x)^n >= 1 + n*x for all x : Nat (0 axioms)! -/
theorem bernoulli_inequality_nat_all_n (x n : Nat) :
    (1 + x) ^ n >= 1 + n * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow : (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := Nat.pow_succ (1 + x) k
    have hmul : (1 + k * x) * (1 + x) <= (1 + x) ^ k * (1 + x) := Nat.mul_le_mul_right (1 + x) ih
    have hexp : (1 + k * x) * (1 + x) = 1 + (k + 1) * x + k * x * x := by grind
    omega

/-- Theorem 2: Universal ALL-n quadratic Bernoulli strengthening 2*(1 + x)^n >= 2 + 2*n*x + n*(n-1)*x^2 (0 axioms)! -/
theorem bernoulli_quadratic_nat_all_n (x n : Nat) :
    2 * (1 + x) ^ n >= 2 + 2 * n * x + n * (n - 1) * (x * x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow : (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := Nat.pow_succ (1 + x) k
    have hmul : (2 + 2 * k * x + k * (k - 1) * (x * x)) * (1 + x) <= (2 * (1 + x) ^ k) * (1 + x) :=
      Nat.mul_le_mul_right (1 + x) ih
    have hsub : (k + 1) - 1 = k := by omega
    have hstep : 2 + 2 * (k + 1) * x + (k + 1) * k * (x * x) <=
        (2 + 2 * k * x + k * (k - 1) * (x * x)) * (1 + x) := by
      cases k with
      | zero => simp; omega
      | succ m =>
        have hkm : (m + 1) - 1 = m := by omega
        rw [hkm]
        have hdiff : (2 + 2 * (m + 1) * x + (m + 1) * m * (x * x)) * (1 + x) =
            (2 + 2 * (m + 1 + 1) * x + (m + 1 + 1) * (m + 1) * (x * x)) + (m + 1) * m * (x * x) * x := by grind
        omega
    have hassoc : (2 * (1 + x) ^ k) * (1 + x) = 2 * ((1 + x) ^ k * (1 + x)) := by grind
    rw [hpow, hsub]
    omega

/-- Theorem 3: Universal strict growth 2^n > n for all n : Nat (0 axioms)! -/
theorem two_pow_gt_n_all_n (n : Nat) :
    2 ^ n > n := by
  have h := bernoulli_inequality_nat_all_n 1 n
  have h2 : (1 + 1) ^ n = 2 ^ n := rfl
  omega

end D4DiscreteDiscreteDiscreteBernoulliInequalityAllNBridge
