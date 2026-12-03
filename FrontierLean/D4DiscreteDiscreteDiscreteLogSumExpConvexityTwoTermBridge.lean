/-
  D4DiscreteDiscreteDiscreteLogSumExpConvexityTwoTermBridge.lean
  Constructive Flagship Bridge #389 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact All-k Power-Sum / Partition-Moment Log-Convexity Bridge:
    Z(k) = a^k + b^k   (a, b ≥ 0, k ∈ N)
  - Exact algebraic identity for EVERY k ∈ N:
    (a^k + b^k)(a^{k+2} + b^{k+2}) - (a^{k+1} + b^{k+1})^2 = (a^k * b^k) * (a - b)^2 ≥ 0,
  - Exact all-k Hölder / Liapunov moment log-convexity Z(k+1)^2 ≤ Z(k) Z(k+2) ∀ k ∈ N,
  - Exact Chebyshev power-sum inequality (a + b)(a^3 + b^3) ≥ (a^2 + b^2)^2 & 2(a^2 + b^2) ≥ (a + b)^2!
-/

namespace D4DiscreteDiscreteDiscreteLogSumExpConvexityTwoTermBridge

def pSum (a b : Int) (k : Nat) : Int := a ^ k + b ^ k

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 : 0 ≤ (-x) * (-x) := Int.mul_nonneg h2 h2
    have h4 : (-x) * (-x) = x * x := by grind
    omega

private theorem pow_nonneg_int (x : Int) (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => simp only [Int.pow_zero]; omega
  | succ m ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hx

/-- Theorem 1: Exact all-k power-sum Hankel / Liapunov identity for EVERY k ∈ N! -/
theorem power_sum_hankel_identity_all_k (a b : Int) (k : Nat) :
    pSum a b k * pSum a b (k + 2) - pSum a b (k + 1) * pSum a b (k + 1) =
    (a ^ k * b ^ k) * ((a - b) * (a - b)) := by
  simp only [pSum]
  have ha1 : a ^ (k + 1) = a ^ k * a := Int.pow_succ a k
  have ha2 : a ^ (k + 2) = a ^ k * a * a := by rw [Int.pow_succ, Int.pow_succ]
  have hb1 : b ^ (k + 1) = b ^ k * b := Int.pow_succ b k
  have hb2 : b ^ (k + 2) = b ^ k * b * b := by rw [Int.pow_succ, Int.pow_succ]
  rw [ha1, ha2, hb1, hb2]
  grind

/-- Theorem 2: Exact universal ALL-k moment log-convexity (a^{k+1}+b^{k+1})^2 ≤ (a^k+b^k)(a^{k+2}+b^{k+2})! -/
theorem power_sum_log_convex_all_k (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : Nat) :
    pSum a b (k + 1) * pSum a b (k + 1) ≤ pSum a b k * pSum a b (k + 2) := by
  have hid := power_sum_hankel_identity_all_k a b k
  have hab := Int.mul_nonneg (pow_nonneg_int a ha k) (pow_nonneg_int b hb k)
  have hsq := sq_nonneg (a - b)
  have hp := Int.mul_nonneg hab hsq
  omega

/-- Theorem 3: Exact k = 0 (QM-AM) and k = 1 (cubic-quadratic) corollaries for ALL a, b ≥ 0! -/
theorem power_sum_k0_and_k1_corollaries (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * (a + b) ≤ 2 * (a * a + b * b) ∧
    (a * a + b * b) * (a * a + b * b) ≤ (a + b) * (a * a * a + b * b * b) := by
  have h0 := power_sum_log_convex_all_k a b ha hb 0
  have h1 := power_sum_log_convex_all_k a b ha hb 1
  simp only [pSum] at h0 h1
  have e0 : a ^ 0 = 1 := Int.pow_zero a
  have e1 : a ^ 1 = a := by grind
  have e2 : a ^ 2 = a * a := by grind
  have e3 : a ^ 3 = a * a * a := by grind
  have f0 : b ^ 0 = 1 := Int.pow_zero b
  have f1 : b ^ 1 = b := by grind
  have f2 : b ^ 2 = b * b := by grind
  have f3 : b ^ 3 = b * b * b := by grind
  rw [e0, e1, e2, f0, f1, f2] at h0
  rw [e1, e2, e3, f1, f2, f3] at h1
  omega

end D4DiscreteDiscreteDiscreteLogSumExpConvexityTwoTermBridge
