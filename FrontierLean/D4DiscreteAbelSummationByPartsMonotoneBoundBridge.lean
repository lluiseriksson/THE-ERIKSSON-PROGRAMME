/-
  D4DiscreteAbelSummationByPartsMonotoneBoundBridge.lean
  Constructive Flagship Bridge #284 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Arbitrary-Length Discrete Abel Summation-by-Parts & Dirichlet-Test Bound:
  - Partial sums B(n) = ∑_{i=0}^{n-1} b(i), weighted inner product S(n) = ∑_{i=0}^{n-1} a(i) b(i),
  - Exact Discrete Abel Identity for ALL a, b : Nat → Int and ALL N : Nat:
      ∑_{i=0}^{N-1} a(i) b(i) = a(N) B(N) - ∑_{i=0}^{N-1} (a(i + 1) - a(i)) B(i + 1)!
  - Exact Abel-Dirichlet Oscillatory Ceiling: if a is non-increasing (a(i+1) <= a(i)), a(N) >= 0,
    and all partial sums satisfy B(k) <= M (1 <= k <= N), then ∑_{i=0}^{N-1} a(i) b(i) <= a(0) * M!
-/

namespace D4DiscreteAbelSummationByPartsMonotoneBoundBridge

def sumN (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- Theorem 1: Exact Discrete Abel Summation-by-Parts Identity for ALL a, b : Nat → Int, N : Nat! -/
theorem abel_summation_by_parts_exact (a b : Nat → Int) (N : Nat) :
    sumN (fun i => a i * b i) N =
    a N * sumN b N - sumN (fun i => (a (i + 1) - a i) * sumN b (i + 1)) N := by
  induction N with
  | zero =>
    simp only [sumN, Int.mul_zero]
    decide
  | succ k ih =>
    simp only [sumN, ih]
    simp only [Int.mul_add, Int.sub_mul]
    omega

/-- Theorem 2: Exact telescoping sum of consecutive differences ∑_{i=0}^{N-1} (a(i) - a(i+1)) = a(0) - a(N)! -/
theorem monotone_diff_telescope (a : Nat → Int) (N : Nat) :
    sumN (fun i => a i - a (i + 1)) N = a 0 - a N := by
  induction N with
  | zero => simp only [sumN]; omega
  | succ k ih => simp only [sumN, ih]; omega

/-- Theorem 3: Exact Abel-Dirichlet Oscillatory Correlation Ceiling:
    if a is non-increasing (a(i+1) <= a(i)), a(N) >= 0, and every partial sum B(k) <= M (1 <= k <= N),
    then ∑_{i=0}^{N-1} a(i) b(i) <= a(0) * M! -/
theorem abel_dirichlet_monotone_ceiling (a b : Nat → Int) (M : Int) (N : Nat)
    (hN : 1 ≤ N)
    (hdec : ∀ i, i < N → a (i + 1) ≤ a i)
    (hpos : 0 ≤ a N)
    (hbnd : ∀ k, 1 ≤ k → k ≤ N → sumN b k ≤ M) :
    sumN (fun i => a i * b i) N ≤ a 0 * M := by
  rw [abel_summation_by_parts_exact]
  have hsum_le : -sumN (fun i => (a (i + 1) - a i) * sumN b (i + 1)) N ≤ (a 0 - a N) * M := by
    have haux : ∀ m : Nat, m ≤ N →
        -sumN (fun i => (a (i + 1) - a i) * sumN b (i + 1)) m ≤ (a 0 - a m) * M := by
      intro m hm
      induction m with
      | zero =>
        simp only [sumN, Int.sub_self, Int.zero_mul]
        decide
      | succ j ih =>
        have ihj := ih (by omega)
        have hdj : a (j + 1) ≤ a j := hdec j (by omega)
        have hbj : sumN b (j + 1) ≤ M := hbnd (j + 1) (by omega) (by omega)
        have hstep : 0 ≤ (a j - a (j + 1)) * (M - sumN b (j + 1)) :=
          Int.mul_nonneg (by omega) (by omega)
        have hflip : -((a (j + 1) - a j) * sumN b (j + 1)) = (a j - a (j + 1)) * sumN b (j + 1) := by
          have hn : a (j + 1) - a j = -(a j - a (j + 1)) := by omega
          rw [hn, Int.neg_mul, Int.neg_neg]
        have hstep_sum : sumN (fun i => (a (i + 1) - a i) * sumN b (i + 1)) (j + 1) =
            sumN (fun i => (a (i + 1) - a i) * sumN b (i + 1)) j + (a (j + 1) - a j) * sumN b (j + 1) := rfl
        have hsub : (a 0 - a (j + 1)) * M = (a 0 - a j) * M + (a j - a (j + 1)) * M := by
          simp only [Int.sub_mul]; omega
        rw [hstep_sum]
        rw [Int.mul_sub] at hstep
        omega
    exact haux N (Nat.le_refl N)
  have hterm : a N * sumN b N ≤ a N * M := by
    have hbN := hbnd N hN (Nat.le_refl N)
    have hd : 0 ≤ a N * (M - sumN b N) := Int.mul_nonneg hpos (by omega)
    rw [Int.mul_sub] at hd; omega
  rw [Int.sub_mul] at hsum_le
  omega

end D4DiscreteAbelSummationByPartsMonotoneBoundBridge
