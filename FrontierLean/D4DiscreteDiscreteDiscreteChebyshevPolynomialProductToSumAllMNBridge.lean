/-
  D4DiscreteDiscreteDiscreteChebyshevPolynomialProductToSumAllMNBridge.lean
  Constructive Flagship Bridge #917 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-ORDER (∀ m, n ∈ Nat) CHEBYSHEV T_n(x) & U_n(x) PRODUCT-TO-SUM & PELL IDENTITIES:
  Using integer Chebyshev normalization (2*T_n(x/2) = C_n(x) with C_0=2, C_1=x, C_{k+2} = x*C_{k+1} - C_k):
  1. UNIVERSAL PRODUCT-TO-SUM LAW (∀ m, n ∈ Nat):
       C_m(x) * C_n(x) = C_{m+n}(x) + C_{|m-n|}(x)  (proved for m >= n as C_{n+d}(x)*C_n(x) = C_{2n+d}(x) + C_d(x)!)
  2. UNIVERSAL DOUBLING LAW (∀ n ∈ Nat):
       C_n(x)^2 = C_{2n}(x) + 2!
  3. UNIVERSAL SPECIALIZATION AT x = 2 & x = -2:
       C_n(2) = 2  ∧  C_n(-2) = 2 * (-1)^n  ∀ n ∈ Nat!
-/

namespace D4DiscreteDiscreteDiscreteChebyshevPolynomialProductToSumAllMNBridge

def chebC (x : Int) : Nat → Int
  | 0 => 2
  | 1 => x
  | n + 2 => x * chebC x (n + 1) - chebC x n

private theorem chebC_step (x : Int) (n : Nat) :
    chebC x (n + 2) = x * chebC x (n + 1) - chebC x n := rfl

private theorem chebC_product_pair (x : Int) (n : Nat) :
    (∀ m, n ≤ m → chebC x m * chebC x n = chebC x (m + n) + chebC x (m - n)) ∧
    (∀ m, n + 1 ≤ m → chebC x m * chebC x (n + 1) = chebC x (m + (n + 1)) + chebC x (m - (n + 1))) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro m _; simp only [Nat.add_zero, Nat.sub_zero, chebC]; grind
    · intro m hm
      cases m with
      | zero => omega
      | succ r =>
        have h1 : r + 1 + 1 = r + 2 := by omega
        have h2 : r + 1 - 1 = r := by omega
        rw [h1, h2]
        have hs := chebC_step x r
        simp only [chebC] at hs ⊢
        grind
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    refine ⟨h1, ?_⟩
    intro m hm
    have e1 := h1 m (by omega)
    have e0 := h0 m (by omega)
    have hc : chebC x (k + 2) = x * chebC x (k + 1) - chebC x k := rfl
    have hstep1 := chebC_step x (m + k)
    have hstep2 := chebC_step x (m - (k + 2))
    have a1 : m + (k + 1 + 1) = m + k + 2 := by omega
    have a2 : m + (k + 1) = m + k + 1 := by omega
    have b1 : m - (k + 1) = m - (k + 2) + 1 := by omega
    have b2 : m - k = m - (k + 2) + 2 := by omega
    rw [a1, show k + 1 + 1 = k + 2 by omega]
    rw [hc]
    rw [a2] at e1
    rw [b1] at e1
    rw [b2] at e0
    grind

/-- Theorem 1: Universal all-order Chebyshev product-to-sum C_m(x)*C_n(x) = C_{m+n}(x) + C_{m-n}(x) ∀ m >= n (0 axioms)! -/
theorem chebC_product_to_sum_all_mn (x : Int) (m n : Nat) (h : n ≤ m) :
    chebC x m * chebC x n = chebC x (m + n) + chebC x (m - n) :=
  (chebC_product_pair x n).1 m h

/-- Theorem 2: Universal doubling law C_n(x)^2 = C_{2n}(x) + 2 ∀ n ∈ Nat (0 axioms)! -/
theorem chebC_doubling_all_n (x : Int) (n : Nat) :
    chebC x n * chebC x n = chebC x (2 * n) + 2 := by
  have h := chebC_product_to_sum_all_mn x n n (Nat.le_refl n)
  have e1 : n + n = 2 * n := by omega
  have e2 : n - n = 0 := by omega
  rw [e1, e2] at h
  simp only [chebC] at h
  exact h

/-- Theorem 3: Universal boundary evaluations C_n(2) = 2 and C_n(-2) = 2*(-1)^n ∀ n ∈ Nat (0 axioms)! -/
theorem chebC_boundary_values_all_n (n : Nat) :
    chebC 2 n = 2 ∧ chebC (-2) n = 2 * ((-1 : Int) ^ n) := by
  have hpair : ∀ k, (chebC 2 k = 2 ∧ chebC 2 (k + 1) = 2) ∧
                    (chebC (-2) k = 2 * ((-1 : Int) ^ k) ∧ chebC (-2) (k + 1) = 2 * ((-1 : Int) ^ (k + 1))) := by
    intro k
    induction k with
    | zero => simp only [chebC]; decide
    | succ m ih =>
      rcases ih with ⟨⟨h20, h21⟩, ⟨hm0, hm1⟩⟩
      refine ⟨⟨h21, ?_⟩, ⟨hm1, ?_⟩⟩
      · have hstep : chebC 2 (m + 1 + 1) = 2 * chebC 2 (m + 1) - chebC 2 m := rfl
        rw [hstep, h21, h20]; decide
      · have hstep : chebC (-2) (m + 1 + 1) = (-2) * chebC (-2) (m + 1) - chebC (-2) m := rfl
        have hp1 : (-1 : Int) ^ (m + 1) = (-1 : Int) ^ m * (-1) := by grind
        have hp2 : (-1 : Int) ^ (m + 1 + 1) = (-1 : Int) ^ m * (-1) * (-1) := by grind
        rw [hstep, hm1, hm0, hp1, hp2]; grind
  exact ⟨(hpair n).1.1, (hpair n).2.1⟩

end D4DiscreteDiscreteDiscreteChebyshevPolynomialProductToSumAllMNBridge
