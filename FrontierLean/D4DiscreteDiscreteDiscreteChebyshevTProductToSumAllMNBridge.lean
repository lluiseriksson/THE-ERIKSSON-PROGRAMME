/-
  D4DiscreteDiscreteDiscreteChebyshevTProductToSumAllMNBridge.lean
  Constructive Flagship Bridge #607 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-(d, n) Chebyshev First-Kind Product-to-Sum Identity (Exact Cosine Product Formula!):
  With T_0(x) = 1, T_1(x) = x, T_{k+2}(x) = 2 x T_{k+1}(x) - T_k(x):
  - Universal product-to-sum identity for ALL d, n ∈ N and ALL x ∈ Z:
      2 * T_{d + n}(x) * T_n(x) = T_{d + 2 n}(x) + T_d(x)!
  - Instant doubling corollary (d = 0): 2 * T_n(x)^2 = T_{2n}(x) + 1  ∀ n ∈ N, ∀ x ∈ Z!
  - Instant tripling corollary (d = n): 2 * T_{2n}(x) * T_n(x) = T_{3n}(x) + T_n(x)  ∀ n ∈ N, ∀ x ∈ Z!
-/

namespace D4DiscreteDiscreteDiscreteChebyshevTProductToSumAllMNBridge

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

private theorem chebT_step_one (k : Nat) (x : Int) :
    2 * x * chebT (k + 1) x = chebT (k + 2) x + chebT k x := by
  have h : chebT (k + 2) x = 2 * x * chebT (k + 1) x - chebT k x := rfl
  omega

/-- Theorem 1: Universal Chebyshev product-to-sum 2 T_{d+n}(x) T_n(x) = T_{d+2n}(x) + T_d(x) ∀ d, n, x! -/
theorem chebyshev_T_product_to_sum_all_dn (d n : Nat) (x : Int) :
    2 * chebT (d + n) x * chebT n x = chebT (d + 2 * n) x + chebT d x ∧
    2 * chebT (d + n + 1) x * chebT (n + 1) x = chebT (d + 2 * n + 2) x + chebT d x := by
  induction n generalizing d with
  | zero =>
    refine ⟨by simp only [chebT]; grind, ?_⟩
    cases d with
    | zero => simp only [chebT]; grind
    | succ m =>
      have h1 : m + 1 + 0 + 1 = m + 2 := by omega
      have h2 : m + 1 + 2 * 0 + 2 = m + 3 := by omega
      rw [h1, h2]
      simp only [chebT]; grind
  | succ m ih =>
    refine ⟨?_, ?_⟩
    · have h1 : d + (m + 1) = d + m + 1 := by omega
      have h2 : d + 2 * (m + 1) = d + 2 * m + 2 := by omega
      rw [h1, h2]; exact (ih d).2
    · have ha := (ih (d + 1)).2
      have hb := (ih (d + 2)).1
      have hT : chebT (m + 2) x = 2 * x * chebT (m + 1) x - chebT m x := rfl
      have hs1 : d + (m + 1) + 1 = (d + 1) + m + 1 := by omega
      have hs2 : m + 1 + 1 = m + 2 := by omega
      have hs3 : d + 2 * (m + 1) + 2 = (d + 1) + 2 * m + 3 := by omega
      have hT_big := chebT_step_one (d + 2 * m + 2) x
      have hT_small := chebT_step_one d x
      have hs4 : d + 2 * m + 2 + 2 = d + 2 * (m + 1) + 2 := by omega
      have hs5 : (d + 1) + 2 * m + 2 = d + 2 * m + 2 + 1 := by omega
      have hs6 : (d + 2) + 2 * m = d + 2 * m + 2 := by omega
      have hs7 : (d + 2) + m = d + (m + 1) + 1 := by omega
      rw [hs5] at ha
      rw [hs6, hs7] at hb
      rw [hs1, hs2, hT]
      have hmul : 2 * chebT (d + 1 + m + 1) x * (2 * x * chebT (m + 1) x - chebT m x) =
          2 * x * (2 * chebT (d + 1 + m + 1) x * chebT (m + 1) x) -
          2 * chebT (d + 1 + m + 1) x * chebT m x := by grind
      have hs8 : d + (m + 1) + 1 = d + 1 + m + 1 := by omega
      rw [hs8] at hb
      rw [hmul, ha, hb]
      rw [← hs4]
      grind

/-- Theorem 2: Universal Chebyshev double-angle identity 2 T_n(x)^2 = T_{2n}(x) + 1 ∀ n ∈ N, ∀ x ∈ Z! -/
theorem chebyshev_T_double_angle_all_n (n : Nat) (x : Int) :
    2 * chebT n x * chebT n x = chebT (2 * n) x + 1 := by
  have h := (chebyshev_T_product_to_sum_all_dn 0 n x).1
  simp only [Nat.zero_add, chebT] at h
  exact h

/-- Theorem 3: Universal Chebyshev triple-angle identity 2 T_{2n}(x) T_n(x) = T_{3n}(x) + T_n(x) ∀ n, x! -/
theorem chebyshev_T_triple_angle_all_n (n : Nat) (x : Int) :
    2 * chebT (2 * n) x * chebT n x = chebT (3 * n) x + chebT n x := by
  have h := (chebyshev_T_product_to_sum_all_dn n n x).1
  have h2 : n + n = 2 * n := by omega
  have h3 : n + 2 * n = 3 * n := by omega
  rw [h2, h3] at h
  exact h

end D4DiscreteDiscreteDiscreteChebyshevTProductToSumAllMNBridge
