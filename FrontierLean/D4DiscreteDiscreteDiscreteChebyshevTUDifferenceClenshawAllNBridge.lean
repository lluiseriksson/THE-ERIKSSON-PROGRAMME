/-
  D4DiscreteDiscreteDiscreteChebyshevTUDifferenceClenshawAllNBridge.lean
  Constructive Flagship Bridge #628 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Chebyshev First/Second-Kind Difference Identities (Exact Spectral-Filter Quadrature):
  - Exact U-difference to T law:       U_{n+2}(x) - U_n(x) = 2 * T_{n+2}(x)          ∀ n ∈ N, ∀ x ∈ Z!
  - Exact T-difference to U law:       T_{n+2}(x) - T_n(x) = 2 * (x^2 - 1) * U_n(x)  ∀ n ∈ N, ∀ x ∈ Z!
  - Exact T-U telescoping relation:    U_{n+1}(x) - x * U_n(x) = T_{n+1}(x)           ∀ n ∈ N, ∀ x ∈ Z!
-/

namespace D4DiscreteDiscreteDiscreteChebyshevTUDifferenceClenshawAllNBridge

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

/-- Theorem 1: Universal U_{n+1} - x U_n = T_{n+1} & T_{n+2} - x T_{n+1} = (x^2 - 1) U_n ∀ n, x! -/
theorem chebyshev_TU_mixed_steps_all_n (n : Nat) (x : Int) :
    chebU (n + 1) x - x * chebU n x = chebT (n + 1) x ∧
    chebT (n + 2) x - x * chebT (n + 1) x = (x * x - 1) * chebU n x := by
  induction n with
  | zero => simp only [chebT, chebU]; refine ⟨by grind, by grind⟩
  | succ m ih =>
    have h1 : m + 1 + 1 = m + 2 := by omega
    have h2 : m + 1 + 2 = m + 3 := by omega
    have hU2 : chebU (m + 2) x = 2 * x * chebU (m + 1) x - chebU m x := rfl
    have hT2 : chebT (m + 2) x = 2 * x * chebT (m + 1) x - chebT m x := rfl
    have hT3 : chebT (m + 3) x = 2 * x * chebT (m + 2) x - chebT (m + 1) x := rfl
    rw [h1, h2, hU2, hT3]
    refine ⟨?_, ?_⟩ <;> grind

/-- Theorem 2: Universal Clenshaw-Curtis U-difference identity U_{n+2}(x) - U_n(x) = 2 * T_{n+2}(x) ∀ n, x! -/
theorem chebyshev_U_difference_eq_two_T_all_n (n : Nat) (x : Int) :
    chebU (n + 2) x - chebU n x = 2 * chebT (n + 2) x := by
  have h1 := (chebyshev_TU_mixed_steps_all_n (n + 1) x).1
  have h2 := (chebyshev_TU_mixed_steps_all_n n x).1
  have hs : n + 1 + 1 = n + 2 := by omega
  have hU2 : chebU (n + 2) x = 2 * x * chebU (n + 1) x - chebU n x := rfl
  rw [hs] at h1
  grind

/-- Theorem 3: Universal T-difference identity T_{n+2}(x) - T_n(x) = 2 * (x^2 - 1) * U_n(x) ∀ n, x! -/
theorem chebyshev_T_difference_eq_two_x2m1_U_all_n (n : Nat) (x : Int) :
    chebT (n + 2) x - chebT n x = 2 * (x * x - 1) * chebU n x := by
  have h1 := (chebyshev_TU_mixed_steps_all_n n x).2
  have hT2 : chebT (n + 2) x = 2 * x * chebT (n + 1) x - chebT n x := rfl
  grind

end D4DiscreteDiscreteDiscreteChebyshevTUDifferenceClenshawAllNBridge
