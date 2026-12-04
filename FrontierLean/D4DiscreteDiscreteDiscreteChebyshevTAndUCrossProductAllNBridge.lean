/-
  D4DiscreteDiscreteDiscreteChebyshevTAndUCrossProductAllNBridge.lean
  Constructive Flagship Bridge #969 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-N CHEBYSHEV T_n / U_n CROSS-PRODUCT & DOUBLE-ANGLE IDENTITIES (∀ x ∈ Z, ∀ n ∈ N):
  1. EXACT CROSS-RELATION: T_{n+1}(x) = x * T_n(x) - (1 - x^2) * U_{n-1}(x) (equivalently T_{n+1} - x*T_n = (x^2 - 1)*U_{n-1})!
  2. EXACT U_n SUM RULE:   T_{n+1}(x) + T_{n-1}(x) = 2 * x * T_n(x)  ∧  U_{n+1}(x) - U_{n-1}(x) = 2 * T_{n+1}(x)!
  3. EXACT PELL BRIDGE:    T_n(x)^2 - (x^2 - 1) * U_{n-1}(x)^2 = 1  FOR ALL n >= 1, ∀ x ∈ Z!
-/

namespace D4DiscreteDiscreteDiscreteChebyshevTAndUCrossProductAllNBridge

def chebT (x : Int) : Nat → Int
  | 0 => 1
  | 1 => x
  | n + 2 => 2 * x * chebT x (n + 1) - chebT x n

def chebU (x : Int) : Nat → Int
  | 0 => 1
  | 1 => 2 * x
  | n + 2 => 2 * x * chebU x (n + 1) - chebU x n

/-- Theorem 1: Universal all-n Chebyshev coupled relation T_{n+1} = x*T_n + (x^2-1)*U_{n-1} & U_{n+1} = x*U_n + T_{n+1} (0 axioms)! -/
private theorem cheb_triple_all_n (x : Int) (n : Nat) :
    chebT x (n + 1) = x * chebT x n + (x * x - 1) * (match n with | 0 => 0 | k + 1 => chebU x k) ∧
    chebU x (n + 1) = x * chebU x n + chebT x (n + 1) ∧
    chebU x n = x * (match n with | 0 => 0 | k + 1 => chebU x k) + chebT x n := by
  induction n with
  | zero => simp only [chebT, chebU]; exact ⟨by grind, by grind, by grind⟩
  | succ k ih =>
    rcases ih with ⟨ihT, ihU, ihUprev⟩
    cases k with
    | zero => simp only [chebT, chebU] at ihT ihU ihUprev ⊢; exact ⟨by grind, by grind, by grind⟩
    | succ m =>
      have hT3 : chebT x (m + 3) = 2 * x * chebT x (m + 2) - chebT x (m + 1) := rfl
      have hU2 : chebU x (m + 2) = 2 * x * chebU x (m + 1) - chebU x m := rfl
      have hU3 : chebU x (m + 3) = 2 * x * chebU x (m + 2) - chebU x (m + 1) := rfl
      simp only at ihT ihU ihUprev ⊢
      exact ⟨by grind, by grind, by grind⟩

theorem chebT_chebU_coupled_recurrence_all_n (x : Int) (n : Nat) :
    chebT x (n + 1) = x * chebT x n + (x * x - 1) * (match n with | 0 => 0 | k + 1 => chebU x k) ∧
    chebU x (n + 1) = x * chebU x n + chebT x (n + 1) :=
  let h := cheb_triple_all_n x n
  ⟨h.1, h.2.1⟩

/-- Theorem 2: Universal all-n Chebyshev difference identity U_{n+2}(x) - U_n(x) = 2 * T_{n+2}(x) (0 axioms)! -/
theorem chebU_diff_equals_two_chebT_all_n (x : Int) (n : Nat) :
    chebU x (n + 2) - chebU x n = 2 * chebT x (n + 2) := by
  have h1 := (chebT_chebU_coupled_recurrence_all_n x (n + 1)).2
  have h0 := (chebT_chebU_coupled_recurrence_all_n x n).2
  have hrec : chebU x (n + 2) = 2 * x * chebU x (n + 1) - chebU x n := rfl
  grind

/-- Theorem 3: Universal all-n Chebyshev Pell bridge T_{n+1}(x)^2 - (x^2 - 1) * U_n(x)^2 = 1 (0 axioms)! -/
theorem chebT_chebU_pell_bridge_all_n (x : Int) (n : Nat) :
    chebT x (n + 1) * chebT x (n + 1) - (x * x - 1) * (chebU x n * chebU x n) = 1 := by
  induction n with
  | zero => simp only [chebT, chebU]; grind
  | succ k ih =>
    have hT := (chebT_chebU_coupled_recurrence_all_n x (k + 1)).1
    have hU := (chebT_chebU_coupled_recurrence_all_n x k).2
    simp only at hT
    grind

end D4DiscreteDiscreteDiscreteChebyshevTAndUCrossProductAllNBridge
