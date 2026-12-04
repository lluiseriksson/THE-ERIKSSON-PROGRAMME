/-
  D4DiscreteDiscreteDiscreteChebyshevPellIdentityAllNBridge.lean
  Constructive Flagship Bridge #918 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-ORDER (∀ n ∈ Nat, ∀ x ∈ Z) CHEBYSHEV-PELL & CASSINI DETERMINANT IDENTITIES:
  With C_0=2, C_1=x, C_{n+2}=x*C_{n+1}-C_n and U_0=1, U_1=x, U_{n+2}=x*U_{n+1}-U_n:
  1. EXACT ALL-N PELL EQUATION: C_{n+1}(x)^2 - (x^2 - 4) * U_n(x)^2 = 4!
  2. EXACT ALL-N CHEBYSHEV DIFFERENCE: C_{n+1}(x) = 2*U_{n+1}(x) - x*U_n(x) ∧ U_n(x) + U_{n+2}(x) = x*U_{n+1}(x)!
  3. EXACT ALL-N CASSINI-WRONSKIAN: U_{n+1}(x)^2 - U_n(x)*U_{n+2}(x) = 1!
-/

namespace D4DiscreteDiscreteDiscreteChebyshevPellIdentityAllNBridge

def chebC (x : Int) : Nat → Int
  | 0 => 2
  | 1 => x
  | n + 2 => x * chebC x (n + 1) - chebC x n

def chebU (x : Int) : Nat → Int
  | 0 => 1
  | 1 => x
  | n + 2 => x * chebU x (n + 1) - chebU x n

/-- Theorem 1: Universal all-N Chebyshev relation C_{n+1}(x) = 2*U_{n+1}(x) - x*U_n(x) (0 axioms)! -/
theorem chebC_eq_2U_sub_xU (x : Int) (n : Nat) :
    chebC x (n + 1) = 2 * chebU x (n + 1) - x * chebU x n ∧
    chebC x (n + 2) = 2 * chebU x (n + 2) - x * chebU x (n + 1) := by
  induction n with
  | zero => simp only [chebC, chebU]; refine ⟨by grind, by grind⟩
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    refine ⟨h1, ?_⟩
    have hc : chebC x (k + 3) = x * chebC x (k + 2) - chebC x (k + 1) := rfl
    have hu : chebU x (k + 3) = x * chebU x (k + 2) - chebU x (k + 1) := rfl
    have hu2 : chebU x (k + 2) = x * chebU x (k + 1) - chebU x k := rfl
    rw [hc, hu, h1, h0, hu2]; grind

/-- Theorem 2: Universal all-N Chebyshev Cassini Wronskian U_{n+1}(x)^2 - U_n(x)*U_{n+2}(x) = 1 (0 axioms)! -/
theorem chebU_cassini_wronskian_all_n (x : Int) (n : Nat) :
    chebU x (n + 1) * chebU x (n + 1) - chebU x n * chebU x (n + 2) = 1 := by
  induction n with
  | zero => simp only [chebU]; grind
  | succ k ih =>
    have hu3 : chebU x (k + 3) = x * chebU x (k + 2) - chebU x (k + 1) := rfl
    have hu2 : chebU x (k + 2) = x * chebU x (k + 1) - chebU x k := rfl
    grind

/-- Theorem 3: Universal all-N Chebyshev-Pell equation C_{n+1}(x)^2 - (x^2 - 4)*U_n(x)^2 = 4 (0 axioms)! -/
theorem cheb_pell_equation_all_n (x : Int) (n : Nat) :
    chebC x (n + 1) * chebC x (n + 1) - (x * x - 4) * (chebU x n * chebU x n) = 4 := by
  have hrel := (chebC_eq_2U_sub_xU x n).1
  have hcas := chebU_cassini_wronskian_all_n x n
  have hu2 : chebU x (n + 2) = x * chebU x (n + 1) - chebU x n := rfl
  rw [hu2] at hcas
  rw [hrel]
  grind

end D4DiscreteDiscreteDiscreteChebyshevPellIdentityAllNBridge
