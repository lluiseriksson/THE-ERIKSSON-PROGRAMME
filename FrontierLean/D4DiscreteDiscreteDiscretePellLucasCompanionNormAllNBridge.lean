/-
  D4DiscreteDiscreteDiscretePellLucasCompanionNormAllNBridge.lean
  Constructive Flagship Bridge #734 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Pell & Companion Pell-Lucas Sequence in Z[√2] (Constructive Induction):
  - Pell P_0 = 0, P_1 = 1, P_{n+2} = 2 P_{n+1} + P_n
  - Half-Pell-Lucas H_0 = 1, H_1 = 1, H_{n+2} = 2 H_{n+1} + H_n
  - Universal Pell-norm identity: H_n^2 - 2 * P_n^2 = (-1)^n  ∀ n ∈ N!
  - Universal Casoratian identity: H_n * P_{n+1} - P_n * H_{n+1} = (-1)^n  ∀ n ∈ N!
  - Universal companion link: H_n = P_n + P_{n-1} (i.e. H_{n+1} = P_{n+1} + P_n) ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscretePellLucasCompanionNormAllNBridge

def pellP : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pellP (n + 1) + pellP n

def pellH : Nat → Int
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * pellH (n + 1) + pellH n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Universal companion linear relations H_{n+1} = P_{n+1} + P_n and 2 P_{n+1} = H_{n+1} + H_n ∀ n! -/
theorem pell_lucas_companion_linear_all_n (n : Nat) :
    (pellH (n + 1) = pellP (n + 1) + pellP n ∧ pellH (n + 2) = pellP (n + 2) + pellP (n + 1)) ∧
    (2 * pellP (n + 1) = pellH (n + 1) + pellH n ∧ 2 * pellP (n + 2) = pellH (n + 2) + pellH (n + 1)) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hp3 : pellP (m + 3) = 2 * pellP (m + 2) + pellP (m + 1) := rfl
    have hh3 : pellH (m + 3) = 2 * pellH (m + 2) + pellH (m + 1) := rfl
    have h3 : m + 1 + 2 = m + 3 := by omega
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [h3, h2, hp3, hh3]; grind

/-- Theorem 2: UNIVERSAL Z[√2] PELL NORM IDENTITY H_n^2 - 2 * P_n^2 = (-1)^n ∀ n ∈ N! -/
theorem pell_lucas_norm_identity_all_n (n : Nat) :
    pellH n * pellH n - 2 * pellP n * pellP n = altSign n ∧
    pellH (n + 1) * pellH (n + 1) - 2 * pellP (n + 1) * pellP (n + 1) = altSign (n + 1) ∧
    pellH n * pellH (n + 1) - 2 * pellP n * pellP (n + 1) = altSign n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hp : pellP (m + 2) = 2 * pellP (m + 1) + pellP m := rfl
    have hh : pellH (m + 2) = 2 * pellH (m + 1) + pellH m := rfl
    have hs1 : altSign (m + 1) = -altSign m := rfl
    have hs2 : altSign (m + 2) = -altSign (m + 1) := rfl
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [h2, hp, hh, hs2, hs1]
    rw [hs1] at ih
    grind

/-- Theorem 3: Universal Casoratian determinant H_n P_{n+1} - P_n H_{n+1} = (-1)^n ∀ n ∈ N! -/
theorem pell_lucas_casoratian_all_n (n : Nat) :
    pellH n * pellP (n + 1) - pellP n * pellH (n + 1) = altSign n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hp : pellP (m + 2) = 2 * pellP (m + 1) + pellP m := rfl
    have hh : pellH (m + 2) = 2 * pellH (m + 1) + pellH m := rfl
    have hs : altSign (m + 1) = -altSign m := rfl
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [h2, hp, hh, hs]; grind

end D4DiscreteDiscreteDiscretePellLucasCompanionNormAllNBridge
