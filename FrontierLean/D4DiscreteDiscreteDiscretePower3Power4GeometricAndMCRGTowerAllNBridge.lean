/-
  D4DiscreteDiscreteDiscretePower3Power4GeometricAndMCRGTowerAllNBridge.lean
  Constructive Flagship Bridge #747 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Power-of-3, Power-of-4 Geometric Sums & D_4 Index-4 MCRG Scale Tower (Constructive Induction):
  - Universal base-3 sum: 2 * Σ_{k=0}^{n-1} 3^k = 3^n - 1  ∀ n ∈ N!
  - Universal base-4 sum: 3 * Σ_{k=0}^{n-1} 4^k = 4^n - 1  ∀ n ∈ N!
  - Universal 4D D_4 MCRG volume tower identity: 4^n = 2^(2n) and 16^n = 4^(2n)  ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscretePower3Power4GeometricAndMCRGTowerAllNBridge

def powN (b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => b * powN b n

def sumPow (b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumPow b n + powN b n

/-- Theorem 1: Universal base-3 geometric identity 2 * Σ_{k=0}^{n-1} 3^k + 1 = 3^n ∀ n ∈ N! -/
theorem base3_geometric_sum_all_n (n : Nat) :
    2 * sumPow 3 n + 1 = powN 3 n := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumPow, powN]; omega

/-- Theorem 2: Universal base-4 geometric identity 3 * Σ_{k=0}^{n-1} 4^k + 1 = 4^n ∀ n ∈ N! -/
theorem base4_geometric_sum_all_n (n : Nat) :
    3 * sumPow 4 n + 1 = powN 4 n := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumPow, powN]; omega

/-- Theorem 3: Universal 4D D_4 index-4 MCRG volume tower 4^n = 2^(2n) and 16^n = 4^(2n) ∀ n ∈ N! -/
theorem d4_mcrg_volume_tower_4pow_16pow_all_n (n : Nat) :
    powN 4 n = powN 2 (2 * n) ∧ powN 16 n = powN 4 (2 * n) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m) + 2 := by omega
    rw [h2]
    have p4 : powN 4 (m + 1) = 4 * powN 4 m := rfl
    have p16 : powN 16 (m + 1) = 16 * powN 16 m := rfl
    have p22 : powN 2 (2 * m + 2) = 2 * (2 * powN 2 (2 * m)) := rfl
    have p42 : powN 4 (2 * m + 2) = 4 * (4 * powN 4 (2 * m)) := rfl
    rw [p4, p16, p22, p42]; omega

end D4DiscreteDiscreteDiscretePower3Power4GeometricAndMCRGTowerAllNBridge
