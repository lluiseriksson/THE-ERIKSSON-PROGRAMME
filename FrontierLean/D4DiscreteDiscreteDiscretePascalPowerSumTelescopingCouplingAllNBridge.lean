/-
  D4DiscreteDiscreteDiscretePascalPowerSumTelescopingCouplingAllNBridge.lean
  Constructive Flagship Bridge #757 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Pascal Telescoping Power-Sum Recurrence Hierarchy (Constructive Induction):
  - Degree-2 telescoping: 2 * S_1(n) + n = (n + 1)^2 - 1  ∀ n ∈ N!
  - Degree-3 telescoping: 3 * S_2(n) + 3 * S_1(n) + n = (n + 1)^3 - 1  ∀ n ∈ N!
  - Degree-4 telescoping: 4 * S_3(n) + 6 * S_2(n) + 4 * S_1(n) + n = (n + 1)^4 - 1  ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscretePascalPowerSumTelescopingCouplingAllNBridge

def S1 : Nat → Int
  | 0 => 0
  | n + 1 => S1 n + (n : Int)

def S2 : Nat → Int
  | 0 => 0
  | n + 1 => S2 n + (n : Int) * (n : Int)

def S3 : Nat → Int
  | 0 => 0
  | n + 1 => S3 n + (n : Int) * (n : Int) * (n : Int)

/-- Theorem 1: Universal degree-2 Pascal telescoping 2 * S_1(n) + n = n^2 ∀ n ∈ N! -/
theorem pascal_telescoping_deg2_all_n (n : Nat) :
    2 * S1 n + (n : Int) = (n : Int) * (n : Int) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [S1]; grind

/-- Theorem 2: Universal degree-3 Pascal telescoping 3 * S_2(n) + 3 * S_1(n) + n = n^3 ∀ n ∈ N! -/
theorem pascal_telescoping_deg3_all_n (n : Nat) :
    3 * S2 n + 3 * S1 n + (n : Int) = (n : Int) ^ 3 := by
  induction n with
  | zero => decide
  | succ m ih => simp only [S2, S1]; grind

/-- Theorem 3: Universal degree-4 Pascal telescoping 4*S_3(n) + 6*S_2(n) + 4*S_1(n) + n = n^4 ∀ n ∈ N! -/
theorem pascal_telescoping_deg4_all_n (n : Nat) :
    4 * S3 n + 6 * S2 n + 4 * S1 n + (n : Int) = (n : Int) ^ 4 := by
  induction n with
  | zero => decide
  | succ m ih => simp only [S3, S2, S1]; grind

end D4DiscreteDiscreteDiscretePascalPowerSumTelescopingCouplingAllNBridge
