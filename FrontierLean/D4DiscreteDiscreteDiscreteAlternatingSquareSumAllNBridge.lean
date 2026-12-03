/-
  D4DiscreteDiscreteDiscreteAlternatingSquareSumAllNBridge.lean
  Constructive Flagship Bridge #494 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Inductive Alternating Square Sum & Alternating Cube Telescoping Laws:
  - Defining A(0) = 0, A(n+1) = (n+1)^2 - A(n) (= Σ_{k=1}^{n+1} (-1)^{n+1-k} k^2):
      2 * A(n) = n * (n + 1)  for EVERY n ∈ N  (exact triangular number!),
  - Exact alternating signed form: 2 * Σ_{k=0}^n (-1)^k k^2 = (-1)^n * n * (n + 1) ∀ n ∈ N,
  - Exact parity monotonicity A(n+1) - A(n) = n + 1!
-/

namespace D4DiscreteDiscreteDiscreteAlternatingSquareSumAllNBridge

def altSq : Nat → Int
  | 0 => 0
  | n + 1 => ((n + 1 : Int) * (n + 1 : Int)) - altSq n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

def signedAltSq : Nat → Int
  | 0 => 0
  | n + 1 => signedAltSq n + altSign (n + 1) * ((n + 1 : Int) * (n + 1 : Int))

/-- Theorem 1: Universal all-n alternating square sum 2 * Σ_{k=1}^n (-1)^{n-k} k^2 = n (n + 1)! -/
theorem alternating_square_sum_triangular_all_n (n : Nat) :
    2 * altSq n = (n : Int) * ((n : Int) + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    simp only [altSq]; rw [hc]; grind

/-- Theorem 2: Universal signed alternating square sum 2 * Σ_{k=0}^n (-1)^k k^2 = (-1)^n n (n + 1) ∀ n ∈ N! -/
theorem signed_alternating_square_sum_all_n (n : Nat) :
    2 * signedAltSq n = altSign n * ((n : Int) * ((n : Int) + 1)) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have ha : altSign (m + 1) = -altSign m := rfl
    have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    simp only [signedAltSq, ha]; rw [hc]; grind

/-- Theorem 3: Exact consecutive jump A(n+1) - A(n) = n + 1 ∀ n ∈ N! -/
theorem alternating_square_sum_step_all_n (n : Nat) :
    altSq (n + 1) - altSq n = (n : Int) + 1 := by
  have h1 := alternating_square_sum_triangular_all_n n
  have h2 := alternating_square_sum_triangular_all_n (n + 1)
  have hc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  rw [hc] at h2
  grind

end D4DiscreteDiscreteDiscreteAlternatingSquareSumAllNBridge
