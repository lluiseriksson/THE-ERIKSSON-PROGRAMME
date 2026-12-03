/-
  D4DiscreteFibonacciLucasGoldenRatioTransferBridge.lean
  Constructive Flagship Bridge #264 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 1D Hard-Core Polymer / Monomer-Dimer Transfer Matrix M = [[1, 1], [1, 0]]:
  - Exact Fibonacci & Lucas recurrences F_{n+2} = F_{n+1} + F_n, L_{n+2} = L_{n+1} + L_n,
  - Exact Cassini determinant identity F_{n+1}^2 - F_n * F_{n+2} = (-1)^n for ALL n : Nat,
  - Exact Lucas trace identity L_{n+1} = F_n + F_{n+2} for ALL n : Nat,
  - Exact Pell-Lucas algebraic norm L_n^2 - 5 * F_n^2 = 4 * (-1)^n for ALL n : Nat!
-/

namespace D4DiscreteFibonacciLucasGoldenRatioTransferBridge

def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def luc : Nat → Int
  | 0 => 2
  | 1 => 1
  | n + 2 => luc (n + 1) + luc n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Exact Cassini determinant identity F_{n+1}^2 - F_n * F_{n+2} = (-1)^n for ALL n : Nat! -/
theorem fibonacci_cassini_determinant (n : Nat) :
    fib (n + 1) * fib (n + 1) - fib n * fib (n + 2) = altSign n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change fib (k + 2) * fib (k + 2) - fib (k + 1) * fib (k + 3) = altSign (k + 1)
    have hf1 : fib (k + 3) = fib (k + 2) + fib (k + 1) := rfl
    have hf2 : fib (k + 2) = fib (k + 1) + fib k := rfl
    have hs : altSign (k + 1) = -altSign k := rfl
    rw [hf1, hs, Int.mul_add]
    have hstep : fib (k + 2) * fib (k + 2) - fib (k + 1) * fib (k + 2) = fib k * fib (k + 2) := by
      rw [← Int.sub_mul, hf2]
      have hsub : fib (k + 1) + fib k - fib (k + 1) = fib k := by omega
      rw [hsub]
    omega

/-- Theorem 2: Exact Lucas partition-trace identity L_{n+1} = F_n + F_{n+2} for ALL n : Nat! -/
theorem lucas_equals_fib_trace (n : Nat) :
    luc (n + 1) = fib n + fib (n + 2) ∧ luc (n + 2) = fib (n + 1) + fib (n + 3) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    constructor
    · exact h1
    · change luc (k + 2) + luc (k + 1) = fib (k + 2) + (fib (k + 3) + fib (k + 2))
      rw [h1, h0]
      have hf : fib (k + 2) = fib (k + 1) + fib k := rfl
      have hf3 : fib (k + 3) = fib (k + 2) + fib (k + 1) := rfl
      omega

/-- Theorem 3: Exact Lucas-Fibonacci Pell-norm identity L_n^2 - 5 * F_n^2 = 4 * (-1)^n for ALL n : Nat! -/
theorem lucas_fibonacci_pell_norm (n : Nat) :
    luc n * luc n - 5 * (fib n * fib n) = 4 * altSign n := by
  cases n with
  | zero => rfl
  | succ k =>
    have htr := (lucas_equals_fib_trace k).1
    have hcas := fibonacci_cassini_determinant k
    have hf2 : fib (k + 2) = fib (k + 1) + fib k := rfl
    have hs : altSign (k + 1) = -altSign k := rfl
    rw [htr, hf2, hs]
    simp only [Int.mul_add, Int.add_mul]
    rw [Int.mul_comm (fib k) (fib (k + 1))]
    rw [hf2, Int.mul_add] at hcas
    rw [Int.mul_comm (fib k) (fib (k + 1))] at hcas
    omega

/-- Theorem 4: Exact 2-step exponential polymer-growth doubling F_{n+3} >= 2 * F_{n+1} for ALL n : Nat! -/
theorem fibonacci_two_step_doubling (n : Nat) :
    0 ≤ fib n ∧ 2 * fib (n + 1) ≤ fib (n + 3) := by
  have hnn : ∀ m : Nat, 0 ≤ fib m ∧ 0 ≤ fib (m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨by decide, by decide⟩
    | succ j ihj =>
      rcases ihj with ⟨h0, h1⟩
      exact ⟨h1, by change 0 ≤ fib (j + 1) + fib j; omega⟩
  have h1 := (hnn n).1
  have h2 := (hnn n).2
  have hf2 : fib (n + 2) = fib (n + 1) + fib n := rfl
  have hf3 : fib (n + 3) = fib (n + 2) + fib (n + 1) := rfl
  exact ⟨h1, by omega⟩

end D4DiscreteFibonacciLucasGoldenRatioTransferBridge
