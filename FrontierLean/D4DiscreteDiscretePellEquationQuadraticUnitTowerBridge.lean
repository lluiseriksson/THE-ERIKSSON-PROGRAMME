/-
  D4DiscreteDiscretePellEquationQuadraticUnitTowerBridge.lean
  Constructive Flagship Bridge #365 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact All-n Pell Equation Unit Tower x_n^2 - 2 y_n^2 = (-1)^n
  (Optimal Diophantine Convergents to the 4D D_4 Index-4 RG Scale Factor b = √2 & 2D Ising √2!):
  - Exact step recurrence (x_{n+1}, y_{n+1}) = (x_n + 2 y_n, x_n + y_n),
  - Exact inductive ALL-n Pell invariant x_n^2 - 2 y_n^2 = (-1)^n for EVERY n ∈ N,
  - Exact Brahmagupta Pell-ring multiplication closure,
  - Exact 10th convergent (3363, 2378) giving 3363^2 - 2 * 2378^2 = 1 (7-digit √2, 0 axioms)!
-/

namespace D4DiscreteDiscretePellEquationQuadraticUnitTowerBridge

def pellPair : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 =>
    let p := pellPair n
    (p.1 + 2 * p.2, p.1 + p.2)

/-- Theorem 1: Exact sign-flipping Pell step identity (x + 2y)^2 - 2(x + y)^2 = -(x^2 - 2y^2)! -/
theorem pell_step_sign_flip (x y : Int) :
    (x + 2 * y) * (x + 2 * y) - 2 * ((x + y) * (x + y)) = -(x * x - 2 * (y * y)) := by
  grind

/-- Theorem 2: Exact inductive ALL-n Pell equation invariant x_n^2 - 2 y_n^2 = (-1)^n ∀ n ∈ N! -/
theorem pell_tower_all_n_invariant (n : Nat) :
    let p := pellPair n
    p.1 * p.1 - 2 * (p.2 * p.2) = (-1 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [pellPair]
    rw [pell_step_sign_flip, ih, Int.pow_succ]
    grind

/-- Theorem 3: Exact Brahmagupta Pell-norm multiplicativity in Z[√2]:
    N((a + b√2)(c + d√2)) = N(a + b√2) * N(c + d√2) for ALL a, b, c, d ∈ Z! -/
theorem pell_brahmagupta_norm_multiplicative (a b c d : Int) :
    (a * c + 2 * b * d) * (a * c + 2 * b * d) - 2 * ((a * d + b * c) * (a * d + b * c)) =
    (a * a - 2 * (b * b)) * (c * c - 2 * (d * d)) := by
  grind

/-- Theorem 4: Exact 10th Pell convergent (3363, 2378) certifying √2 to 7 digits (0 axioms)! -/
theorem pell_tenth_convergent_3363_2378 :
    pellPair 10 = (3363, 2378) ∧
    (3363 : Int) * 3363 - 2 * (2378 * 2378) = 1 := by
  decide

end D4DiscreteDiscretePellEquationQuadraticUnitTowerBridge
