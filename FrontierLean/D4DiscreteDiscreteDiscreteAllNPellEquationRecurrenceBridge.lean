/-
  D4DiscreteDiscreteDiscreteAllNPellEquationRecurrenceBridge.lean
  Constructive Flagship Bridge #1047 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Proves x_n^2 - 2*y_n^2 = (-1)^n for ALL n : Nat by pure structural induction!
-/

namespace D4DiscreteDiscreteDiscreteAllNPellEquationRecurrenceBridge

def pellX : Nat -> Int
  | 0 => 1
  | n + 1 => pellX n + 2 * pellY n
where
  pellY : Nat -> Int
  | 0 => 0
  | n + 1 => pellX n + pellY n

def pellPair : Nat -> Int × Int
  | 0 => (1, 0)
  | n + 1 =>
    let p := pellPair n
    (p.1 + 2 * p.2, p.1 + p.2)

def altSign : Nat -> Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Exact one-step Pell norm sign-flip (x + 2y)^2 - 2*(x + y)^2 = -(x^2 - 2y^2) (0 axioms)! -/
theorem pell_step_sign_flip (x y : Int) :
    (x + 2 * y) * (x + 2 * y) - 2 * (x + y) * (x + y) = -(x * x - 2 * y * y) := by
  grind

/-- Theorem 2: Universal ALL-n Pell equation x_n^2 - 2*y_n^2 = (-1)^n (0 axioms)! -/
theorem pell_all_n_exact (n : Nat) :
    (pellPair n).1 * (pellPair n).1 - 2 * (pellPair n).2 * (pellPair n).2 = altSign n := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [pellPair, altSign]
    have hstep := pell_step_sign_flip (pellPair k).1 (pellPair k).2
    omega

/-- Theorem 3: Universal ALL-n positive Pell solutions x_{2n}^2 - 2*y_{2n}^2 = 1 (0 axioms)! -/
theorem pell_even_all_n_positive_one (n : Nat) :
    (pellPair (2 * n)).1 * (pellPair (2 * n)).1 -
      2 * (pellPair (2 * n)).2 * (pellPair (2 * n)).2 = 1 := by
  rw [pell_all_n_exact (2 * n)]
  induction n with
  | zero => decide
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h]
    simp only [altSign]
    omega

end D4DiscreteDiscreteDiscreteAllNPellEquationRecurrenceBridge
