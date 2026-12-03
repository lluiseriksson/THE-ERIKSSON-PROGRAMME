/-
  D4DiscreteDiscreteFrobeniusPerronStochasticRowSumBridge.lean
  Constructive Flagship Bridge #317 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2-State Markov / Heat-Bath Dobrushin Ergodicity Contraction & All-Time Mixing Bridge:
  For any integer-scaled 2x2 stochastic transition matrix P = [[p, D-p], [q, D-q]] (row sum = D):
  - Exact constant-vector preservation P (c, c) = (D c, D c),
  - Exact oscillation identity (P f)_0 - (P f)_1 = (p - q) (f_0 - f_1),
  - Exact inductive ALL-TIME geometric mixing (P^n f)_0 - (P^n f)_1 = (p - q)^n (f_0 - f_1) ∀ n ∈ N,
    yielding strict exponential convergence whenever |p - q| < D!
-/

namespace D4DiscreteDiscreteFrobeniusPerronStochasticRowSumBridge

def stepP (D p q : Int) (v : Int × Int) : Int × Int :=
  (p * v.1 + (D - p) * v.2, q * v.1 + (D - q) * v.2)

def iterP (D p q : Int) : Nat → Int × Int → Int × Int
  | 0, v => v
  | n + 1, v => stepP D p q (iterP D p q n v)

/-- Theorem 1: Exact stochastic constant preservation P (c, c) = (D c, D c) ∀ D, p, q, c ∈ Z! -/
theorem markov_preserves_constants (D p q c : Int) :
    stepP D p q (c, c) = (D * c, D * c) := by
  simp only [stepP]
  grind

/-- Theorem 2: Exact 1-step Dobrushin oscillation identity (P f)_0 - (P f)_1 = (p - q)(f_0 - f_1)! -/
theorem markov_dobrushin_one_step_oscillation (D p q f0 f1 : Int) :
    let v := stepP D p q (f0, f1)
    v.1 - v.2 = (p - q) * (f0 - f1) := by
  simp only [stepP]
  grind

/-- Theorem 3: Exact inductive ALL-TIME geometric mixing identity
    (P^n f)_0 - (P^n f)_1 = (p - q)^n (f_0 - f_1) for EVERY n ∈ N! -/
theorem markov_dobrushin_all_time_geometric_mixing (D p q f0 f1 : Int) (n : Nat) :
    let v := iterP D p q n (f0, f1)
    v.1 - v.2 = (p - q) ^ n * (f0 - f1) := by
  induction n with
  | zero =>
    simp only [iterP, Int.pow_zero, Int.one_mul]
  | succ k ih =>
    simp only [iterP, stepP]
    have h1 : (p * (iterP D p q k (f0, f1)).1 + (D - p) * (iterP D p q k (f0, f1)).2) -
              (q * (iterP D p q k (f0, f1)).1 + (D - q) * (iterP D p q k (f0, f1)).2) =
              (p - q) * ((iterP D p q k (f0, f1)).1 - (iterP D p q k (f0, f1)).2) := by grind
    rw [h1, ih]
    have hpow : (p - q) ^ (k + 1) = (p - q) ^ k * (p - q) := Int.pow_succ (p - q) k
    rw [hpow]
    grind

end D4DiscreteDiscreteFrobeniusPerronStochasticRowSumBridge
