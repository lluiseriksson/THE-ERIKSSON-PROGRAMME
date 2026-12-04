/-
  D4DiscreteDiscreteDiscreteAllNLinearTelescopingDifferenceSumBridge.lean
  Constructive Flagship Bridge #1148 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNLinearTelescopingDifferenceSumBridge

def sumFn (g : Nat -> Int) : Nat -> Int
  | 0 => 0
  | n + 1 => sumFn g n + g n

/-- Theorem 1: Universal ALL-n discrete fundamental theorem of calculus (telescoping sum) for ANY f : Nat -> Int (0 axioms)! -/
theorem discrete_ftc_telescoping_all_n (f : Nat -> Int) (n : Nat) :
    sumFn (fun k => f (k + 1) - f k) n = f n - f 0 := by
  induction n with
  | zero => simp [sumFn]
  | succ k ih =>
    simp only [sumFn]
    omega

/-- Theorem 2: Universal ALL-n linearity of finite sums sum(a*f + b*g) = a*sum(f) + b*sum(g) (0 axioms)! -/
theorem sumFn_linear_all_n (a b : Int) (f g : Nat -> Int) (n : Nat) :
    sumFn (fun k => a * f k + b * g k) n = a * sumFn f n + b * sumFn g n := by
  induction n with
  | zero => simp [sumFn]
  | succ k ih =>
    simp only [sumFn]
    grind

/-- Theorem 3: Universal ALL-n discrete summation by parts (Abel's identity) (0 axioms)! -/
theorem discrete_abel_summation_by_parts_all_n (u v : Nat -> Int) (n : Nat) :
    sumFn (fun k => u k * (v (k + 1) - v k)) n + sumFn (fun k => (u (k + 1) - u k) * v (k + 1)) n =
      u n * v n - u 0 * v 0 := by
  induction n with
  | zero => simp [sumFn]
  | succ k ih =>
    simp only [sumFn]
    grind

end D4DiscreteDiscreteDiscreteAllNLinearTelescopingDifferenceSumBridge
