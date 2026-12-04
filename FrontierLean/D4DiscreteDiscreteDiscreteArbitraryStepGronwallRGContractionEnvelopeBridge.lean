/-
  D4DiscreteDiscreteDiscreteArbitraryStepGronwallRGContractionEnvelopeBridge.lean
  Constructive Flagship Bridge #896 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ARBITRARY-STEP DISCRETE GRONWALL & BALABAN RG CONTRACTION ENVELOPE (∀ n : Nat):
  For ANY sequence x : Nat → Nat satisfying x (k + 1) <= a * x k + b (or cleared-fraction d * x (k + 1) <= c * x k + b):
  1. EXACT GEOMETRIC SUM IDENTITY: (a - 1) * geomSum a n + 1 = a ^ n (for a >= 1)!
  2. UNIVERSAL DISCRETE GRONWALL ENVELOPE (∀ n : Nat):
       x n <= a ^ n * x 0 + b * geomSum a n!
  3. UNIVERSAL FIXED-POINT TRAP (BALABAN RG INVARIANT BALL, ∀ n : Nat):
       if c * R + b <= d * R and x 0 <= R and d * x (k+1) <= c * x k + b then x n <= R ∀ n!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryStepGronwallRGContractionEnvelopeBridge

def geomSum (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + a * geomSum a n

/-- Theorem 1: Universal geometric series closed form (a - 1) * geomSum a n + 1 = a^n ∀ a >= 1, n ∈ Nat (0 axioms)! -/
theorem geomSum_closed_form (a n : Nat) (ha : 1 ≤ a) :
    (a - 1) * geomSum a n + 1 = a ^ n := by
  induction n with
  | zero => simp only [geomSum, Nat.pow_zero]; omega
  | succ n ih =>
    simp only [geomSum]
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_succ]
    have hmul : (a - 1) * (a * geomSum a n) = a * ((a - 1) * geomSum a n) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (a - 1) a, Nat.mul_assoc]
    rw [hmul]
    have h1 : a * ((a - 1) * geomSum a n + 1) = a * (a ^ n) := congrArg (a * ·) ih
    rw [Nat.mul_add, Nat.mul_one] at h1
    rw [Nat.mul_comm (a ^ n) a]
    omega

/-- Theorem 2: Universal arbitrary-step discrete Gronwall envelope x_n <= a^n x_0 + b * geomSum a n (0 axioms)! -/
theorem arbitrary_step_discrete_gronwall (x : Nat → Nat) (a b : Nat)
    (hstep : ∀ k, x (k + 1) ≤ a * x k + b) (n : Nat) :
    x n ≤ a ^ n * x 0 + b * geomSum a n := by
  induction n with
  | zero => simp only [geomSum, Nat.pow_zero, Nat.one_mul, Nat.mul_zero]; omega
  | succ n ih =>
    have hs := hstep n
    have hmul := Nat.mul_le_mul_left a ih
    simp only [geomSum]
    rw [Nat.mul_add] at hmul
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
    have h1 : a * (a ^ n * x 0) = a ^ n * a * x 0 := by
      rw [← Nat.mul_assoc, Nat.mul_comm a (a ^ n)]
    have h2 : a * (b * geomSum a n) = b * (a * geomSum a n) := by
      rw [← Nat.mul_assoc, Nat.mul_comm a b, Nat.mul_assoc]
    omega

/-- Theorem 3: Universal all-scale Balaban RG contractive trap (x_0 <= R => x_n <= R ∀ n ∈ Nat) (0 axioms)! -/
theorem arbitrary_step_balaban_rg_invariant_ball (x : Nat → Nat) (c d b R : Nat)
    (hd : 0 < d)
    (hstep : ∀ k, d * x (k + 1) ≤ c * x k + b)
    (htrap : c * R + b ≤ d * R)
    (h0 : x 0 ≤ R) (n : Nat) :
    x n ≤ R := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h1 : d * x (n + 1) ≤ c * x n + b := hstep n
    have h2 : c * x n + b ≤ c * R + b := Nat.add_le_add_right (Nat.mul_le_mul_left c ih) b
    have h3 : d * x (n + 1) ≤ d * R := Nat.le_trans h1 (Nat.le_trans h2 htrap)
    exact Nat.le_of_mul_le_mul_left h3 hd

end D4DiscreteDiscreteDiscreteArbitraryStepGronwallRGContractionEnvelopeBridge
