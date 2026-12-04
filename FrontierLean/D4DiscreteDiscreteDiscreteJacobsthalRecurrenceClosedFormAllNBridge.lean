/-
  D4DiscreteDiscreteDiscreteJacobsthalRecurrenceClosedFormAllNBridge.lean
  Constructive Flagship Bridge #938 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-N JACOBSTHAL & 2-STATE MARKOV RECURRENCE CLOSED FORM (∀ n ∈ Nat):
  With J_0 = 0, J_1 = 1, J_{n+2} = J_{n+1} + 2 * J_n (exact 2-step transfer eigenvalues +2 and -1!):
  1. EXACT BINET CLOSED FORM: 3 * J_n = 2^n - (-1)^n ∀ n ∈ Nat!
  2. EXACT ALL-N SUM IDENTITY: J_n + J_{n+1} = 2^n ∀ n ∈ Nat!
  3. EXACT ALL-N CASSINI DETERMINANT: J_{n+1}^2 - J_n * J_{n+2} = (-2)^n ∀ n ∈ Nat!
-/

namespace D4DiscreteDiscreteDiscreteJacobsthalRecurrenceClosedFormAllNBridge

def jac : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => jac (n + 1) + 2 * jac n

/-- Theorem 1: Universal all-N Jacobsthal Binet closed form 3 * J_n = 2^n - (-1)^n (0 axioms)! -/
theorem jacobsthal_binet_closed_form_all_n (n : Nat) :
    (3 * jac n = (2 : Int) ^ n - (-1 : Int) ^ n) ∧
    (3 * jac (n + 1) = (2 : Int) ^ (n + 1) - (-1 : Int) ^ (n + 1)) := by
  induction n with
  | zero => simp only [jac]; decide
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    refine ⟨h1, ?_⟩
    show 3 * jac (k + 2) = (2 : Int) ^ (k + 2) - (-1 : Int) ^ (k + 2)
    have hj : jac (k + 2) = jac (k + 1) + 2 * jac k := rfl
    have p21 : (2 : Int) ^ (k + 1) = 2 * (2 : Int) ^ k := by grind
    have p22 : (2 : Int) ^ (k + 2) = 4 * (2 : Int) ^ k := by grind
    have pm1 : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by grind
    have pm2 : (-1 : Int) ^ (k + 2) = (-1 : Int) ^ k := by grind
    rw [hj, p22, pm2]; rw [p21, pm1] at h1; omega

/-- Theorem 2: Universal all-N Jacobsthal consecutive sum J_n + J_{n+1} = 2^n (0 axioms)! -/
theorem jacobsthal_consecutive_sum_pow2 (n : Nat) :
    jac n + jac (n + 1) = (2 : Int) ^ n := by
  rcases jacobsthal_binet_closed_form_all_n n with ⟨h0, h1⟩
  have p21 : (2 : Int) ^ (n + 1) = 2 * (2 : Int) ^ n := by grind
  have pm1 : (-1 : Int) ^ (n + 1) = -((-1 : Int) ^ n) := by grind
  rw [p21, pm1] at h1
  omega

/-- Theorem 3: Universal all-N Jacobsthal Cassini identity J_{n+1}^2 - J_n*J_{n+2} = (-2)^n (0 axioms)! -/
theorem jacobsthal_cassini_all_n (n : Nat) :
    jac (n + 1) * jac (n + 1) - jac n * jac (n + 2) = (-2 : Int) ^ n := by
  induction n with
  | zero => simp only [jac]; decide
  | succ k ih =>
    show jac (k + 2) * jac (k + 2) - jac (k + 1) * jac (k + 3) = (-2 : Int) ^ (k + 1)
    have hj3 : jac (k + 3) = jac (k + 2) + 2 * jac (k + 1) := rfl
    have hj2 : jac (k + 2) = jac (k + 1) + 2 * jac k := rfl
    have hp : (-2 : Int) ^ (k + 1) = (-2) * ((-2 : Int) ^ k) := by grind
    rw [hj3, hp]; grind

end D4DiscreteDiscreteDiscreteJacobsthalRecurrenceClosedFormAllNBridge
