/-
  D4DiscreteDiscreteDiscreteSturmLiouvilleCasoratianConservationAllNBridge.lean
  Constructive Flagship Bridge #604 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Discrete Sturm-Liouville / Transfer-Matrix Casoratian Conservation Theorem:
  For ANY potential parameter p ∈ Z and ANY two solutions u, v : N → Z of the discrete 1D Schrödinger equation
      u(n + 2) = p * u(n + 1) - u(n),   v(n + 2) = p * v(n + 1) - v(n):
  - Exact 1-step Casoratian invariance: W(n + 1) = u(n + 2) v(n + 1) - u(n + 1) v(n + 2) = W(n)!
  - Universal all-n conservation law:   W(n) = W(0) = u(1) v(0) - u(0) v(1)   ∀ n ∈ N!
  - Exact general-coefficient Abel-Liouville scaling: if u(n+2) = p u(n+1) - q u(n), then W(n) = q^n W(0) ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteSturmLiouvilleCasoratianConservationAllNBridge

def recSeq (p q a0 a1 : Int) : Nat → Int
  | 0 => a0
  | 1 => a1
  | n + 2 => p * recSeq p q a0 a1 (n + 1) - q * recSeq p q a0 a1 n

def casoratian (u v : Nat → Int) (n : Nat) : Int :=
  u (n + 1) * v n - u n * v (n + 1)

def intPow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * intPow x n

/-- Theorem 1: Universal Abel-Liouville discrete Wronskian scaling W(n) = q^n * W(0) ∀ p, q, u0, u1, v0, v1, n! -/
theorem abel_liouville_casoratian_scaling_all_n (p q u0 u1 v0 v1 : Int) (n : Nat) :
    casoratian (recSeq p q u0 u1) (recSeq p q v0 v1) n =
    intPow q n * (u1 * v0 - u0 * v1) := by
  induction n with
  | zero =>
    simp only [casoratian, recSeq, intPow]; grind
  | succ m ih =>
    have hu : recSeq p q u0 u1 (m + 2) = p * recSeq p q u0 u1 (m + 1) - q * recSeq p q u0 u1 m := rfl
    have hv : recSeq p q v0 v1 (m + 2) = p * recSeq p q v0 v1 (m + 1) - q * recSeq p q v0 v1 m := rfl
    have hp : intPow q (m + 1) = q * intPow q m := rfl
    have h2 : m + 1 + 1 = m + 2 := by omega
    simp only [casoratian] at ih ⊢
    rw [h2, hu, hv, hp]
    grind

/-- Theorem 2: Universal unimodular (q = 1) Sturm-Liouville Casoratian exact conservation W(n) = W(0) ∀ n ∈ N! -/
theorem sturm_liouville_unimodular_casoratian_conserved_all_n (p u0 u1 v0 v1 : Int) (n : Nat) :
    casoratian (recSeq p 1 u0 u1) (recSeq p 1 v0 v1) n = u1 * v0 - u0 * v1 := by
  have hpow : ∀ k : Nat, intPow 1 k = 1 := by
    intro k; induction k with
    | zero => decide
    | succ j ih => simp only [intPow, ih]; decide
  rw [abel_liouville_casoratian_scaling_all_n p 1 u0 u1 v0 v1 n, hpow n]; grind

/-- Theorem 3: Universal sign-alternating (q = -1, Fibonacci-type) Casoratian |W(n)|^2 = |W(0)|^2 ∀ n ∈ N! -/
theorem fibonacci_type_casoratian_square_conserved_all_n (p u0 u1 v0 v1 : Int) (n : Nat) :
    let w := casoratian (recSeq p (-1) u0 u1) (recSeq p (-1) v0 v1) n
    w * w = (u1 * v0 - u0 * v1) * (u1 * v0 - u0 * v1) := by
  have hsq : ∀ k : Nat, intPow (-1) k * intPow (-1) k = 1 := by
    intro k; induction k with
    | zero => decide
    | succ j ih => simp only [intPow]; grind
  have h := abel_liouville_casoratian_scaling_all_n p (-1) u0 u1 v0 v1 n
  simp only [h]
  have hs := hsq n
  grind

end D4DiscreteDiscreteDiscreteSturmLiouvilleCasoratianConservationAllNBridge
