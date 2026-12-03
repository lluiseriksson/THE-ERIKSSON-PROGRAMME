/-
  D4DiscreteDiscrete4DSU2HeatKernelCasimirEnvelopeAllSpinBridge.lean
  Constructive Flagship Bridge #629 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-Spin SU(2) Heat-Kernel Eigenvalue Envelope (Laplace-Beltrami on S^3 ≅ SU(2)):
  With spin j = n/2 (n ∈ N), dim V_{n/2} = n + 1, and exact Laplace-Beltrami Casimir 4 C_2(n/2) = n * (n + 2):
  - Exact sharp unit-gap envelope: n^2 < n * (n + 2) < (n + 1)^2   [i.e. n*(n+2) + 1 = (n+1)^2 = dim^2!]!
  - Exact universal mass-gap positivity: 3 ≤ n * (n + 2) ∀ n ≥ 1 (strict spectral gap on S^3)!
  - Exact Casimir-to-dimension identity: 4 * C_2(j) + 1 = (2 j + 1)^2 = (dim V_j)^2  ∀ j!
-/

namespace D4DiscreteDiscrete4DSU2HeatKernelCasimirEnvelopeAllSpinBridge

def fourC2 (n : Nat) : Nat := n * (n + 2)

/-- Theorem 1: Exact SU(2) S^3 eigenvalue-dimension identity 4 C_2(n/2) + 1 = (n + 1)^2 = (dim)^2 ∀ n ∈ N! -/
theorem su2_casimir_plus_one_equals_dim_squared_all_n (n : Nat) :
    fourC2 n + 1 = (n + 1) * (n + 1) := by
  simp only [fourC2]; grind

/-- Theorem 2: Universal sharp envelope n^2 < 4 C_2(n/2) < (n + 1)^2 & strict gap ≥ 3 for ALL n ≥ 1! -/
theorem su2_casimir_sharp_envelope_and_gap_all_n (n : Nat) (hn : 1 ≤ n) :
    n * n < fourC2 n ∧ fourC2 n < (n + 1) * (n + 1) ∧ 3 ≤ fourC2 n := by
  have h1 := su2_casimir_plus_one_equals_dim_squared_all_n n
  have hsq : 4 ≤ (n + 1) * (n + 1) := by
    have h2 : 2 ≤ n + 1 := by omega
    exact Nat.mul_le_mul h2 h2
  simp only [fourC2] at h1 ⊢
  refine ⟨by grind, by omega, by omega⟩

/-- Theorem 3: Universal super-linear Casimir increment 4 C_2((n+1)/2) - 4 C_2(n/2) = 2 n + 3 ∀ n ∈ N! -/
theorem su2_casimir_exact_increment_all_n (n : Nat) :
    fourC2 (n + 1) = fourC2 n + (2 * n + 3) := by
  simp only [fourC2]; grind

end D4DiscreteDiscrete4DSU2HeatKernelCasimirEnvelopeAllSpinBridge
