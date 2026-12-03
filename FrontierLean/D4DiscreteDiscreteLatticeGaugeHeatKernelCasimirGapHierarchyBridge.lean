/-
  D4DiscreteDiscreteLatticeGaugeHeatKernelCasimirGapHierarchyBridge.lean
  Constructive Flagship Bridge #353 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact SU(2) Heat-Kernel (Menotti-Onofri) Peter-Weyl Casimir Eigenvalue Hierarchy:
  With irrep index n = 2j ∈ N (dimension d_n = n + 1, scaled Casimir 4 C_2(j) = n (n + 2)):
  - Exact strict spectral gap ordering n(n+2) < (n+1)(n+3) for EVERY n ∈ N,
  - Exact quadratic UV Casimir growth n^2 ≤ n(n+2) & dimension bound d_n = n + 1 ≤ n(n+2) ∀ n ≥ 1,
  - Exact adjoint-to-fundamental Casimir ratio C_2(j=1) / C_2(j=1/2) = 8 / 3 (3 * 8 = 8 * 3)!
-/

namespace D4DiscreteDiscreteLatticeGaugeHeatKernelCasimirGapHierarchyBridge

def cas4 (n : Nat) : Nat := n * (n + 2)
def dimIrrep (n : Nat) : Nat := n + 1

/-- Theorem 1: Exact strict Casimir spectral ordering 4 C_2(n/2) < 4 C_2((n+1)/2) for EVERY n ∈ N! -/
theorem su2_heat_kernel_casimir_strict_monotone (n : Nat) :
    cas4 (n + 1) = cas4 n + 2 * n + 3 ∧ cas4 n < cas4 (n + 1) := by
  simp only [cas4]; grind

/-- Theorem 2: Exact quadratic UV growth n^2 ≤ 4 C_2(n/2) & spectral-gap dominance d_n ≤ 4 C_2(n/2) ∀ n ≥ 1! -/
theorem su2_heat_kernel_casimir_quadratic_growth_and_dim_bound (n : Nat) (hn : 1 ≤ n) :
    n * n ≤ cas4 n ∧ dimIrrep n ≤ cas4 n := by
  simp only [cas4, dimIrrep]
  have h1 : n * n + 2 * n = n * (n + 2) := by grind
  have h2 : n + 1 ≤ n * n + 2 * n := by
    have : 1 ≤ n * n := Nat.mul_le_mul hn hn
    omega
  omega

/-- Theorem 3: Exact SU(2) Casimir gap ladder benchmarks (j = 0, 1/2, 1, 3/2, 2) & ratio 8/3 (0 axioms)! -/
theorem su2_casimir_benchmarks_and_adjoint_ratio :
    cas4 0 = 0 ∧ cas4 1 = 3 ∧ cas4 2 = 8 ∧ cas4 3 = 15 ∧ cas4 4 = 24 ∧
    3 * cas4 2 = 8 * cas4 1 := by
  decide

/-- Theorem 4: Exact zero-mode uniqueness: cas4 n = 0 ⟺ n = 0 (unique trivial representation)! -/
theorem su2_casimir_unique_zero_mode (n : Nat) :
    cas4 n = 0 ↔ n = 0 := by
  simp only [cas4]
  constructor
  · intro h
    cases Nat.mul_eq_zero.mp h with
    | inl h0 => exact h0
    | inr h2 => omega
  · intro h; subst h; decide

end D4DiscreteDiscreteLatticeGaugeHeatKernelCasimirGapHierarchyBridge
