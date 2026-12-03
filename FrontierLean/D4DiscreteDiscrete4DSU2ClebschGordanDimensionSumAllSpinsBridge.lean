/-
  D4DiscreteDiscrete4DSU2ClebschGordanDimensionSumAllSpinsBridge.lean
  Constructive Flagship Bridge #585 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-Spin SU(2) Clebsch-Gordan Dimension & Casimir Sum Rules (Peter-Weyl Lattice Coupling):
  Using integer spin labels a = 2*j_1 ∈ N, b = 2*j_2 ∈ N (dimension d(a) = a + 1):
  For ANY a ≥ b (general case by commutativity):
  - Exact Clebsch-Gordan dimension sum:
      Σ_{k=0}^b (a - b + 2 k + 1) = (a + 1) * (b + 1)   ∀ a, b ∈ N (with b ≤ a)!
  - Exact SU(2) Casimir-weighted Clebsch-Gordan sum (with 4 * C_2(j) = n * (n + 2)):
      Σ_{k=0}^b (a - b + 2k + 1) * (a - b + 2k) * (a - b + 2k + 2)
        = (a + 1) * (b + 1) * (a * (a + 2) + b * (b + 2))   ∀ b ≤ a!
  Both proved universally by induction over ALL (a, b) ∈ N × N!
-/

namespace D4DiscreteDiscrete4DSU2ClebschGordanDimensionSumAllSpinsBridge

def cgDimSum (a b : Nat) : Nat → Nat
  | 0 => a - b + 1
  | k + 1 => cgDimSum a b k + (a - b + 2 * (k + 1) + 1)

def cgCasSum (a b : Nat) : Nat → Nat
  | 0 => (a - b + 1) * (a - b) * (a - b + 2)
  | k + 1 =>
    let n := a - b + 2 * (k + 1)
    cgCasSum a b k + (n + 1) * n * (n + 2)

private theorem cgDimSum_closed (d k : Nat) :
    cgDimSum (d + k) k k = (d + k + 1) * (k + 1) := by
  have hgen : ∀ m : Nat, cgDimSum (d + k) k m = (m + 1) * (d + m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [cgDimSum]
      have hsub : d + k - k = d := by omega
      rw [hsub]; grind
    | succ j ih =>
      simp only [cgDimSum]
      have hsub : d + k - k = d := by omega
      rw [hsub, ih]; grind
  rw [hgen k]; grind

/-- Theorem 1: Universal SU(2) Clebsch-Gordan dimension identity Σ_{k=0}^b (a-b+2k+1) = (a+1)(b+1) ∀ b ≤ a! -/
theorem su2_clebsch_gordan_dimension_sum_all_spins (a b : Nat) (h : b ≤ a) :
    cgDimSum a b b = (a + 1) * (b + 1) := by
  have h1 := cgDimSum_closed (a - b) b
  have hd : (a - b) + b = a := by omega
  rw [hd] at h1
  exact h1

/-- Theorem 2: Universal SU(2) Clebsch-Gordan Casimir sum Σ d_j C_2(j) = d_1 d_2 (C_2(j1) + C_2(j2)) ∀ b ≤ a! -/
theorem su2_clebsch_gordan_casimir_sum_all_spins (a b : Nat) (h : b ≤ a) :
    cgCasSum a b b = (a + 1) * (b + 1) * (a * (a + 2) + b * (b + 2)) := by
  have hgen : ∀ d m : Nat,
      cgCasSum (d + b) b m = (m + 1) * (d + m + 1) * ((d + m) * (d + m + 2) + m * (m + 2)) := by
    intro d m
    induction m with
    | zero =>
      simp only [cgCasSum]
      have hsub : d + b - b = d := by omega
      rw [hsub]; grind
    | succ j ih =>
      simp only [cgCasSum]
      have hsub : d + b - b = d := by omega
      rw [hsub, ih]; grind
  have h1 := hgen (a - b) b
  have hd : (a - b) + b = a := by omega
  rw [hd] at h1
  grind

/-- Theorem 3: Exact fundamental (1/2⊗1/2 = 0⊕1) & adjoint (1⊗1 = 0⊕1⊕2) SU(2) Clebsch-Gordan checks! -/
theorem su2_fundamental_and_adjoint_cg_checks :
    cgDimSum 1 1 1 = 4 ∧ cgCasSum 1 1 1 = 24 ∧
    cgDimSum 2 2 2 = 9 ∧ cgCasSum 2 2 2 = 144 := by
  decide

end D4DiscreteDiscrete4DSU2ClebschGordanDimensionSumAllSpinsBridge
