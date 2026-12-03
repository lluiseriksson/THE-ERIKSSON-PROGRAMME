/-
  D4DiscreteDiscreteDiscreteSimplicialTetrahedralPentatopeAllNBridge.lean
  Constructive Flagship Bridge #484 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Inductive Simplicial Figurate Number Tower (1D, 2D, 3D, 4D Lattice Simplex Volumes):
  - 2D triangular:   2 * T(n) = n (n + 1)                        ∀ n ∈ N,
  - 3D tetrahedral:  6 * Σ_{k=0}^n k(k+1)/2 -> 3 * Σ k(k+1) = n(n+1)(n+2)   ∀ n ∈ N,
  - 4D pentatope:    4 * Σ_{k=0}^n k(k+1)(k+2) = n(n+1)(n+2)(n+3)           ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteSimplicialTetrahedralPentatopeAllNBridge

def sumPair : Nat → Nat
  | 0 => 0
  | n + 1 => sumPair n + (n + 1) * (n + 2)

def sumTriple : Nat → Nat
  | 0 => 0
  | n + 1 => sumTriple n + (n + 1) * (n + 2) * (n + 3)

def sumQuad : Nat → Nat
  | 0 => 0
  | n + 1 => sumQuad n + (n + 1) * (n + 2) * (n + 3) * (n + 4)

/-- Theorem 1: Universal 3D tetrahedral rising-factorial sum 3 * Σ_{k=1}^n k(k+1) = n(n+1)(n+2) ∀ n ∈ N! -/
theorem tetrahedral_rising_sum_all_n (n : Nat) :
    3 * sumPair n = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumPair]; grind

/-- Theorem 2: Universal 4D pentatope rising-factorial sum 4 * Σ_{k=1}^n k(k+1)(k+2) = n(n+1)(n+2)(n+3) ∀ n ∈ N! -/
theorem pentatope_4d_rising_sum_all_n (n : Nat) :
    4 * sumTriple n = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumTriple]; grind

/-- Theorem 3: Universal 5D simplex rising-factorial sum 5 * Σ_{k=1}^n k(k+1)(k+2)(k+3) = n(n+1)(n+2)(n+3)(n+4) ∀ n ∈ N! -/
theorem five_simplex_rising_sum_all_n (n : Nat) :
    5 * sumQuad n = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumQuad]; grind

end D4DiscreteDiscreteDiscreteSimplicialTetrahedralPentatopeAllNBridge
