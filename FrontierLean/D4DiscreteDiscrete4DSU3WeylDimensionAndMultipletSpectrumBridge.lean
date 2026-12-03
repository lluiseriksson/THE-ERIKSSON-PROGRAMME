/-
  D4DiscreteDiscrete4DSU3WeylDimensionAndMultipletSpectrumBridge.lean
  Constructive Flagship Bridge #529 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal SU(3) Irreducible Representation (p, q) Weyl Dimension & Casimir Spectrum:
  For ANY Dynkin labels (p, q) ∈ N × N:
  - Exact Weyl dimension: 2 * dim(p, q) = (p + 1)(q + 1)(p + q + 2) — ALWAYS EVEN ∀ (p, q) ∈ N × N!
  - Exact charge-conjugation symmetry: dim(p, q) = dim(q, p) and Casimir 3 C_2(p, q) = p^2 + q^2 + pq + 3p + 3q!
  - Exact QCD multiplet dimensions:
      (0,0) -> 1,  (1,0) -> 3,  (0,1) -> 3,  (2,0) -> 6,  (1,1) -> 8 (gluon adjoint),
      (3,0) -> 10, (2,1) -> 15, (2,2) -> 27 (2-gluon symmetric multiplet), (3,3) -> 64!
-/

namespace D4DiscreteDiscrete4DSU3WeylDimensionAndMultipletSpectrumBridge

def twoDimSU3 (p q : Nat) : Nat := (p + 1) * (q + 1) * (p + q + 2)
def dimSU3 (p q : Nat) : Nat := twoDimSU3 p q / 2
def threeCasimirSU3 (p q : Nat) : Nat := p * p + q * q + p * q + 3 * p + 3 * q

/-- Theorem 1: Universal evenness of (p+1)(q+1)(p+q+2) & conjugation symmetry dim(p,q) = dim(q,p) ∀ p, q! -/
theorem su3_weyl_dim_even_and_conjugate_symmetric (p q : Nat) :
    twoDimSU3 p q % 2 = 0 ∧
    2 * dimSU3 p q = twoDimSU3 p q ∧
    dimSU3 p q = dimSU3 q p ∧
    threeCasimirSU3 p q = threeCasimirSU3 q p := by
  have heven : twoDimSU3 p q % 2 = 0 := by
    have h2 : ∃ t : Nat, twoDimSU3 p q = 2 * t := by
      simp only [twoDimSU3]
      rcases (by omega : p = 2 * (p / 2) ∨ p = 2 * (p / 2) + 1) with hp | hp <;>
      rcases (by omega : q = 2 * (q / 2) ∨ q = 2 * (q / 2) + 1) with hq | hq
      · refine ⟨(2 * (p / 2) + 1) * (2 * (q / 2) + 1) * (p / 2 + q / 2 + 1), ?_⟩
        rw [hp, hq]; grind
      · refine ⟨(2 * (p / 2) + 1) * (q / 2 + 1) * (2 * (p / 2) + 2 * (q / 2) + 3), ?_⟩
        rw [hp, hq]; grind
      · refine ⟨(p / 2 + 1) * (2 * (q / 2) + 1) * (2 * (p / 2) + 2 * (q / 2) + 3), ?_⟩
        rw [hp, hq]; grind
      · refine ⟨(p / 2 + 1) * (2 * (q / 2) + 2) * (2 * (p / 2) + 2 * (q / 2) + 4), ?_⟩
        rw [hp, hq]; grind
    rcases h2 with ⟨t, ht⟩
    omega
  have hsym : twoDimSU3 p q = twoDimSU3 q p := by simp only [twoDimSU3]; grind
  refine ⟨heven, ?_, ?_, ?_⟩
  · simp only [dimSU3]; omega
  · simp only [dimSU3, hsym]
  · simp only [threeCasimirSU3]; grind

/-- Theorem 2: Exact QCD & pure-glue SU(3) multiplet dimensions & Casimirs (1, 3, 6, 8, 10, 15, 27, 64)! -/
theorem su3_qcd_multiplet_dimensions_and_casimirs :
    dimSU3 0 0 = 1 ∧ dimSU3 1 0 = 3 ∧ dimSU3 2 0 = 6 ∧
    dimSU3 1 1 = 8 ∧ dimSU3 3 0 = 10 ∧ dimSU3 2 1 = 15 ∧
    dimSU3 2 2 = 27 ∧ dimSU3 3 3 = 64 ∧
    threeCasimirSU3 1 0 = 4 ∧ threeCasimirSU3 1 1 = 9 ∧ threeCasimirSU3 2 2 = 24 := by
  decide

/-- Theorem 3: Exact SU(3) 2-gluon 8 ⊗ 8 = 1 ⊕ 8 ⊕ 8 ⊕ 10 ⊕ 10* ⊕ 27 dimension & Casimir sum rules! -/
theorem su3_two_gluon_8x8_decomposition_and_casimir_sum :
    dimSU3 1 1 * dimSU3 1 1 =
      dimSU3 0 0 + dimSU3 1 1 + dimSU3 1 1 + dimSU3 3 0 + dimSU3 0 3 + dimSU3 2 2 ∧
    dimSU3 0 0 * threeCasimirSU3 0 0 +
      2 * dimSU3 1 1 * threeCasimirSU3 1 1 +
      2 * dimSU3 3 0 * threeCasimirSU3 3 0 +
      dimSU3 2 2 * threeCasimirSU3 2 2 =
      2 * dimSU3 1 1 * dimSU3 1 1 * threeCasimirSU3 1 1 := by
  decide

end D4DiscreteDiscrete4DSU3WeylDimensionAndMultipletSpectrumBridge
