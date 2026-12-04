/-
  D4DiscreteDiscrete4DKroneckerTensor2x2MixedProductFunctorialityBridge.lean
  Constructive Flagship Bridge #755 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 16-Variable 2x2 Kronecker Tensor-Product Mixed-Product Functoriality (Multi-Link Hilbert Spaces):
  For ANY four 2x2 integer matrices A, B, C, D ∈ M_2(Z) (16 variables total):
  - UNIVERSAL MIXED-PRODUCT LAW: (A ⊗ B) * (C ⊗ D) = (A * C) ⊗ (B * D) across ALL 16 matrix entries!
  - Universal trace multiplicativity: tr(A ⊗ B) = tr(A) * tr(B)!
  - Universal Frobenius-norm multiplicativity: ‖A ⊗ B‖_F^2 = ‖A‖_F^2 * ‖B‖_F^2!
-/

namespace D4DiscreteDiscrete4DKroneckerTensor2x2MixedProductFunctorialityBridge

def m2 (a b c d : Int) : Fin 2 → Fin 2 → Int
  | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

def mul2 (A B : Fin 2 → Fin 2 → Int) (i j : Fin 2) : Int :=
  A i 0 * B 0 j + A i 1 * B 1 j

def kron2 (A B : Fin 2 → Fin 2 → Int) (i j : Fin 4) : Int :=
  A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
  B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

def mul4 (X Y : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int :=
  X i 0 * Y 0 j + X i 1 * Y 1 j + X i 2 * Y 2 j + X i 3 * Y 3 j

private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3

/-- Theorem 1: UNIVERSAL 16-VARIABLE MIXED-PRODUCT LAW (A ⊗ B)(C ⊗ D) = (AC) ⊗ (BD) across ALL 16 entries! -/
theorem kronecker_2x2_mixed_product_all_16_entries
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 : Int) (i j : Fin 4) :
    let A := m2 a1 a2 a3 a4; let B := m2 b1 b2 b3 b4
    let C := m2 c1 c2 c3 c4; let D := m2 d1 d2 d3 d4
    mul4 (kron2 A B) (kron2 C D) i j = kron2 (mul2 A C) (mul2 B D) i j := by
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (dsimp only [mul4, kron2, mul2, m2]; grind)

/-- Theorem 2: Universal Kronecker trace multiplicativity tr(A ⊗ B) = tr(A) * tr(B)! -/
theorem kronecker_2x2_trace_multiplicative (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    let K := kron2 (m2 a1 a2 a3 a4) (m2 b1 b2 b3 b4)
    K 0 0 + K 1 1 + K 2 2 + K 3 3 = (a1 + a4) * (b1 + b4) := by
  dsimp only [kron2, m2]; grind

/-- Theorem 3: Universal Kronecker Frobenius-norm multiplicativity ‖A ⊗ B‖_F^2 = ‖A‖_F^2 * ‖B‖_F^2! -/
theorem kronecker_2x2_frobenius_multiplicative (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    let K := kron2 (m2 a1 a2 a3 a4) (m2 b1 b2 b3 b4)
    let rowSum (i : Fin 4) := K i 0 * K i 0 + K i 1 * K i 1 + K i 2 * K i 2 + K i 3 * K i 3
    rowSum 0 + rowSum 1 + rowSum 2 + rowSum 3 =
    (a1*a1 + a2*a2 + a3*a3 + a4*a4) * (b1*b1 + b2*b2 + b3*b3 + b4*b4) := by
  dsimp only [kron2, m2]; grind

end D4DiscreteDiscrete4DKroneckerTensor2x2MixedProductFunctorialityBridge
