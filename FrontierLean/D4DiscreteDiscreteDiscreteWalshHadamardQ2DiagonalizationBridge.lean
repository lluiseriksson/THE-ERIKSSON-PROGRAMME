/-
  D4DiscreteDiscreteDiscreteWalshHadamardQ2DiagonalizationBridge.lean
  Constructive Flagship Bridge #468 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4x4 Walsh-Hadamard Matrix H_4 = H_2 ⊗ H_2 & Spectral Diagonalization of 2D Hypercube Q_2:
  - Exact orthogonal involution scaling: H_4^T = H_4 and H_4^2 = 4 I_4,
  - Exact diagonalization of the 2-cube Laplacian L(Q_2) = [[2,-1,-1,0],[-1,2,0,-1],[-1,0,2,-1],[0,-1,-1,2]]:
      H_4 * L(Q_2) * H_4 = 4 * diag(0, 2, 2, 4),
    proving exact eigenvalues {0, 2, 2, 4}, spectral gap λ_1 = 2, and Tr(L) = 8, Tr(L^2) = 24!
-/

namespace D4DiscreteDiscreteDiscreteWalshHadamardQ2DiagonalizationBridge

abbrev M4 := Fin 4 → Fin 4 → Int

def mul4 (A B : M4) : M4 := fun r c =>
  A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c

def matEq (A B : M4) : Bool :=
  (List.finRange 4).all fun r => (List.finRange 4).all fun c => decide (A r c = B r c)

def H4 : M4 := fun r c =>
  match r.val, c.val with
  | 0, _ => 1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => 1  | 2, 2 => -1 | 2, 3 => -1
  | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1
  | _, _ => 0

def LQ2 : M4 := fun r c =>
  match r.val, c.val with
  | 0, 0 => 2 | 0, 1 => -1 | 0, 2 => -1
  | 1, 0 => -1 | 1, 1 => 2 | 1, 3 => -1
  | 2, 0 => -1 | 2, 2 => 2 | 2, 3 => -1
  | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 2
  | _, _ => 0

def fourI4 : M4 := fun r c => if r = c then 4 else 0

def diag4Spec : M4 := fun r c =>
  if r = c then (match r.val with | 0 => 0 | 1 => 8 | 2 => 8 | 3 => 16 | _ => 0) else 0

/-- Theorem 1: Exact Walsh-Hadamard symmetry H_4^T = H_4 and orthogonal scaling H_4^2 = 4 I_4 (0 axioms)! -/
theorem walsh_hadamard_h4_symmetric_and_involution :
    matEq H4 (fun r c => H4 c r) = true ∧
    matEq (mul4 H4 H4) fourI4 = true := by
  decide

/-- Theorem 2: Exact spectral diagonalization H_4 * L(Q_2) * H_4 = 4 * diag(0, 2, 2, 4) (0 axioms)! -/
theorem walsh_hadamard_diagonalizes_q2_laplacian :
    matEq (mul4 (mul4 H4 LQ2) H4) diag4Spec = true := by
  decide

/-- Theorem 3: Exact Q_2 Laplacian spectral trace moments Tr(L) = 8 and Tr(L^2) = 24 = 0 + 4 + 4 + 16 (0 axioms)! -/
theorem q2_laplacian_spectral_trace_moments :
    (LQ2 0 0 + LQ2 1 1 + LQ2 2 2 + LQ2 3 3 = 8) ∧
    (mul4 LQ2 LQ2 0 0 + mul4 LQ2 LQ2 1 1 + mul4 LQ2 LQ2 2 2 + mul4 LQ2 LQ2 3 3 = 24) := by
  decide

end D4DiscreteDiscreteDiscreteWalshHadamardQ2DiagonalizationBridge
