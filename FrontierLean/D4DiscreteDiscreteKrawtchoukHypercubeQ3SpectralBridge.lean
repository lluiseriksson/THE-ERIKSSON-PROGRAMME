/-
  D4DiscreteDiscreteKrawtchoukHypercubeQ3SpectralBridge.lean
  Constructive Flagship Bridge #323 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 3-Cube Q_3 Krawtchouk Orthogonal Polynomial Matrix (Complementary to YM-170 Q_4!):
    K = [[1,  1,  1,  1],
         [3,  1, -1, -3],
         [3, -1, -1,  3],
         [1, -1,  1, -1]]
  - Exact orthogonality Σ_{x=0}^3 C(3, x) K_{i,x} K_{j,x} = 8 C(3, i) δ_{ij},
  - Exact involution K^2 = 8 I_4,
  - Exact Q_3 Hamming-distance Laplacian eigen-equation (L_{Q_3} K_j = 2 j K_j, j = 0, 1, 2, 3)!
-/

namespace D4DiscreteDiscreteKrawtchoukHypercubeQ3SpectralBridge

def K (i x : Fin 4) : Int :=
  match i.val, x.val with
  | 0, _ => 1
  | 1, 0 => 3 | 1, 1 => 1 | 1, 2 => -1 | 1, 3 => -3
  | 2, 0 => 3 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 3
  | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => 1 | 3, 3 => -1
  | _, _ => 0

def binom3 (x : Fin 4) : Int :=
  match x.val with
  | 0 => 1 | 1 => 3 | 2 => 3 | 3 => 1 | _ => 0

/-- Theorem 1: Exact weighted Krawtchouk orthogonality on Q_3:
    Σ_{x=0}^3 C(3, x) K_{i,x} K_{j,x} = 8 C(3, i) δ_{ij} across ALL 16 pairs (i, j) (0 axioms)! -/
theorem q3_krawtchouk_orthogonality_all16 :
    ∀ i j : Fin 4,
      (binom3 0 * K i 0 * K j 0 + binom3 1 * K i 1 * K j 1 +
       binom3 2 * K i 2 * K j 2 + binom3 3 * K i 3 * K j 3) =
      (if i = j then 8 * binom3 i else 0) := by
  decide

/-- Theorem 2: Exact Krawtchouk Fourier involution K^2 = 8 I_4 across all 16 entries (0 axioms)! -/
theorem q3_krawtchouk_involution_eight_id :
    ∀ i j : Fin 4,
      (K i 0 * K 0 j + K i 1 * K 1 j + K i 2 * K 2 j + K i 3 * K 3 j) =
      (if i = j then 8 else 0) := by
  decide

/-- Theorem 3: Exact Q_3 Laplacian radial eigenvalue equation:
    3 K_{j,x} - (3-x) K_{j,x+1} - x K_{j,x-1} = 2 j K_{j,x} for ALL j, x ∈ {0,1,2,3} (0 axioms)! -/
theorem q3_krawtchouk_laplacian_eigenvalues :
    ∀ j : Fin 4,
      (3 * K j 0 - 3 * K j 1 = 2 * (j.val : Int) * K j 0) ∧
      (3 * K j 1 - 2 * K j 2 - 1 * K j 0 = 2 * (j.val : Int) * K j 1) ∧
      (3 * K j 2 - 1 * K j 3 - 2 * K j 1 = 2 * (j.val : Int) * K j 2) ∧
      (3 * K j 3 - 3 * K j 2 = 2 * (j.val : Int) * K j 3) := by
  decide

end D4DiscreteDiscreteKrawtchoukHypercubeQ3SpectralBridge
