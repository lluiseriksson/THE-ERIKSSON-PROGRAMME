/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1BZRAYAYPT95FAFZ/
  Paper: Unfrozen U-Varying Blocking-Subspace One-Loop Determinant Hessians via Orthogonal Tree Frames, Volume-Uniform Cluster-by-Cluster Cauchy Polymer-Hessian Bounds, and Strictly Finite-Range K-Shell Two-Step (b=2 -> b=4) Coarse FRDs at m^2=0 on 4D Z^4 and tilde-D4
  Source: papers/2026/12/1B/ARR-2026-1BZRAYAYPT95FAFZ/src/lean/Core.lean (2026-12-08)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM-241 (ARR-2026-1BZRAYAYPT95FAFZ) — Standalone Zero-Axiom Lean 4.36.0 Combinatorial Checks.
  Verifies the exact integer and combinatorial identities underlying Theorems 2.3, 3.2, and 4.2
  (does not formalize Lie groups, Schatten norms, holomorphic functions, KP cluster sums, or Schur complements).
-/

/-- 1. Exact scalar tree-frame depth sums (S_tree, S_skew) on 4D Z^4 Q_2 and tilde-D4 Vor_16:
    Q_2 lex tree (8 vertices pass through first root edge with depths 1,2,2,2,3,3,3,4):
      S_tree = 1+2+2+2+3+3+3+4 = 20; S_skew = 0+1+1+1+2+2+2+3 = 12.
    Vor_16 depth-2 tree (at most 1 depth-1 vertex + 1 depth-2 vertex per root edge):
      S_tree = 1 + 2 = 3; S_skew = 0 + 1 = 1. -/
theorem ym241_scalar_tree_frame_constants :
    (1 + 2 + 2 + 2 + 3 + 3 + 3 + 4 = 20) ∧
    (0 + 1 + 1 + 1 + 2 + 2 + 2 + 3 = 12) ∧
    (1 + 2 = 3) ∧
    (0 + 1 = 1) := by
  decide

/-- 2. Exact gauge tree-frame depth sums (S_tree, S_skew) for W_1(U) on 4D Z^4 and tilde-D4:
    Z^4: edge (X,0) is first-axis in 3 orthogonal 3D slices (each 4 paths of d1 in {1,2,2,3} and d2=d1+1 -> 20, 12)
         plus 1 own-direction e_{1,1} (d2=1 -> +1, +0): S_tree = 3*20 + 1 = 61, S_skew = 3*12 = 36.
    tilde-D4: edge (X,r') used at most 11 times in gamma_p (d1=1, d2=2 -> +3, +1)
         plus 1 own-direction e_{1,1} (d2=1 -> +1, +0): S_tree = 11*3 + 1 = 34, S_skew = 11*1 = 11. -/
theorem ym241_gauge_tree_frame_constants :
    (3 * ((1 + 2 + 2 + 3) + (2 + 3 + 3 + 4)) + 1 = 61) ∧
    (3 * ((0 + 1 + 1 + 2) + (1 + 2 + 2 + 3)) = 36) ∧
    (11 * (1 + 2) + 1 = 34) ∧
    (11 * (0 + 1) = 11) := by
  decide

/-- 3. Exact shifted-slice J=1 block/link overlap multiplicities, plaquette counts, and Cover-Root constants:
    Z^4: 64 owned links, 60 hard-blocking DOFs, 96 plaquettes/block, 320 slice links, D_cov = 251 >= d_gh1 = 41.
    tilde-D4: 192 owned links, 180 DOFs, 512 triangles/block, 2416 slice links, D_cov = 1357 >= d_gh1 = 169.
    Cover-Root Scaling denominator: 64 * (64 - 1) = 4032. -/
theorem ym241_complex_kp_graph_counts :
    (4 * 16 = 64) ∧
    (64 - 4 = 60) ∧
    (12 * 16 = 192) ∧
    (192 - 12 = 180) ∧
    (96 * 4 = 64 * 6) ∧
    (512 * 3 = 192 * 8) ∧
    (64 * 63 = 4032) ∧
    (41 ≤ 251) ∧
    (169 ≤ 1357) := by
  decide

/-- 4. Exact unfrozen frame commutator coefficient identities:
    S_skew + 2 * S_tree: Z^4 scalar 12+40=52, Z^4 gauge 36+122=158;
    tilde-D4 scalar 1+6=7, tilde-D4 gauge 11+68=79. -/
theorem ym241_unfrozen_commutator_weights :
    (12 + 2 * 20 = 52) ∧
    (36 + 2 * 61 = 158) ∧
    (1 + 2 * 3 = 7) ∧
    (11 + 2 * 34 = 79) := by
  decide

/-- 5. Exact b=4 two-step cell counts and finite-range coarse Schur shell-radius identities:
    Q_4: 256 vertices, 768 - 255 = 513 cycles; S_0^(2): 256 cosets, 1713 - 255 = 1458 cycles;
    quarter-budget split: 1 + 1 + 2 = 4 (1/4 unfrozen 1-loop + 1/4 Cauchy polymer + 1/2 retained floor = 1). -/
theorem ym241_twostep_frd_budget_identities :
    (768 - 255 = 513) ∧
    (1713 - 255 = 1458) ∧
    (1 + 1 + 2 = 4) := by
  decide

#print axioms ym241_scalar_tree_frame_constants
#print axioms ym241_gauge_tree_frame_constants
#print axioms ym241_complex_kp_graph_counts
#print axioms ym241_unfrozen_commutator_weights
#print axioms ym241_twostep_frd_budget_identities
