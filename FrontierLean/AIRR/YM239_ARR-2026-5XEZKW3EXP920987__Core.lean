/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5XEZKW3EXP920987/
  Paper: Exact Second-Fundamental-Form Hessian Absorption for Constrained Balaban Minimizers (mu_Lag > 0), Coarse-Link Effective-Action Control, and Iterated Two-Step (b=2 -> b=4) Curved Non-Abelian Schur-Complement Positivity at m^2=0 on 4D Z^4 and tilde-D4
  Source: papers/2026/12/5X/ARR-2026-5XEZKW3EXP920987/src/lean/Core.lean (2026-12-07)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM-239 (ARR-2026-5XEZKW3EXP920987) — Standalone Zero-Axiom Lean 4.36.0 Combinatorial Checks.
  Verifies the exact integer and combinatorial identities underlying Theorem 2.1, Theorem 3.1, Lemma 4.1, and Theorem 4.2
  (does not formalize Lie groups, Hilbert-space operators, Schur complements, or Gaussian measures).
-/

/-- 1. Exact plaquette-per-link counts and a priori constrained-minimizer multiplier constants:
    Z^4: 96 squares * 4 links / 64 owned links = 6 plaquettes/link; 2 * c_norm(2) * 6 = 24;
    tilde-D4: 512 triangles * 3 links / 192 owned links = 8 triangles/link; 2 * 3 * 8 = 48 (coeff of sqrt(2)),
    and K_II coefficient 48 * 2 / 8 = 12 (on tilde-D4) and 24 / 8 = 3 (coeff of sqrt(2) on Z^4). -/
theorem ym239_second_fundamental_form_constants :
    (96 * 4 = 64 * 6) ∧
    (2 * 2 * 6 = 24) ∧
    (24 = 8 * 3) ∧
    (512 * 3 = 192 * 8) ∧
    (2 * 3 * 8 = 48) ∧
    (48 * 2 = 8 * 12) := by
  decide

/-- 2. Exact b=4 two-step hypercube Q_4 = {0,1,2,3}^4 counts on 4D Z^4:
    4^4 = 256 vertices, 4 * 3 * 4^3 = 768 internal edges, 256 - 1 = 255 tree edges,
    768 - 255 = 513 non-tree edges, and 16 * 16 = 256 fine links per b=4 coarse link. -/
theorem ym239_z4_b4_hypercube_counts :
    (4 * 4 * 4 * 4 = 256) ∧
    (4 * 3 * 64 = 768) ∧
    (16 * 15 + 15 = 255) ∧
    (768 - 255 = 513) ∧
    (187 + 119 + 29 + 41 + 25 + 33 + 19 + 13 + 17 + 8 + 4 + 6 + 5 + 2 + 1 + 3 + 1 = 513) := by
  decide

/-- 3. Exact b=4 two-step 256-vertex cell S_0^(2) = 2 S_0 + S_0 counts on 4D tilde-D4:
    16 * 16 = 256 cosets of D4/4D4, 16 * 15 + 15 = 255 edges in T_0^(2),
    1713 - 255 = 1458 non-tree edges, and |W(D4)| = 24 * 8 = 192. -/
theorem ym239_d4_b4_cell_counts :
    (16 * 16 = 256) ∧
    (16 * 15 + 15 = 255) ∧
    (1713 - 255 = 1458) ∧
    (24 * 8 = 192) ∧
    (298 + 224 + 208 + 113 + 21 + 117 + 39 + 100 + 37 + 37 + 33 + 81 + 27 + 18 + 27 + 51 + 21 + 3 + 3 = 1458) := by
  decide

/-- 4. Exact two-step orthogonal splitting V_2 = ker(Q_1^{lin}) (+) (Q_1^{lin})^* ker(Q_2^{lin})
    per-superblock DOF counts:
    Z^4: 16 * 60 + 60 = 1020 = 256 * 4 - 4;
    tilde-D4: 16 * 180 + 180 = 3060 = 256 * 12 - 12. -/
theorem ym239_two_step_orthogonal_splitting_dofs :
    (16 * 60 + 60 = 1020) ∧
    (256 * 4 - 4 = 1020) ∧
    (16 * 180 + 180 = 3060) ∧
    (256 * 12 - 12 = 3060) := by
  decide

/-- 5. Exact zero-expansion slice-complete KP denominators preserved under pair-local K_II(U):
    Z^4: |E_sl|=320, D_{cov,1,sl}=251, 5*251-4=1251;
    tilde-D4: |E_sl|=2416, D_{cov,1,sl}=1357, 5*1357-4=6781. -/
theorem ym239_zero_expansion_kp_denominators :
    (320 = 20 * 16) ∧
    (2416 = 151 * 16) ∧
    (5 * 251 - 4 = 1251) ∧
    (5 * 1357 - 4 = 6781) ∧
    (64 * 63 = 4032) := by
  decide

#print axioms ym239_second_fundamental_form_constants
#print axioms ym239_z4_b4_hypercube_counts
#print axioms ym239_d4_b4_cell_counts
#print axioms ym239_two_step_orthogonal_splitting_dofs
#print axioms ym239_zero_expansion_kp_denominators
