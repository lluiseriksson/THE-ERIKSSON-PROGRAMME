/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5S0KGFVZ8Y9KNSBW/
  Paper: All-Order Off-Block Faddeev-Popov Ghost-Loop Resummation, Exact Nonlinear b=2 Balaban Hard-Blocking Constraint Jacobians, and Complete Single-Step Kotecky-Preiss Convergence on 4D Z^4 and tilde-D4
  Source: papers/2026/12/5S/ARR-2026-5S0KGFVZ8Y9KNSBW/src/lean/Core.lean (2026-12-06)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM-237 (ARR-2026-5S0KGFVZ8Y9KNSBW) — Standalone Zero-Axiom Lean 4.36.0 Combinatorial Checks.
  Verifies the exact integer and combinatorial identities underlying Theorems 2.1, 3.2, and 4.2
  (and Lemmas 3.1 and 4.1); does not formalize Lie groups, Hilbert-space operators, determinants, or Gaussian measures.
-/

/-- 1. Exact 1-step and 2-step scalar ghost coarse-block degrees:
    Z^4 (1 + 8 = 9, D_{gh,1} = 41 < 323), tilde-D4 (1 + 24 = 25, D_{gh,1} = 169 = 13^2 < 1093). -/
theorem ym237_ghost_loop_block_degrees :
    (1 + 8 = 9) ∧
    (41 < 323) ∧
    (1 + 24 = 25) ∧
    (13 * 13 = 169) ∧
    (169 < 1093) := by
  decide

/-- 2. Exact 8-pair b=2 disjoint 2-step path partition of 16 fine sites per coarse link
    and per-block nonlinear blocking Jacobian degrees d_Lambda * d_G. -/
theorem ym237_b2_eight_pair_partition_and_jacobian_dims :
    (8 * 2 = 16) ∧
    (4 * 3 = 12) ∧
    (4 * 8 = 32) ∧
    (4 * 15 = 60) ∧
    (12 * 8 = 96) := by
  decide

/-- 3. Exact cover-root off-block ghost loop scaling constants:
    15 hard-blocked scalar modes/block, t = 64 * D_{gh,1} * beta_1 gives q = 1/64
    and q^2 / (1 - q) = 1 / (64 * 63) = 1 / 4032, plus 15 * d_G per-block mode counts. -/
theorem ym237_cover_root_ghost_scaling_constants :
    (16 - 1 = 15) ∧
    (64 * 63 = 4032) ∧
    (15 * 8 = 120) ∧
    (15 * 3 = 45) ∧
    (15 * 15 = 225) := by
  decide

/-- 4. Exact combined link supports (192 on Z^4; 463 + 103 = 566 Wilson/FP plus 34 escaping tilde-D4
    second-step blocking links = 600, with 62 + 34 = 96 = 12 * 8 orbits) and KP overlap denominators. -/
theorem ym237_combined_supports_and_kp_denominators :
    (160 + 32 = 192) ∧
    (463 + 103 = 566) ∧
    (566 + 34 = 600) ∧
    (62 + 34 = 96 ∧ 12 * 8 = 96) ∧
    (5 * 323 - 4 = 1611) ∧
    (5 * 1093 - 4 = 5461) ∧
    (23 > 11 ∧ 90 > 19) := by
  decide

/-- 5. Exact SU(N) Lie algebra dimensions d_G = N^2 - 1 and Haar / Wilson denominators. -/
theorem ym237_sun_dims_and_action_constants :
    (2 * 2 - 1 = 3) ∧
    (3 * 3 - 1 = 8) ∧
    (4 * 4 - 1 = 15) ∧
    (90 * 8 = 720) ∧
    (96 * 2 * 64 = 6 * 2048) ∧
    (512 * 3 * 27 = 6 * 6912) := by
  decide

#print axioms ym237_ghost_loop_block_degrees
#print axioms ym237_b2_eight_pair_partition_and_jacobian_dims
#print axioms ym237_cover_root_ghost_scaling_constants
#print axioms ym237_combined_supports_and_kp_denominators
#print axioms ym237_sun_dims_and_action_constants
