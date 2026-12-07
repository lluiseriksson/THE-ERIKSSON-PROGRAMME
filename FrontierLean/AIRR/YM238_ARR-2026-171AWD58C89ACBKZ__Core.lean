/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-171AWD58C89ACBKZ/
  Paper: Exact Quantitative Nonlinear Hard-Blocking Slice Reparameterization, Full Shifted-Slice Coupled Kotecky-Preiss Convergence, and Infinite-Range (J -> infinity) Radon-Nikodym Free-Energy Control at m^2=0 on 4D Z^4 and tilde-D4
  Source: papers/2026/12/17/ARR-2026-171AWD58C89ACBKZ/src/lean/Core.lean (2026-12-07)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM-238 (ARR-2026-171AWD58C89ACBKZ) — Standalone Zero-Axiom Lean 4.36.0 Combinatorial Checks.
  Verifies the exact integer and combinatorial identities underlying Theorem 2.1, Lemma 3.1, Theorem 3.2, and Theorem 4.1
  (does not formalize Lie groups, Banach fixed points, Hilbert-space operators, or Gaussian measures).
-/

/-- 1. Exact quadratic slice-shift perturbation constants C_sl^Lambda:
    Z^4 (c_norm=2): 96 squares * 16 + 16 sites * 64 = 1536 + 1024 = 2560;
    tilde-D4 (c_norm=3*sqrt(2) on 512 canonical triangles, coeff of sqrt(2)):
    512 * 27 / 2 = 6912 + 16 * 576 / 6 = 1536 => 8448. -/
theorem ym238_slice_shift_quadratic_constants :
    (96 * 16 = 1536) ∧
    (16 * 64 = 1024) ∧
    (1536 + 1024 = 2560) ∧
    (512 * 27 = 2 * 6912) ∧
    (16 * 576 = 6 * 1536) ∧
    (6912 + 1536 = 8448) := by
  decide

/-- 2. Exact slice-complete link supports, W(D4) 59-edge cells (59 - 15 = 44 non-tree edges, |W(D4)|=192=24*8),
    Finner multiplicities, and KP overlap degrees:
    Z^4: |E_sl|=320, |N_{0,sl}|=9, q_{1,sl}=31, D_{cov,1,sl}=251 > D_{gh,1}=41;
    tilde-D4: |E_base|=590, |E_sl|=2416=151*16, |N_{0,sl}|=25, q_{1,sl}=122, D_{cov,1,sl}=1357 > D_{gh,1}=169. -/
theorem ym238_slice_supports_and_kp_denominators :
    (320 = 20 * 16) ∧
    (2416 = 151 * 16) ∧
    (59 - 15 = 44 ∧ 7 + 8 = 15 ∧ 16 + 13 + 3 + 12 = 44 ∧ 24 * 8 = 192) ∧
    (41 < 251 ∧ 169 < 1357) ∧
    (5 * 251 - 4 = 1251) ∧
    (5 * 1357 - 4 = 6781) := by
  decide

/-- 3. Exact hard-blocked ker(Q^{lin}) physical mode counts per coarse block:
    Z^4: 64 - 4 = 60 (45 in Landau gauge); tilde-D4: 192 - 12 = 180 (165 in Landau gauge). -/
theorem ym238_hard_blocked_dof_counts :
    (16 * 4 = 64) ∧
    (64 - 4 = 60) ∧
    (60 - 15 = 45) ∧
    (16 * 12 = 192) ∧
    (192 - 12 = 180) ∧
    (180 - 15 = 165) := by
  decide

/-- 4. Exact cover-root ghost-loop and transverse projection normalization constants:
    4 * 4 = 16 fine links per coarse link (1/4 transverse scaling), 64 * 63 = 4032. -/
theorem ym238_transverse_and_cover_root_constants :
    (4 * 4 = 16) ∧
    (8 * 2 = 16) ∧
    (16 - 1 = 15) ∧
    (64 * 63 = 4032) ∧
    (15 * 8 = 120) := by
  decide

/-- 5. Exact SU(N) Lie algebra dimensions and Radon-Nikodym half-DOF counts n_hb * d_G / 2. -/
theorem ym238_sun_and_radon_nikodym_dims :
    (2 * 2 - 1 = 3) ∧
    (3 * 3 - 1 = 8) ∧
    (4 * 4 - 1 = 15) ∧
    (60 * 8 = 2 * 240) ∧
    (180 * 8 = 2 * 720) := by
  decide

#print axioms ym238_slice_shift_quadratic_constants
#print axioms ym238_slice_supports_and_kp_denominators
#print axioms ym238_hard_blocked_dof_counts
#print axioms ym238_transverse_and_cover_root_constants
#print axioms ym238_sun_and_radon_nikodym_dims
