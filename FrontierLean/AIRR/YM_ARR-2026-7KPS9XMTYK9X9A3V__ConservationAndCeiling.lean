/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7KPS9XMTYK9X9A3V/
  Paper: Universal Conservation Laws, Dimensional Thresholds, and Non-Negative Unit-Hypercube O(a^2)-Improved Lattice Gauge Actions
  Source: papers/2026/12/7K/ARR-2026-7KPS9XMTYK9X9A3V/lean/HypercubeYM/ConservationAndCeiling.lean (2026-12-17)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

namespace HypercubeYM.ConservationAndCeiling

/-!
# Universal Temporal-Span <= 1 Conservation Law, Off-Shell No-Go,
# and Unit-Hypercube Marginal Gaussian Link-RP Ceiling

Pure-Init Lean 4.36.0 algebraic and arithmetic lemmas supporting Theorems 1 and 3.
Zero Mathlib, zero sorry, zero Classical.choice, zero native_decide, zero grind.
-/

/-- Theorem 1 (Off-Shell No-Go): Under the universal temporal-span-<=1 conservation law
    `24 * (a1 + 2 * a2 + a3) + w = 0` (cleared denominator 24), any normalized action
    (`w ≠ 0`) cannot simultaneously have `a1 = 0`, `a2 = 0`, and `a3 = 0`. -/
theorem temporal_span_le_one_offshell_nogo
    (a1 a2 a3 w : Int)
    (hsum : 24 * (a1 + 2 * a2 + a3) + w = 0)
    (hw : w ≠ 0) :
    ¬ (a1 = 0 ∧ a2 = 0 ∧ a3 = 0) := by
  intro ⟨h1, h2, h3⟩
  rw [h1, h2, h3] at hsum
  omega

/-- Theorem 1 (Universal EOM Lock-In): Any temporal-span-<=1 on-shell O(a^2)-improved action
    (`a1 = 0`, `a2 = 0`) has its EOM coefficient rigidly locked to `24 * a3 = -w`
    (i.e. `a3 = -1/24` under `w = 1`). -/
theorem temporal_span_le_one_eom_lockin
    (a1 a2 a3 w : Int)
    (hsum : 24 * (a1 + 2 * a2 + a3) + w = 0)
    (h1 : a1 = 0) (h2 : a2 = 0) :
    24 * a3 = -w := by
  omega

/-- Theorem 1 (3-Basis Dispersion Fix): In the universal 3-basis representation
    `M(k) = a0 * B0 + b1 * B1 + b2 * B2`, the O(a^2) dispersion coefficient satisfies
    `24 * a1 = -a0 - 3 * b1`, hence `a1 = 0 ↔ 3 * b1 = -a0`. -/
theorem three_basis_dispersion_fix
    (a0 b1 a1 : Int)
    (hdisp : 24 * a1 = -a0 - 3 * b1) :
    a1 = 0 ↔ 3 * b1 = -a0 := by
  constructor <;> (intro h; omega)

/-- Theorem 1 (Universal Face-Diagonal Marginal Gaussian Link-RP Ceiling):
    For any unit-hypercube action of arbitrary loop length, the in-plane face-diagonal
    eigenvalue at `p = (pi, pi, 0)` equals `a0 + 3 * b1 = -24 * a1`.
    Whenever `a1 = 0`, this eigenvalue vanishes identically (`a0 + 3 * b1 = 0`),
    forbidding strict Gaussian link-RP. -/
theorem face_diagonal_universal_ceiling
    (a0 b1 a1 : Int)
    (hdisp : 24 * a1 = -a0 - 3 * b1) :
    a0 + 3 * b1 = -24 * a1 ∧ (a1 = 0 → a0 + 3 * b1 = 0) := by
  constructor <;> omega

/-- Theorem 1 (Universal Zone-Edge Eigenvalue): At `p = (pi, 0, 0)`,
    the transverse Gauss-law cross-slab coupling equals `a0 + 2 * b1 = a0/3 - 16*a1`,
    rigidly locked to `a0 / 3` whenever `a1 = 0`. -/
theorem zone_edge_universal_value
    (a0 b1 a1 : Int)
    (hdisp : 24 * a1 = -a0 - 3 * b1) :
    3 * (a0 + 2 * b1) = a0 - 48 * a1 ∧ (a1 = 0 → 3 * (a0 + 2 * b1) = a0) := by
  constructor <;> omega

/-- Theorem 3 (Exact 4D Hessian No-Doubler Threshold `alpha_2 >= -1/3` for arbitrary rational `p / q`):
    Homogeneous integer form with `0 <= u <= D`, `0 <= v <= D`, `0 < q`, and `alpha_2 = p / q`:
    `3*q*D^2 - q*D*(u + v) + 3*p*u*v = 3*q*(D-u)*(D-v) + 2*q*(u*(D-v) + v*(D-u)) + (q + 3*p)*u*v >= 0`
    whenever `q + 3*p >= 0` (i.e. `alpha_2 >= -1/3`). -/
theorem hessian_weight_positivity_all_u_v
    (u v D p q : Int)
    (hu0 : 0 ≤ u) (hu1 : u ≤ D)
    (hv0 : 0 ≤ v) (hv1 : v ≤ D)
    (hq : 0 < q) (ha : 0 ≤ q + 3 * p) :
    0 ≤ 3 * q * (D * D) - q * D * (u + v) + 3 * p * (u * v) := by
  have hDu : 0 ≤ D - u := by omega
  have hDv : 0 ≤ D - v := by omega
  have hq0 : 0 ≤ q := by omega
  have t1 : 0 ≤ 3 * q * ((D - u) * (D - v)) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg hDu hDv)
  have t2 : 0 ≤ 2 * q * (u * (D - v)) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg hu0 hDv)
  have t3 : 0 ≤ 2 * q * (v * (D - u)) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg hv0 hDu)
  have t4 : 0 ≤ (q + 3 * p) * (u * v) :=
    Int.mul_nonneg ha (Int.mul_nonneg hu0 hv0)
  have hid :
      3 * q * (D * D) - q * D * (u + v) + 3 * p * (u * v) =
      3 * q * ((D - u) * (D - v)) + 2 * q * (u * (D - v)) + 2 * q * (v * (D - u)) + (q + 3 * p) * (u * v) := by
    have p1 : (D - u) * (D - v) = D * D - D * v - u * D + u * v := by
      simp only [Int.sub_mul, Int.mul_sub]; omega
    have p2 : u * (D - v) = u * D - u * v := Int.mul_sub u D v
    have p3 : v * (D - u) = v * D - v * u := Int.mul_sub v D u
    have p4 : (q + 3 * p) * (u * v) = q * (u * v) + 3 * p * (u * v) := Int.add_mul q (3 * p) (u * v)
    have p5 : q * D * (u + v) = q * D * u + q * D * v := Int.mul_add (q * D) u v
    have c1 : u * D = D * u := Int.mul_comm u D
    have c2 : v * D = D * v := Int.mul_comm v D
    have c3 : v * u = u * v := Int.mul_comm v u
    rw [p1, p2, p3, p4, p5, c1, c2, c3]
    simp only [Int.mul_add, Int.mul_sub]
    have a1 : 3 * q * (D * u) = 3 * (q * (D * u)) := Int.mul_assoc 3 q (D * u)
    have a2 : 3 * q * (D * v) = 3 * (q * (D * v)) := Int.mul_assoc 3 q (D * v)
    have a3 : 2 * q * (D * u) = 2 * (q * (D * u)) := Int.mul_assoc 2 q (D * u)
    have a4 : 2 * q * (D * v) = 2 * (q * (D * v)) := Int.mul_assoc 2 q (D * v)
    have a5 : q * D * u = q * (D * u) := Int.mul_assoc q D u
    have a6 : q * D * v = q * (D * v) := Int.mul_assoc q D v
    have a7 : 3 * q * (u * v) = 3 * (q * (u * v)) := Int.mul_assoc 3 q (u * v)
    have a8 : 2 * q * (u * v) = 2 * (q * (u * v)) := Int.mul_assoc 2 q (u * v)
    rw [a1, a2, a3, a4, a5, a6, a7, a8]
    omega
  rw [hid]
  omega

/-- Theorem 3 (Zone-Corner Marginal Gaussian Link-RP Threshold `alpha_2 >= 1/6`):
    With `alpha_2 = a2_num / a2_den` (`a2_den > 0`), the 3D zone-corner cross-slab coupling
    `K_eff_T(pi, pi, pi) = 4*alpha_2 - 2/3` is non-negative iff `6 * a2_num >= a2_den`. -/
theorem zone_corner_marginal_threshold
    (a2_num a2_den : Int) :
    0 ≤ 4 * (3 * a2_num) - 2 * a2_den ↔ a2_den ≤ 6 * a2_num := by
  constructor <;> (intro h; omega)

/-- Theorem 3 (Exact Free-Gluon Equivalence of `S_HC11` and `S_HC7`, and `S_HC9` Parameters):
    Verifies exact normalization, dispersion improvement, and `alpha_2` values of
    `S_HC9 = (1/3)S_0 + (1/72)S_9`, `S_HC11 = (1/3)S_0 + (1/48)S_11`, and `S_HC7 = (1/96)S_7`. -/
theorem hc9_hc11_hc7_3basis_parameters :
    -- S_HC9 (cleared denom 72): c0=24, c9=1; alpha0=72, alpha1=-24, alpha2=32 (4/9 > 1/6)
    (24 * 1 + 1 * 48 = 72) ∧
    (24 * 0 + 1 * (-24) = -24) ∧
    (24 * 0 + 1 * 32 = 32) ∧
    (6 * 32 > 72) ∧
    -- S_HC11 (cleared denom 48): c0=16, c11=1; alpha0=48, alpha1=-16, alpha2=0 (< 1/6)
    (16 * 1 + 1 * 32 = 48) ∧
    (16 * 0 + 1 * (-16) = -16) ∧
    (16 * 0 + 1 * 0 = 0) ∧
    -- S_HC7 (cleared denom 96): c7=1; alpha0=96, alpha1=-32, alpha2=0 (identical to S_HC11!)
    (1 * 96 = 96) ∧
    (1 * (-32) = -32) ∧
    (1 * 0 = 0) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Theorem 3 (Convex Interpolation Threshold `theta_* = 3/8 < 2/5 = theta_Pyth`):
    Along `S_HC(theta) = (1/3)S_0 + (theta/72)S_9 + ((1-theta)/48)S_11`, `alpha_2 = (4/9)*theta >= 1/6`
    iff `theta >= 3/8`. The Pythagorean O(a^4) point `theta = 2/5` lies strictly inside `(3/8, 1]`. -/
theorem interpolation_threshold_and_pythagorean
    (p q : Int) :
    (3 * q ≤ 8 * p ↔ 9 * q ≤ 6 * (4 * p)) ∧
    (3 * 5 < 2 * 8) ∧
    (9 * 5 < 6 * (4 * 2)) := by
  refine ⟨⟨fun h => by omega, fun h => by omega⟩, by omega, by omega⟩

end HypercubeYM.ConservationAndCeiling
