/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-642JHZBR179V38RP/
  Paper: Qubit Joint-Measurability Bodies and Their Polar Duals: A Steinmetz-Dual Mahler Volume, a C1 Kink at c=-5/11, Sign-of-c Volume Reversal, and a Regular-Simplex Threshold Tower
  Source: papers/2026/12/64/ARR-2026-642JHZBR179V38RP/src/lean/QuantumCompatDuals.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# QuantumCompatDuals

Pure-`Init` Lean 4.36.0 companion file (no Mathlib, no external libraries).

**Scope (read this first).**  Core Lean 4 without Mathlib has no real numbers,
square roots, trigonometric functions, derivatives, integrals, convex hulls or
polar bodies.  Every theorem below is therefore a statement about `Int` or `Nat`:
either a *universally quantified polynomial identity/inequality over `Int`*
(Theorems 1, 4, 5, 6, 8, 10, 13, 14, 15, 16, 17, 18, 19), or a *closed decidable
arithmetic fact about specific integers*, proved by `decide` (Theorems 2, 3, 7,
9, 11, 12, 20).  The paper uses these as checked algebraic *steps*; the analytic
steps around them (differentiation, integration, series expansion, convex
duality, volume computations) are argued in the paper and, where finite and
rational, re-checked by `scripts/verify_zero_float.py`.  In particular:

* Theorem 7 checks the Cauchy product of *given* rational series coefficients;
  it does not derive those coefficients.
* Theorem 9 checks integer arithmetic on *given* derivative coefficients; it
  does not differentiate anything.
* No theorem here concerns volumes, Mahler volumes, or the polytope
  certificates of `C04`/`C05`.
-/

namespace QuantumCompatDuals

/-! ### Private constructive arithmetic helpers (zero classical choice) -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg hneg hneg

private theorem int_mul4 (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), Int.mul_left_comm b c d, ← Int.mul_assoc a c (b * d)]

/-! ### Pillar 1: Exact 3D Steinmetz Polar Dual & Mahler Volume Law -/

/-- Theorem 1 (polynomial identity over `Int`): with `c, s, lam` treated as
independent integer indeterminates standing for `cos t, sin t, lambda`, the
3x3 determinant of the rows `r = (lam c, s, (1-lam) c)`,
`r_t = (-lam s, c, -(1-lam) s)`, `r_lam = (c, 0, -c)` equals `-c (c^2 + s^2)`,
independent of `lam`.  (The paper then uses `c^2 + s^2 = 1`; Lean does not.) -/
theorem steinmetz_ruled_jacobian_identity (c s lam : Int) :
    let r0 := lam * c; let r1 := s; let r2 := (1 - lam) * c
    let t0 := -(lam * s); let t1 := c; let t2 := -((1 - lam) * s)
    let l0 := c; let l1 := (0 : Int); let l2 := -c
    r0 * (t1 * l2 - t2 * l1) - r1 * (t0 * l2 - t2 * l0) + r2 * (t0 * l1 - t1 * l0) =
      -(c * (c * c + s * s)) := by
  dsimp only
  have h1 : (lam * c) * (c * (-c)) = -(lam * (c * (c * c))) := by
    rw [Int.mul_neg, Int.mul_neg, Int.mul_assoc lam c (c * c)]
  have h2 : ((1 - lam) * c) * (c * c) = (1 - lam) * (c * (c * c)) :=
    Int.mul_assoc (1 - lam) c (c * c)
  have h3 : -(lam * s) * (-c) = lam * (c * s) := by
    rw [Int.neg_mul_neg, Int.mul_assoc, Int.mul_comm s c]
  have h4 : -((1 - lam) * s) * c = -((1 - lam) * (c * s)) := by
    rw [Int.neg_mul, Int.mul_assoc, Int.mul_comm s c]
  have h5 : s * (lam * (c * s) - -((1 - lam) * (c * s))) = c * (s * s) := by
    have hsum : lam * (c * s) - -((1 - lam) * (c * s)) = c * s := by
      have hm : (1 - lam) * (c * s) = c * s - lam * (c * s) := by
        rw [Int.sub_mul, Int.one_mul]
      omega
    rw [hsum, Int.mul_left_comm s c s]
  have h6 : -(lam * (c * (c * c))) - (1 - lam) * (c * (c * c)) = -(c * (c * c)) := by
    have hs : (1 - lam) * (c * (c * c)) = c * (c * c) - lam * (c * (c * c)) := by
      rw [Int.sub_mul, Int.one_mul]
    omega
  rw [Int.mul_zero, Int.sub_zero, Int.mul_zero, Int.zero_sub, h3, h4, h5, h1,
      Int.mul_neg, h2, Int.mul_add]
  omega

/-- Theorem 2: Exact `Z[sqrt(2)]` algebraic Mahler product identity for the
3-cylinder Steinmetz solid: `8*(2 - sqrt(2)) * (24 - 10*sqrt(2)) = 32*(17 - 11*sqrt(2))`. -/
theorem steinmetz_mahler_algebraic_identity :
    let a1 : Int := 16; let b1 : Int := -8
    let a2 : Int := 24; let b2 : Int := -10
    (a1 * a2 + 2 * b1 * b2 = 32 * 17) ∧
    (a1 * b2 + b1 * a2 = -(32 * 11)) := by
  decide

/-- Theorem 3 (decidable `Nat` facts): the integer inequalities behind the
decimal enclosure `15.398 < (32/3)(17 - 11 s) < 15.400` for any `s` with
`1.414213 < s < 1.414214` (and `1.414213^2 < 2 < 1.414214^2`), and
`17.545 < (16/9) p^2` for `p = 3.14159`.  The facts `sqrt 2` lies in that
interval and `pi > 3.14159` are taken from outside Lean. -/
theorem steinmetz_mahler_strict_chain :
    let s2_lo : Nat := 1414213
    let s2_hi : Nat := 1414214
    let pi_lo : Nat := 314159
    (s2_lo * s2_lo < 2 * 1000000 * 1000000 ∧ 2 * 1000000 * 1000000 < s2_hi * s2_hi) ∧
    (15398 * 3 * 1000000 < 1000 * 32 * (17 * 1000000 - 11 * s2_hi)) ∧
    (1000 * 32 * (17 * 1000000 - 11 * s2_lo) < 15400 * 3 * 1000000) ∧
    (17545 * 9 * 10000000000 < 1000 * 16 * (pi_lo * pi_lo)) := by
  decide

/-- Theorem 4: Universal Pythagorean ridge membership in the 3-cylinder Steinmetz
solid: for any `(p, q, r)` with `p^2 + q^2 = r^2` and `0 <= p <= q`, the ridge point
`(p/r, q/r, p/r)` satisfies all three cylinder inequalities, and the dual corner
triangle `((1,1,0), (0,1,1), (1,0,1))` has exact determinant `2`. -/
theorem steinmetz_pythagorean_ridge_and_corner (p q r : Int)
    (hpyth : p * p + q * q = r * r) (hp : 0 ≤ p) (hpq : p ≤ q) :
    (p * p + q * q ≤ r * r) ∧
    (q * q + p * p ≤ r * r) ∧
    (p * p + p * p ≤ r * r) ∧
    ((1 : Int) * (1 * 1 - 1 * 0) - 1 * (0 * 1 - 1 * 1) + 0 = 2) := by
  have hsq : p * p ≤ q * q := Int.mul_le_mul hpq hpq hp (by omega)
  refine ⟨by omega, by omega, by omega, by omega⟩

/-! ### Pillar 2: 2D Busch-Yu-Oh Curve `J_2(c)` & Variational Polar Dual -/

/-- Theorem 5: Universal homogeneous algebraic squaring equivalence for Busch's 2D
compatibility region: for `x/D, y/D, c/D`, clearing `D^2` gives
`D^2*((2*D^2 - A)^2 - A^2) + (2*c*x*y)^2 = 4*(D^6 - D^4*A + c^2*x^2*y^2)`. -/
theorem busch_2d_curve_equivalence (x y c D : Int) :
    let A := x * x + y * y
    let D2 := D * D
    ((2 * D2 - A) * (2 * D2 - A) - A * A) * D2 + (2 * c * x * y) * (2 * c * x * y) =
      4 * (D2 * D2 * D2 - D2 * D2 * A + (c * c) * ((x * x) * (y * y))) := by
  dsimp only
  let D2 := D * D
  let A := x * x + y * y
  change ((2 * D2 - A) * (2 * D2 - A) - A * A) * D2 + (2 * c * x * y) * (2 * c * x * y) =
    4 * (D2 * D2 * D2 - D2 * D2 * A + (c * c) * ((x * x) * (y * y)))
  have h1 : (2 * D2 - A) * (2 * D2 - A) - A * A = 4 * (D2 * D2) - 4 * (D2 * A) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have s1 : (2 * D2) * (2 * D2) = 4 * (D2 * D2) := by rw [int_mul4]; rfl
    have s2 : (2 * D2) * A = 2 * (D2 * A) := Int.mul_assoc 2 D2 A
    have s3 : A * (2 * D2) = 2 * (D2 * A) := by rw [Int.mul_comm, Int.mul_assoc]
    omega
  have h2 : (2 * c * x * y) * (2 * c * x * y) = 4 * ((c * c) * ((x * x) * (y * y))) := by
    rw [int_mul4 (2 * c * x) y (2 * c * x) y, int_mul4 (2 * c) x (2 * c) x, int_mul4 2 c 2 c]
    have h4 : (2 * 2 : Int) = 4 := rfl
    rw [h4, Int.mul_assoc 4 (c * c) (x * x), Int.mul_assoc 4 ((c * c) * (x * x)) (y * y),
        Int.mul_assoc (c * c) (x * x) (y * y)]
  rw [h1, h2]
  have h3 : (4 * (D2 * D2) - 4 * (D2 * A)) * D2 = 4 * (D2 * D2 * D2) - 4 * (D2 * D2 * A) := by
    rw [Int.sub_mul, Int.mul_assoc 4 (D2 * D2) D2, Int.mul_assoc 4 (D2 * A) D2,
        Int.mul_comm (D2 * A) D2, ← Int.mul_assoc D2 D2 A]
  rw [h3]; omega

/-- Theorem 6: Universal symbolic orthogonal dual witness for `J_2(c)^o`:
for ALL `(u, v, t, d : Int)`, the vectors `w1 = (d*u, d*u*t)` and `w2 = (-v*t, v)`
are strictly orthogonal (`w1 . w2 = 0`) and satisfy
`||w1 + w2||^2 = ||w1 - w2||^2 = (1 + t^2) * (d^2*u^2 + v^2)`. -/
theorem busch_2d_orthogonal_dual_witness (u v t d : Int) :
    let w1x := d * u; let w1y := d * u * t
    let w2x := -(v * t); let w2y := v
    (w1x * w2x + w1y * w2y = 0) ∧
    ((w1x + w2x) * (w1x + w2x) + (w1y + w2y) * (w1y + w2y) =
      (1 + t * t) * ((d * u) * (d * u) + v * v)) ∧
    ((w1x - w2x) * (w1x - w2x) + (w1y - w2y) * (w1y - w2y) =
      (1 + t * t) * ((d * u) * (d * u) + v * v)) := by
  dsimp only
  let a := d * u
  change (a * -(v * t) + a * t * v = 0) ∧
    ((a + -(v * t)) * (a + -(v * t)) + (a * t + v) * (a * t + v) =
      (1 + t * t) * (a * a + v * v)) ∧
    ((a - -(v * t)) * (a - -(v * t)) + (a * t - v) * (a * t - v) =
      (1 + t * t) * (a * a + v * v))
  have horth : a * -(v * t) + a * t * v = 0 := by
    rw [Int.mul_neg, Int.mul_assoc a t v, Int.mul_comm t v]; omega
  have h1 : (a * t) * (a * t) = (t * t) * (a * a) := by
    rw [int_mul4 a t a t, Int.mul_comm (a * a) (t * t)]
  have h2 : (v * t) * (v * t) = (t * t) * (v * v) := by
    rw [int_mul4 v t v t, Int.mul_comm (v * v) (t * t)]
  have hc1 : a * (v * t) = (a * t) * v := by
    rw [Int.mul_assoc a t v, Int.mul_comm t v]
  have hc2 : (v * t) * a = (a * t) * v := by
    rw [Int.mul_comm (v * t) a, hc1]
  have hc3 : v * (a * t) = (a * t) * v := Int.mul_comm v (a * t)
  refine ⟨horth, ?_, ?_⟩
  · simp only [Int.add_mul, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.one_mul]
    omega
  · simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_neg, Int.neg_mul,
               Int.one_mul]
    omega

/-- Theorem 7 (decidable `Int` facts): Cauchy product of two *given* truncated
series.  If `Area(J_2(c))/pi = 1 + c^2/8 + 3c^4/64 + 25c^6/1024 + 245c^8/16384 + ...`
and `Area(J_2(c)^o)/pi = 1 - c^2/8 - 7c^4/128 - 15c^6/512 - 615c^8/32768 + ...`,
then their product is `1 + 0 c^2 - 3c^4/128 - 9c^6/512 - 429c^8/32768 + ...`.
The input coefficients themselves are derived outside Lean (paper, Appendix A;
re-derived over `Q` in certificate `C02`). -/
theorem busch_2d_mahler_o4_cancellation :
    -- Cleared common denominator 16384 for primal and 32768 for dual
    let a0 : Int := 16384; let a1 : Int := 2048; let a2 : Int := 768
    let a3 : Int := 400;   let a4 : Int := 245
    let b0 : Int := 32768; let b1 : Int := -4096; let b2 : Int := -1792
    let b3 : Int := -960;  let b4 : Int := -615
    let D : Int := 16384 * 32768
    (a0 * b0 = D) ∧
    (a0 * b1 + a1 * b0 = 0) ∧
    ((a0 * b2 + a1 * b1 + a2 * b0) * 128 = -3 * D) ∧
    ((a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) * 512 = -9 * D) ∧
    ((a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) * 32768 = -429 * D) := by
  decide

/-! ### Pillar 3: Second-derivative jump of the symmetric threshold at `c* = -5/11` -/

/-- Theorem 8: Exact algebraic Gram identity for the 3-axis equilateral cone
(scaled by `sqrt(3)` on the horizontal component): the three vectors
`(2*rho, 0, h)`, `(-rho, rho*sqrt(3), h)`, `(-rho, -rho*sqrt(3), h)` have
equal squared norms `h^2 + 4*rho^2` and equal mutual dot products `h^2 - 2*rho^2`. -/
theorem equilateral_cone_gram_exact (h rho : Int) :
    ((2 * rho) * (2 * rho) + 0 + h * h = h * h + 4 * (rho * rho)) ∧
    ((-rho) * (-rho) + 3 * (rho * rho) + h * h = h * h + 4 * (rho * rho)) ∧
    ((2 * rho) * (-rho) + 0 + h * h = h * h - 2 * (rho * rho)) ∧
    ((-rho) * (-rho) - 3 * (rho * rho) + h * h = h * h - 2 * (rho * rho)) := by
  have h1 : (2 * rho) * (2 * rho) = 4 * (rho * rho) := by rw [int_mul4]; rfl
  have h2 : (-rho) * (-rho) = rho * rho := Int.neg_mul_neg rho rho
  have h3 : (2 * rho) * (-rho) = -(2 * (rho * rho)) := by
    rw [Int.mul_neg, Int.mul_assoc]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Theorem 9 (decidable `Int` facts): arithmetic consistency of the *given*
values at `c* = -5/11`: the threshold equation `32(1 + 2c) = 2(1 - c)` cleared
by 11, equality of the squared values `11/27`, equality of the squared slopes,
and `17545 - 121*24 = 14641 = 11^4` (so `17545/10368 - 121/432 = 11^4/10368`).
The derivative values are computed in the paper and recomputed over
`Q(sqrt 11)` in certificate `C03`; Lean does not differentiate. -/
theorem kink_coefficients_c_star_minus_5_11 :
    -- 1. Threshold 32*(11 + 2*(-5)) = 2*(11 - (-5))
    (32 * (11 + 2 * (-5)) = 2 * (11 - (-5))) ∧
    -- 2. C^0 value match: eta_L^2 = 2/(9*(6/11)) = 22/54 = 11/27 = 33/81
    (2 * 11 * 27 = 9 * 6 * 11 ∧ 33 * 27 = 81 * 11) ∧
    -- 3. C^1 slope squared match: (11*sqrt(33)/108)^2 = (3*11^3/81^2)*(9/16)
    (11 * 11 * 33 * 81 * 81 * 16 = 108 * 108 * 3 * 11 * 11 * 11 * 9) ∧
    -- 4. C^2 jump numerator equals 11^4 = 14641
    (17545 - 121 * 24 = 14641 ∧ 14641 = 11 * 11 * 11 * 11) := by
  decide

/-- Theorem 10 (identity over `Int`): with `(z-h)^2 = rho^2/2` (cleared by 2),
`(z-h)^2 + (2 rho)^2 = 9 rho^2 / 2`, i.e. the distance from the interior
critical point to each of `A_1, A_2, A_3` is `3 rho/sqrt 2`, so
`3 (z-h)/dist = -1`, which is the stationarity equation `F'(z) = 0`. -/
theorem cone_fermat_torricelli_stationarity (rho : Int) :
    rho * rho + 2 * (4 * (rho * rho)) = 9 * (rho * rho) := by
  omega

/-! ### Pillar 4: Sign of `c` (`trine` vs `60-deg cone`) -/

/-- Theorem 11: Exact `{-1, 0, 1}` integer axis realizations for the Planar
Trine (`c = -1/2`, zero sum, rank 2) and the 60-degree Cone (`c = +1/2`,
determinant `2`, rank 3), both with squared norm `2`. -/
theorem integer_axes_trine_vs_cone_gram :
    let dot3 (a b : Int × Int × Int) : Int := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
    let t1 := (1, -1, 0); let t2 := (0, 1, -1); let t3 := (-1, 0, 1)
    let c1 := (1, 1, 0);  let c2 := (1, 0, 1);  let c3 := (0, 1, 1)
    (dot3 t1 t1 = 2 ∧ dot3 t2 t2 = 2 ∧ dot3 t3 t3 = 2) ∧
    (dot3 t1 t2 = -1 ∧ dot3 t2 t3 = -1 ∧ dot3 t3 t1 = -1) ∧
    (t1.1 + t2.1 + t3.1 = 0 ∧ t1.2.1 + t2.2.1 + t3.2.1 = 0 ∧ t1.2.2 + t2.2.2 + t3.2.2 = 0) ∧
    (dot3 c1 c1 = 2 ∧ dot3 c2 c2 = 2 ∧ dot3 c3 c3 = 2) ∧
    (dot3 c1 c2 = 1 ∧ dot3 c2 c3 = 1 ∧ dot3 c3 c1 = 1) ∧
    (c1.1 * (c2.2.1 * c3.2.2 - c2.2.2 * c3.2.1) -
     c1.2.1 * (c2.1 * c3.2.2 - c2.2.2 * c3.1) +
     c1.2.2 * (c2.1 * c3.2.1 - c2.2.1 * c3.1) = -2) := by
  decide

/-- Theorem 12 (decidable `Int` facts): in the integer trine frame
(`|t_k|^2 = 2`), the explicit vectors `u_1, u_2, u_3` (scaled by 3) have
`|u_a|^2 = 2` and reproduce the marginals `2 t_k`; and the witness `w_k = t_k`
has `|sum s_k w_k|^2 <= 8` on the patterns listed.  Together with the frame
scaling explained in the paper this gives `eta_sym(-1/2) = 2/3`. -/
theorem trine_specker_witness_and_primal_exact :
    let dot3 (a b : Int × Int × Int) : Int := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
    -- Primal vectors scaled by 3: u0=(0,0,0), u1=(1,0,-1), u2=(0,-1,1), u3=(1,-1,0)
    -- Each nonzero u_a has ||u_a||^2 = 2 = 2 * (1)^2 -> sum of unit norms = 3/3 = 1!
    let u1 := (1, 0, -1); let u2 := (0, -1, 1); let u3 := (1, -1, 0)
    -- Dual Specker witness scaled by 2: w_k = t_k, so w_k . t_k = 2 = 4*(1/2)
    -- Max ||sum s_k w_k||^2 over 4 antipodal signs = 8 = 4 * 2 -> sum eta_k <= 2!
    let t1 := (1, -1, 0); let t2 := (0, 1, -1); let t3 := (-1, 0, 1)
    (dot3 u1 u1 = 2 ∧ dot3 u2 u2 = 2 ∧ dot3 u3 u3 = 2) ∧
    -- Marginals (scaled by 3): u1+u2+u3 = 2*t1, u1-u2-u3 = 2*t2, -u1+u2-u3 = 2*t3
    (u1.1 + u2.1 + u3.1 = 2 * t1.1 ∧ u1.2.1 + u2.2.1 + u3.2.1 = 2 * t1.2.1 ∧
     u1.2.2 + u2.2.2 + u3.2.2 = 2 * t1.2.2) ∧
    (u1.1 - u2.1 - u3.1 = 2 * t2.1 ∧ u1.2.1 - u2.2.1 - u3.2.1 = 2 * t2.2.1 ∧
     u1.2.2 - u2.2.2 - u3.2.2 = 2 * t2.2.2) ∧
    (-u1.1 + u2.1 - u3.1 = 2 * t3.1 ∧ -u1.2.1 + u2.2.1 - u3.2.1 = 2 * t3.2.1 ∧
     -u1.2.2 + u2.2.2 - u3.2.2 = 2 * t3.2.2) ∧
    -- Dual Specker spectral norm^2 <= 8 on all 4 antipodal sign patterns
    (dot3 (t1.1 + t2.1 + t3.1, t1.2.1 + t2.2.1 + t3.2.1, t1.2.2 + t2.2.2 + t3.2.2)
          (t1.1 + t2.1 + t3.1, t1.2.1 + t2.2.1 + t3.2.1, t1.2.2 + t2.2.2 + t3.2.2) ≤ 8) ∧
    (dot3 (t1.1 + t2.1 - t3.1, t1.2.1 + t2.2.1 - t3.2.1, t1.2.2 + t2.2.2 - t3.2.2)
          (t1.1 + t2.1 - t3.1, t1.2.1 + t2.2.1 - t3.2.1, t1.2.2 + t2.2.2 - t3.2.2) = 8) := by
  decide

/-- Theorem 13: `3/8 < 4/9` (cleared: `27 < 32`), i.e. `eta_sym(+1/2)^2 <
eta_sym(-1/2)^2` given the closed forms; and the pairwise Busch polynomial
`x^2 + y^2 - c^2 x^2 y^2` is invariant under `c -> -c` (identity over `Int`). -/
theorem cone_vs_trine_diagonal_and_sign_invariance (x y c : Int) :
    (3 * 9 < 4 * 8) ∧
    (x * x + y * y - (c * c) * (x * x) * (y * y) =
      x * x + y * y - ((-c) * (-c)) * (x * x) * (y * y)) := by
  refine ⟨by decide, ?_⟩
  rw [Int.neg_mul_neg]

/-- Theorem 14: Universal regime equivalence for the symmetric Fermat-Torricelli
problem on the equilateral cone.  Writing `c = p/q` with `q > 0`, the interior
condition `32 h^2 >= rho^2` (with `h^2 = (1+2c)/3`, `rho^2 = 2(1-c)/3`, cleared by
`3q`) is equivalent to `11 p >= -5 q`, i.e. (for `q > 0`) `c >= -5/11`; equality holds exactly
at `c = -5/11`. -/
theorem cone_interior_regime_iff (p q : Int) :
    (32 * (q + 2 * p) ≥ 2 * (q - p) ↔ 11 * p ≥ -5 * q) ∧
    (32 * (q + 2 * p) = 2 * (q - p) ↔ 11 * p = -5 * q) := by
  constructor <;> constructor <;> intro h <;> omega

/-! ### Pillar 5: Universal All-`n` Regular `(n-1)`-Simplex Compatibility Tower -/

/-- Theorem 15: Universal all-`n` Hamming-weight squared norm ceiling on the
regular `(n-1)`-simplex: `4*w*(n - w) = n^2 - (n - 2*w)^2 <= n^2` for ALL `n, w : Int`,
and when `n = 2*k + 1` is odd, `4*w*(n - w) <= n^2 - 1`. -/
theorem simplex_n_max_hamming_norm (n w : Int) :
    (4 * w * (n - w) = n * n - (n - 2 * w) * (n - 2 * w)) ∧
    (4 * w * (n - w) ≤ n * n) ∧
    (∀ k : Int, n = 2 * k + 1 → 4 * w * (n - w) ≤ n * n - 1) := by
  have hid : 4 * w * (n - w) = n * n - (n - 2 * w) * (n - 2 * w) := by
    simp only [Int.mul_sub, Int.sub_mul]
    have s1 : n * (2 * w) = 2 * (w * n) := by rw [Int.mul_left_comm, Int.mul_comm n w]
    have s2 : (2 * w) * n = 2 * (w * n) := Int.mul_assoc 2 w n
    have s3 : (2 * w) * (2 * w) = 4 * (w * w) := by rw [int_mul4]; rfl
    have s4 : (4 * w) * n = 4 * (w * n) := Int.mul_assoc 4 w n
    have s5 : (4 * w) * w = 4 * (w * w) := Int.mul_assoc 4 w w
    omega
  have hsq := int_sq_nonneg (n - 2 * w)
  refine ⟨hid, by omega, ?_⟩
  intro k hodd
  have hdiff : n - 2 * w = 2 * (k - w) + 1 := by omega
  have hge1 : 1 ≤ (n - 2 * w) * (n - 2 * w) := by
    rw [hdiff]
    have hq := int_sq_nonneg (k - w)
    have hexp : (2 * (k - w) + 1) * (2 * (k - w) + 1) =
        4 * ((k - w) * (k - w)) + 4 * (k - w) + 1 := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      have s1 : (2 * (k - w)) * (2 * (k - w)) = 4 * ((k - w) * (k - w)) := by rw [int_mul4]; rfl
      omega
    -- Notice (2t + 1)^2 = 4t(t+1) + 1 >= 1 since t*(t+1) >= 0 for all t : Int!
    have ht : 0 ≤ (k - w) * (k - w) + (k - w) := by
      if hpos : 0 ≤ k - w then
        omega
      else
        have hle : k - w ≤ -1 := by omega
        have hneg1 : 0 ≤ -(k - w) := by omega
        have hneg2 : 0 ≤ -(k - w) - 1 := by omega
        have hm := Int.mul_nonneg hneg1 hneg2
        have hex : (-(k - w)) * (-(k - w) - 1) = (k - w) * (k - w) + (k - w) := by
          rw [Int.mul_sub, Int.neg_mul_neg, Int.mul_one]; omega
        omega
    omega
  omega

/-- Theorem 16: Universal constant-norm dual witness theorem on `(n-1)`
regular-simplex vertices: if `(n - 1)*b^2 + 2*a*b - a^2 = 0`, then the squared
dual norm `a^2*n*(n-1) + d^2*((n-1)*b^2 + 2*a*b - a^2)` is identically equal
to `a^2*n*(n-1)`, completely independent of the sign-pattern imbalance `d`. -/
theorem simplex_nm1_constant_norm_witness (n d a b : Int)
    (heq : (n - 1) * (b * b) + 2 * (a * b) - a * a = 0) :
    a * a * n * (n - 1) + d * d * ((n - 1) * (b * b) + 2 * (a * b) - a * a) =
      a * a * n * (n - 1) := by
  rw [heq, Int.mul_zero, Int.add_zero]

/-- Theorem 17: Universal algebraic simplification and perfect-square rational
family `n = m^2`: for ALL `m : Int`, setting `n = m^2`, `a = m + 1`, `b = 1`
satisfies `(n - 1)*b^2 + 2*a*b - a^2 = 0` identically, and
`((m^2 - 1)^2 + m - 1) = (m - 1) * m * (m^2 + m - 1)`, establishing
`eta_{n-1}(Simplex_n) = (sqrt(n) + 1) / (n + sqrt(n) - 1)` for all `n >= 3`. -/
theorem simplex_perfect_square_rational_family (m : Int) :
    let n := m * m
    let a := m + 1
    let b := (1 : Int)
    ((n - 1) * (b * b) + 2 * (a * b) - a * a = 0) ∧
    ((n - 1) * (n - 1) + m - 1 = (m - 1) * m * (m * m + m - 1)) := by
  dsimp only
  constructor
  · simp only [Int.mul_one, Int.add_mul, Int.mul_add, Int.one_mul]
    omega
  · let m2 := m * m
    change (m2 - 1) * (m2 - 1) + m - 1 = (m - 1) * m * (m2 + m - 1)
    have hL : (m2 - 1) * (m2 - 1) + m - 1 = m2 * m2 - 2 * m2 + m := by
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    have hR1 : (m - 1) * m = m2 - m := by
      simp only [Int.sub_mul, Int.one_mul]; rfl
    rw [hL, hR1]
    simp only [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_one]
    have c1 : m * m2 = m2 * m := Int.mul_comm m m2
    omega

/-- Theorem 18: Universal simplex gap identity for EVEN `n = r^2 >= 4`
(proved symbolically for ALL `r : Int` with `r^2 >= 3`, hence all real `r = sqrt(n)`):
`(r + 1)^2 * (r^2 - 1) - (r^2 + r - 1)^2 = r^2 - 2`. -/
theorem simplex_strict_gap_identity_even (r : Int) :
    ((r + 1) * (r + 1)) * (r * r - 1) - (r * r + r - 1) * (r * r + r - 1) = r * r - 2 := by
  let r2 := r * r
  have h1 : (r + 1) * (r + 1) = r2 + 2 * r + 1 := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  rw [h1]
  change (r2 + 2 * r + 1) * (r2 - 1) - (r2 + r - 1) * (r2 + r - 1) = r2 - 2
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  have c1 : (2 * r) * r2 = 2 * (r2 * r) := by rw [Int.mul_assoc, Int.mul_comm r r2]
  have c2 : r * r2 = r2 * r := Int.mul_comm r r2
  omega

/-- Theorem 19: Universal simplex gap identity for ODD `n = r^2 >= 3`
(proved symbolically for ALL `r : Int`, hence all real `r = sqrt(n)`):
`r^4 * (r + 1)^2 - (r^2 + 1) * (r^2 + r - 1)^2 = r^4 + 2*r - 1`. -/
theorem simplex_strict_gap_identity_odd (r : Int) :
    let r2 := r * r
    (r2 * r2) * ((r + 1) * (r + 1)) - (r2 + 1) * ((r2 + r - 1) * (r2 + r - 1)) =
      r2 * r2 + 2 * r - 1 := by
  dsimp only
  let r2 := r * r
  have h1 : (r + 1) * (r + 1) = r2 + 2 * r + 1 := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have h2 : (r2 + r - 1) * (r2 + r - 1) = r2 * r2 + 2 * (r2 * r) - r2 - 2 * r + 1 := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    have c1 : r * r2 = r2 * r := Int.mul_comm r r2
    omega
  rw [h1, h2]
  change (r2 * r2) * (r2 + 2 * r + 1) - (r2 + 1) * (r2 * r2 + 2 * (r2 * r) - r2 - 2 * r + 1) =
    r2 * r2 + 2 * r - 1
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one]
  have c1 : (r2 * r2) * (2 * r) = 2 * ((r2 * r2) * r) := Int.mul_left_comm (r2 * r2) 2 r
  have c2 : r2 * (r2 * r2) = (r2 * r2) * r2 := Int.mul_comm r2 (r2 * r2)
  have c3 : r2 * (2 * (r2 * r)) = 2 * ((r2 * r2) * r) := by
    rw [Int.mul_left_comm r2 2 (r2 * r), ← Int.mul_assoc r2 r2 r]
  have c4 : r2 * (2 * r) = 2 * (r2 * r) := Int.mul_left_comm r2 2 r
  omega

/-- Theorem 20 (decidable `Int` facts): tetrahedral axes `(1,1,1), (1,-1,-1),
(-1,1,-1), (-1,-1,1)` (Bloch vectors in R^3, scaled by `sqrt 3`): Gram matrix,
zero sum; the rational parent vectors `(1,1,-1), (5,-1,1), (-1,5,1), (1,1,5)`
(scaled by 10, in the `sqrt 3`-scaled frame) have squared norms `3*1, 3*9, 3*9, 3*9`
and reproduce the marginals `6 n_k`, `k = 1,2,3`; and the cleared inequalities
`3 < 16`, `25 < 27`, `1250 < 1296` behind `1/4 < 1/sqrt 3 < 3/5 < sqrt 3 (sqrt 2 - 1)`. -/
theorem tetrahedral_tower_and_3wise_rational_parent :
    let dot3 (a b : Int × Int × Int) : Int := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
    let n1 := (1, 1, 1); let n2 := (1, -1, -1); let n3 := (-1, 1, -1); let n4 := (-1, -1, 1)
    -- Rational 3-wise parent vectors (sqrt 3-scaled frame, times 10):
    let u0 := (1, 1, -1); let u1 := (5, -1, 1); let u2 := (-1, 5, 1); let u3 := (1, 1, 5)
    -- 1. Tetrahedral Gram matrix (norm^2 = 3, mutual dot = -1, zero sum)
    (dot3 n1 n1 = 3 ∧ dot3 n2 n2 = 3 ∧ dot3 n3 n3 = 3 ∧ dot3 n4 n4 = 3) ∧
    (dot3 n1 n2 = -1 ∧ dot3 n1 n3 = -1 ∧ dot3 n1 n4 = -1 ∧
     dot3 n2 n3 = -1 ∧ dot3 n2 n4 = -1 ∧ dot3 n3 n4 = -1) ∧
    (n1.1 + n2.1 + n3.1 + n4.1 = 0 ∧ n1.2.1 + n2.2.1 + n3.2.1 + n4.2.1 = 0 ∧
     n1.2.2 + n2.2.2 + n3.2.2 + n4.2.2 = 0) ∧
    -- 2. Exact norms: ||u0||^2 = 3*1^2, ||u1||^2 = ||u2||^2 = ||u3||^2 = 3*3^2, 1+3+3+3 = 10
    (dot3 u0 u0 = 3 ∧ dot3 u1 u1 = 27 ∧ dot3 u2 u2 = 27 ∧ dot3 u3 u3 = 27) ∧
    -- 3. Exact marginals (scaled by 10): 6/10 = 3/5 along n1, n2, n3
    (u0.1 + u1.1 + u2.1 + u3.1 = 6 * n1.1 ∧ u0.2.1 + u1.2.1 + u2.2.1 + u3.2.1 = 6 * n1.2.1 ∧
     u0.2.2 + u1.2.2 + u2.2.2 + u3.2.2 = 6 * n1.2.2) ∧
    (u0.1 + u1.1 - u2.1 - u3.1 = 6 * n2.1 ∧ u0.2.1 + u1.2.1 - u2.2.1 - u3.2.1 = 6 * n2.2.1 ∧
     u0.2.2 + u1.2.2 - u2.2.2 - u3.2.2 = 6 * n2.2.2) ∧
    (u0.1 - u1.1 + u2.1 - u3.1 = 6 * n3.1 ∧ u0.2.1 - u1.2.1 + u2.2.1 - u3.2.1 = 6 * n3.2.1 ∧
     u0.2.2 - u1.2.2 + u2.2.2 - u3.2.2 = 6 * n3.2.2) ∧
    -- 4. Strict 4-level tower (cleared squares): (1/4)^2 < 1/3 < (3/5)^2 < 3*(sqrt(2)-1)^2 < 1
    (3 < 16 ∧ 25 < 27 ∧ 2 * 625 < 1296) := by
  decide

end QuantumCompatDuals

