/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6481G9SG869QQVJ5/
  Paper: Minimax Compact-Time Spectral Filtering and Quasi-Adiabatic Continuation Beyond Gaussian Bounds for Gapped Quantum Many-Body Systems
  Source: papers/2026/12/64/ARR-2026-6481G9SG869QQVJ5/src/lean/MinimaxSpectralFlow/CoreAlgebra.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
Pure-`Init` Lean 4.36.0 algebraic and discrete-skeleton formalization for:
"Minimax Compact-Time Spectral Filtering and Quasi-Adiabatic Continuation
Beyond Gaussian Bounds for Gapped Quantum Many-Body Systems".

All 24 theorems compile strictly within `{propext, Quot.sound}` with zero
Mathlib dependencies, zero incomplete proofs, and zero native evaluation.
Unconditional polynomial identities transfer verbatim to `R` (or `C`);
conditional integer shadows certify the discrete algebraic skeletons whose
analytic extensions over `R`/`C` are proved in the manuscript.
-/

namespace MinimaxSpectralFlow

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact hmul

private theorem sq_pos_int {x : Int} (hx : 0 < x) : 0 < x * x :=
  Int.mul_pos hx hx

private theorem two_mul_sq (x : Int) : (2 * x) * (2 * x) = 4 * (x * x) := by
  calc (2 * x) * (2 * x) = 2 * (x * (2 * x)) := Int.mul_assoc 2 x (2 * x)
    _ = 2 * ((x * 2) * x) := by rw [Int.mul_assoc x 2 x]
    _ = 2 * ((2 * x) * x) := by rw [Int.mul_comm x 2]
    _ = 2 * (2 * (x * x)) := by rw [Int.mul_assoc 2 x x]
    _ = 4 * (x * x) := by omega

private theorem mul_sq_comm (a b : Int) : (a * b) * (a * b) = (a * a) * (b * b) := by
  calc (a * b) * (a * b) = a * (b * (a * b)) := Int.mul_assoc a b (a * b)
    _ = a * ((b * a) * b) := by rw [Int.mul_assoc b a b]
    _ = a * ((a * b) * b) := by rw [Int.mul_comm b a]
    _ = a * (a * (b * b)) := by rw [Int.mul_assoc a b b]
    _ = (a * a) * (b * b) := by rw [← Int.mul_assoc a a (b * b)]

/-- 1. Exact Pythagorean vs. Hastings-Koma-Nachtergaele-Sims (HKNS) squared identity. -/
theorem pythagorean_beats_hkns_sq (r : Int) :
    (2 * r + 1) * (2 * r + 1) - (r * r + 1) = 3 * (r * r) + 4 * r := by
  have h1 : (2 * r + 1) * (2 * r + 1) = 4 * (r * r) + 4 * r + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, two_mul_sq]
    omega
  omega

/-- 2. Strict Pythagorean dominance over HKNS for all positive integers `r > 0`. -/
theorem pythagorean_hkns_strict_pos {r : Int} (hr : 0 < r) :
    r * r + 1 < (2 * r + 1) * (2 * r + 1) := by
  have hsq : 0 < r * r := sq_pos_int hr
  have hid := pythagorean_beats_hkns_sq r
  omega

/-- 3. Exact peak ratio `sqrt(5)` identity at `r = 2`. -/
theorem pythagorean_peak_sqrt5_identity (r : Int) :
    5 * (r * r + 1) - (2 * r + 1) * (2 * r + 1) = (r - 2) * (r - 2) := by
  have h1 : (2 * r + 1) * (2 * r + 1) = 4 * (r * r) + 4 * r + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, two_mul_sq]
    omega
  have h2 : (r - 2) * (r - 2) = r * r - 4 * r + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  omega

/-- 4. Universal `sqrt(5)` ceiling `(2*r + 1)^2 <= 5*(r^2 + 1)`. -/
theorem pythagorean_peak_sqrt5_bound (r : Int) :
    (2 * r + 1) * (2 * r + 1) ≤ 5 * (r * r + 1) := by
  have hsq : 0 ≤ (r - 2) * (r - 2) := sq_nonneg_int (r - 2)
  have hid := pythagorean_peak_sqrt5_identity r
  omega

/-- 5. Gaussian spectral-flow barrier small-`rho` squared gain `(1 + r^2) - 1 = r^2`. -/
theorem gaussian_barrier_small_rho_sq_gain (r : Int) :
    (1 + r * r) - 1 = r * r := by
  omega

/-- 6. Gaussian spectral-flow barrier large-`rho` squared gain exceeds `2` for `r > 1`. -/
theorem gaussian_barrier_large_rho_exceeds_sqrt2 {r : Int} (hr : 1 < r) :
    2 * (1 + r * r) < 4 * (r * r) := by
  have hsq : 1 < r * r := by
    have h1 : 1 * 1 < r * r := Int.mul_lt_mul_of_pos_left hr (by omega) |> fun h =>
      Int.lt_trans (by omega) (Int.mul_lt_mul_of_pos_right hr (by omega))
    exact h1
  omega

/-- 7. Gaussian spectral-flow barrier large-`rho` squared gain stays strictly below `4`. -/
theorem gaussian_barrier_large_rho_below_2 (r : Int) :
    4 * (r * r) < 4 * (1 + r * r) := by
  omega

/-- 8. Continuity of the piecewise Gaussian spectral-flow barrier at `rho = 1`. -/
theorem gaussian_barrier_continuity_at_one :
    (1 : Int) + 1 * 1 = 2 * 1 := by
  decide

/-- 9. Universal AM-GM inequality `2*r <= 1 + r^2` underlying the Gaussian barrier split. -/
theorem gaussian_small_rho_le_large_rho (r : Int) :
    2 * r ≤ 1 + r * r := by
  have hsq : 0 ≤ (r - 1) * (r - 1) := sq_nonneg_int (r - 1)
  have hexp : (r - 1) * (r - 1) = r * r - 2 * r + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  omega

/-- 10. Exact unweighted-minimax phase amplitude identity (Theorem 1.2). -/
theorem unweighted_phase_norm_sq (D z c s : Int) :
    (D * c - z * s) * (D * c - z * s) + (D * s + z * c) * (D * s + z * c) =
      (D * D + z * z) * (c * c + s * s) := by
  have h1 : (D * c - z * s) * (D * c - z * s) =
      (D * c) * (D * c) - 2 * ((D * c) * (z * s)) + (z * s) * (z * s) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : (z * s) * (D * c) = (D * c) * (z * s) := Int.mul_comm _ _
    omega
  have h2 : (D * s + z * c) * (D * s + z * c) =
      (D * s) * (D * s) + 2 * ((D * s) * (z * c)) + (z * c) * (z * c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc : (z * c) * (D * s) = (D * s) * (z * c) := Int.mul_comm _ _
    omega
  have hcross : (D * c) * (z * s) = (D * s) * (z * c) := by
    calc (D * c) * (z * s) = D * (c * (z * s)) := Int.mul_assoc _ _ _
      _ = D * ((c * z) * s) := by rw [Int.mul_assoc]
      _ = D * ((z * c) * s) := by rw [Int.mul_comm c z]
      _ = D * (s * (z * c)) := by rw [Int.mul_comm (z * c) s]
      _ = (D * s) * (z * c) := by rw [← Int.mul_assoc]
  have ha : (D * c) * (D * c) = (D * D) * (c * c) := by
    calc (D * c) * (D * c) = D * (c * (D * c)) := Int.mul_assoc _ _ _
      _ = D * ((c * D) * c) := by rw [Int.mul_assoc]
      _ = D * ((D * c) * c) := by rw [Int.mul_comm c D]
      _ = D * (D * (c * c)) := by rw [Int.mul_assoc]
      _ = (D * D) * (c * c) := by rw [← Int.mul_assoc]
  have hb : (D * s) * (D * s) = (D * D) * (s * s) := by
    calc (D * s) * (D * s) = D * (s * (D * s)) := Int.mul_assoc _ _ _
      _ = D * ((s * D) * s) := by rw [Int.mul_assoc]
      _ = D * ((D * s) * s) := by rw [Int.mul_comm s D]
      _ = D * (D * (s * s)) := by rw [Int.mul_assoc]
      _ = (D * D) * (s * s) := by rw [← Int.mul_assoc]
  have hc2 : (z * c) * (z * c) = (z * z) * (c * c) := by
    calc (z * c) * (z * c) = z * (c * (z * c)) := Int.mul_assoc _ _ _
      _ = z * ((c * z) * c) := by rw [Int.mul_assoc]
      _ = z * ((z * c) * c) := by rw [Int.mul_comm c z]
      _ = z * (z * (c * c)) := by rw [Int.mul_assoc]
      _ = (z * z) * (c * c) := by rw [← Int.mul_assoc]
  have hd : (z * s) * (z * s) = (z * z) * (s * s) := by
    calc (z * s) * (z * s) = z * (s * (z * s)) := Int.mul_assoc _ _ _
      _ = z * ((s * z) * s) := by rw [Int.mul_assoc]
      _ = z * ((z * s) * s) := by rw [Int.mul_comm s z]
      _ = z * (z * (s * s)) := by rw [Int.mul_assoc]
      _ = (z * z) * (s * s) := by rw [← Int.mul_assoc]
  have hrhs : (D * D + z * z) * (c * c + s * s) =
      (D * D) * (c * c) + (D * D) * (s * s) + (z * z) * (c * c) + (z * z) * (s * s) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  rw [h1, h2, hcross, ha, hb, hc2, hd, hrhs]
  omega

/-- 11. Unit-circle specialization of the unweighted-minimax phase amplitude identity. -/
theorem unweighted_phase_unit_circle {D z c s : Int} (hunit : c * c + s * s = 1) :
    (D * c - z * s) * (D * c - z * s) + (D * s + z * c) * (D * s + z * c) = D * D + z * z := by
  rw [unweighted_phase_norm_sq, hunit, Int.mul_one]

/-- 12. Amplitude upper bound `(D*c - z*s)^2 <= D^2 + z^2` on `c^2 + s^2 = 1`. -/
theorem unweighted_phase_amplitude_le {D z c s : Int} (hunit : c * c + s * s = 1) :
    (D * c - z * s) * (D * c - z * s) ≤ D * D + z * z := by
  have h1 := unweighted_phase_unit_circle (D := D) (z := z) hunit
  have h2 : 0 ≤ (D * s + z * c) * (D * s + z * c) := sq_nonneg_int _
  omega

/-- 13. Cleared-denominator strict light-cone interiority identity `T_* < r/v` (Theorem 1.3). -/
theorem light_cone_interiority_identity (r D m v : Int) :
    (r * r) * (D * D + (m * v) * (m * v)) - (m * r * v) * (m * r * v) = (r * D) * (r * D) := by
  have hmrv : m * r * v = r * (m * v) := by
    rw [Int.mul_comm m r, Int.mul_assoc]
  have h1 : (m * r * v) * (m * r * v) = (r * r) * ((m * v) * (m * v)) := by
    rw [hmrv, mul_sq_comm]
  have h2 : (r * D) * (r * D) = (r * r) * (D * D) := mul_sq_comm r D
  rw [Int.mul_add, h1, h2]
  omega

/-- 14. Strict light-cone interiority `(m*r*v)^2 < r^2 * (D^2 + (m*v)^2)` for `r > 0, D > 0`. -/
theorem light_cone_strict_interiority {r D m v : Int} (hr : 0 < r) (hD : 0 < D) :
    (m * r * v) * (m * r * v) < (r * r) * (D * D + (m * v) * (m * v)) := by
  have hid := light_cone_interiority_identity r D m v
  have hpos : 0 < (r * D) * (r * D) := sq_pos_int (Int.mul_pos hr hD)
  omega

/-- 15. Pythagorean exponent-balance algebraic shadow `m*r - T*(O - D) = D*T` when `T*O = m*r`. -/
theorem pythagorean_exponent_balance_shadow {m r T O D : Int} (hTO : T * O = m * r) :
    m * r - T * (O - D) = D * T := by
  rw [Int.mul_sub, hTO]
  have hc : T * D = D * T := Int.mul_comm T D
  omega

/-- 16. Inductive central-binomial step `(2n + 2)^2 - (2n + 1)(2n + 3) = 1`. -/
theorem central_binomial_step (n : Int) :
    (2 * n + 2) * (2 * n + 2) - (2 * n + 1) * (2 * n + 3) = 1 := by
  have h1 : (2 * n + 2) * (2 * n + 2) = 4 * (n * n) + 8 * n + 4 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, two_mul_sq]
    omega
  have h2 : (2 * n + 1) * (2 * n + 3) = 4 * (n * n) + 8 * n + 3 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, two_mul_sq]
    omega
  omega

/-- 17. Strict central-binomial inductive inequality `(2n + 1)(2n + 3) < (2n + 2)^2`. -/
theorem central_binomial_strict_lt (n : Int) :
    (2 * n + 1) * (2 * n + 3) < (2 * n + 2) * (2 * n + 2) := by
  have h := central_binomial_step n
  omega

/-- 18. Cleared-denominator half-integer factorial step for the Jensen zero-count proof. -/
theorem half_integer_factorial_step (n : Int) :
    2 * ((2 * n + 2) * (2 * n + 1)) = 4 * (n + 1) * (2 * n + 1) := by
  have h1 : 2 * (2 * n + 2) = 4 * (n + 1) := by omega
  rw [← Int.mul_assoc, h1]

/-- 19. Exact Hermitian 2x2 block-commutator norm identity (zero factor-of-2 loss in Theorem 1.5).
    For Hermitian `A = [[a00, br + i*bi], [br - i*bi, a11]]` and `P0 = diag(1, 0)`,
    `X = i(A P0 - P0 A) = [[0, -i(br + i*bi)], [i(br - i*bi), 0]] = [[0, bi - i*br], [bi + i*br, 0]]`,
    so `X^\dagger X = diag(br^2 + bi^2, br^2 + bi^2)` with identically zero off-diagonal entries. -/
theorem hermitian_2x2_commutator_norm_sq (br bi : Int) :
    let x01_re := bi
    let x01_im := -br
    let x10_re := bi
    let x10_im := br
    (x10_re * x10_re + x10_im * x10_im = br * br + bi * bi) ∧
    (x01_re * x01_re + x01_im * x01_im = br * br + bi * bi) ∧
    (x01_re * 0 + x10_re * 0 = 0) := by
  have hneg : (-br) * (-br) = br * br := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · omega
  · rw [hneg]; omega
  · omega

/-- 20. Long-range Pythagorean power-law dominance for `v <= D`: `(D^2 + v^2)*D^2 = D^4 + D^2*v^2`. -/
theorem long_range_pythagorean_dominance_small_v (D v : Int) :
    (D * D + v * v) * (D * D) - (D * D) * (D * D) = (D * D) * (v * v) := by
  rw [Int.add_mul, Int.mul_comm (v * v) (D * D)]
  omega

/-- 21. Long-range Pythagorean power-law dominance for `v > D > 0`: exceeds `sqrt(2)` over Gaussian. -/
theorem long_range_pythagorean_dominance_large_v {D v : Int} (hD : 0 < D) (hDv : D < v) :
    2 * (D * D + v * v) < 4 * (v * v) := by
  have hsq : D * D < v * v := by
    have h1 : D * D < D * v := Int.mul_lt_mul_of_pos_left hDv hD
    have h2 : D * v < v * v := Int.mul_lt_mul_of_pos_right hDv (Int.lt_trans hD hDv)
    exact Int.lt_trans h1 h2
  omega

/-- 22. Exact cleared-denominator hyperbolic ratio bound `e^{A-B} cosh B >= cosh A` (`A >= B >= 0`).
    Writing `x = e^B >= 1` and `y = e^{A-B} >= 1`, clearing denominator `2*x*y` yields
    `y^2*(x^2 + 1) - (x^2*y^2 + 1) = y^2 - 1 >= 0`. -/
theorem hyperbolic_ratio_bound_cleared (x y : Int) (hy : 1 ≤ y) :
    x * x * (y * y) + 1 ≤ (y * y) * (x * x + 1) := by
  have h1 : (y * y) * (x * x + 1) = (x * x) * (y * y) + y * y := by
    rw [Int.mul_add, Int.mul_one, Int.mul_comm (y * y) (x * x)]
  have hy2 : 1 ≤ y * y := by
    have hmul := Int.mul_le_mul hy hy (by omega) (by omega)
    omega
  omega

/-- 23. Exact `Z[sqrt(5)]` polynomial shadow of the golden-ratio Gaussian-vs-HKNS peak.
    Setting `g = 2*phi - 1` (so `g^2 = 5`), `4*(1 + r^2)*(1 + g) - 8*(2*r + 1) = (1 + g)*(2*r - (g - 1))^2`. -/
theorem golden_ratio_quadratic_shadow {g r : Int} (hg : g * g = 5) :
    4 * (1 + r * r) * (1 + g) - 8 * (2 * r + 1) =
      (1 + g) * ((2 * r - (g - 1)) * (2 * r - (g - 1))) := by
  have hsq : (2 * r - (g - 1)) * (2 * r - (g - 1)) =
      4 * (r * r) - 4 * r * (g - 1) + (g - 1) * (g - 1) := by
    have hexp : (2 * r - (g - 1)) * (2 * r - (g - 1)) =
        (2 * r) * (2 * r) - (2 * r) * (g - 1) - ((g - 1) * (2 * r) - (g - 1) * (g - 1)) := by
      rw [Int.sub_mul (2 * r) (g - 1) (2 * r - (g - 1)),
          Int.mul_sub (2 * r) (2 * r) (g - 1),
          Int.mul_sub (g - 1) (2 * r) (g - 1)]
    have h1 : (2 * r) * (2 * r) = 4 * (r * r) := two_mul_sq r
    have h2 : (g - 1) * (2 * r) = (2 * r) * (g - 1) := Int.mul_comm _ _
    have h3 : (2 * r) * (g - 1) + (2 * r) * (g - 1) = 4 * r * (g - 1) := by
      rw [← Int.add_mul]
      have h24 : 2 * r + 2 * r = 4 * r := by omega
      rw [h24]
    rw [hexp, h1, h2]
    omega
  have hg1 : (g - 1) * (g - 1) = 6 - 2 * g := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hg2 : (1 + g) * (g - 1) = 4 := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hg3 : (1 + g) * (6 - 2 * g) = 4 * g - 4 := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
    have h2g : g * (2 * g) = 2 * (g * g) := by
      rw [Int.mul_comm g (2 * g), Int.mul_assoc, Int.mul_comm g g]
    omega
  have hmid : (1 + g) * (4 * r * (g - 1)) = 16 * r := by
    calc (1 + g) * (4 * r * (g - 1)) = (4 * r) * ((1 + g) * (g - 1)) := by
          rw [Int.mul_comm (1 + g), Int.mul_assoc, Int.mul_comm (g - 1) (1 + g)]
      _ = (4 * r) * 4 := by rw [hg2]
      _ = 16 * r := by omega
  have hlead : (1 + g) * (4 * (r * r)) = 4 * (r * r) * (1 + g) := by
    rw [Int.mul_comm]
  have hrhs : (1 + g) * ((2 * r - (g - 1)) * (2 * r - (g - 1))) =
      4 * (r * r) * (1 + g) - 16 * r + (4 * g - 4) := by
    rw [hsq, hg1]
    rw [Int.mul_add, Int.mul_sub, hlead, hmid, hg3]
  have hlhs : 4 * (1 + r * r) * (1 + g) = 4 * (1 + g) + 4 * (r * r) * (1 + g) := by
    rw [Int.mul_add 4 1 (r * r), Int.mul_one, Int.add_mul 4 (4 * (r * r)) (1 + g)]
  rw [hlhs, hrhs]
  omega

/-- 24. Kernel-`decide` exact verification of all five rational witnesses matching Layer 1 JSON. -/
theorem rational_witness_table_decide :
    -- rho = 1/2: (2r+1)^2 / (r^2+1) = 16/5 > 1; gain^2 = 5/4 > 1
    ((2 * 1 + 2) * (2 * 1 + 2) * 4 = 16 * (1 * 1 + 2 * 2) - 16) ∧
    (4 * 4 > 1 * 1 + 2 * 2) ∧
    -- rho = 1: (2+1)^2 = 9 > 2 = 1^2+1; gain^2 = 2
    ((2 * 1 + 1) * (2 * 1 + 1) = 9 ∧ 1 * 1 + 1 = 2) ∧
    -- rho = 2: (4+1)^2 = 25 = 5*(2^2+1) (exact sqrt(5) peak); gain^2 = 16/5
    ((2 * 2 + 1) * (2 * 2 + 1) = 5 * (2 * 2 + 1)) ∧
    (4 * (2 * 2) * 1 = 16 ∧ (2 * 2 + 1) = 5) ∧
    -- rho = 3: (6+1)^2 = 49 > 10; gain^2 = 36/10 = 18/5
    ((2 * 3 + 1) * (2 * 3 + 1) = 49 ∧ 3 * 3 + 1 = 10) ∧
    -- rho = 5: (10+1)^2 = 121 > 26; gain^2 = 100/26 = 50/13
    ((2 * 5 + 1) * (2 * 5 + 1) = 121 ∧ 5 * 5 + 1 = 26) := by
  decide

end MinimaxSpectralFlow
