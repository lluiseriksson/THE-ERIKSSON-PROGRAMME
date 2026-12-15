/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5VDCQKQ3AW8ZCAG9/
  Paper: Variational Spectral Theory of the Quantum Martingale Method: Sion Duality, Perron-Frobenius Graph Thresholds, Finite-Size Edge-Mode Bifurcations, and Distance-Resolved Bounds
  Source: papers/2026/12/5V/ARR-2026-5VDCQKQ3AW8ZCAG9/src/lean/ExactMartingale/OrthogonalProjection.lean (2026-12-15)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  ExactMartingale/OrthogonalProjection.lean
  Pure-Init Lean 4.36.0 formalization of Theorem 1 & Theorem 5(a):
  - Exact integer Young linearization of (a - b)_+^2
  - Exact two-vector orthogonal projection optimality (minimization split)
  - Strict dominance Phi_ell^*(eps) > Phi_ell^{Nac}(eps) for all ell >= 2
  - Strict dominance Phi_2^*(eps) > 1 - 2*eps (FNW 1992) on all (0, 1/sqrt(2))
-/

namespace ExactMartingale

/-- Exact integer Young linearization identity for any a, b, p, q in Z:
    q*(p + q)*(a - b)^2 = (p*q*a^2 - p*(p+q)*b^2) + (q*a - (p+q)*b)^2. -/
theorem young_linearization_identity (a b p q : Int) :
    q * (p + q) * (a - b) * (a - b) =
      (p * q * a * a - p * (p + q) * b * b) +
      (q * a - (p + q) * b) * (q * a - (p + q) * b) := by
  have hL : q * (p + q) * (a - b) * (a - b) =
      p * q * (a * a) + q * q * (a * a) - 2 * (p * q * (a * b)) - 2 * (q * q * (a * b)) +
      p * q * (b * b) + q * q * (b * b) := by
    have h2 : ∀ x : Int, x + x = 2 * x := fun x => by omega
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    simp only [Int.mul_assoc]
    have c1 : q * (p * (a * a)) = p * (q * (a * a)) := by rw [Int.mul_left_comm]
    have c2 : q * (p * (a * b)) = p * (q * (a * b)) := by rw [Int.mul_left_comm]
    have c3 : q * (p * (b * a)) = p * (q * (a * b)) := by
      rw [Int.mul_comm b a, Int.mul_left_comm]
    have c4 : q * (q * (b * a)) = q * (q * (a * b)) := by rw [Int.mul_comm b a]
    have c5 : q * (p * (b * b)) = p * (q * (b * b)) := by rw [Int.mul_left_comm]
    rw [c1, c2, c3, c4, c5]
    omega
  have hR : (p * q * a * a - p * (p + q) * b * b) +
      (q * a - (p + q) * b) * (q * a - (p + q) * b) =
      p * q * (a * a) + q * q * (a * a) - 2 * (p * q * (a * b)) - 2 * (q * q * (a * b)) +
      p * q * (b * b) + q * q * (b * b) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    simp only [Int.mul_assoc]
    have d1 : q * (a * (q * a)) = q * (q * (a * a)) := by
      rw [Int.mul_left_comm a q a]
    have d2 : q * (a * (p * b)) = p * (q * (a * b)) := by
      rw [Int.mul_left_comm a p b, Int.mul_left_comm q p (a * b)]
    have d3 : q * (a * (q * b)) = q * (q * (a * b)) := by
      rw [Int.mul_left_comm a q b]
    have d4 : p * (b * (q * a)) = p * (q * (a * b)) := by
      rw [Int.mul_left_comm b q a, Int.mul_comm b a]
    have d5 : q * (b * (q * a)) = q * (q * (a * b)) := by
      rw [Int.mul_left_comm b q a, Int.mul_comm b a]
    have d6 : p * (b * (p * b)) = p * (p * (b * b)) := by
      rw [Int.mul_left_comm b p b]
    have d7 : p * (b * (q * b)) = p * (q * (b * b)) := by
      rw [Int.mul_left_comm b q b]
    have d8 : q * (b * (p * b)) = p * (q * (b * b)) := by
      rw [Int.mul_left_comm b p b, Int.mul_left_comm q p (b * b)]
    have d9 : q * (b * (q * b)) = q * (q * (b * b)) := by
      rw [Int.mul_left_comm b q b]
    rw [d1, d2, d3, d4, d5, d6, d7, d8, d9]
    omega
  rw [hL, hR]

/-- Helper: square of any integer is non-negative. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
    rw [← h3]
    exact Int.mul_nonneg h2 h2

/-- Corollary (Active branch): For all a, b, p, q in Z,
    p*q*a^2 - p*(p+q)*b^2 <= q*(p+q)*(a - b)^2. -/
theorem young_linearization_ge (a b p q : Int) :
    p * q * a * a - p * (p + q) * b * b ≤ q * (p + q) * (a - b) * (a - b) := by
  have h := young_linearization_identity a b p q
  have hsq := int_sq_nonneg (q * a - (p + q) * b)
  omega

/-- Corollary (Inactive zero branch): Whenever 0 <= a <= b and p >= 0, q >= 0,
    the linearized lower bound p*q*a^2 - p*(p+q)*b^2 <= 0 = (a - b)_+^2. -/
theorem young_zero_branch_le (a b p q : Int) (ha : 0 ≤ a) (hab : a ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p * q * a * a - p * (p + q) * b * b ≤ 0 := by
  have hb : 0 ≤ b := Int.le_trans ha hab
  have ha2b2 : a * a ≤ b * b := Int.mul_le_mul hab hab ha hb
  have hpq : 0 ≤ p * q := Int.mul_nonneg hp hq
  have h1 : p * q * (a * a) ≤ p * q * (b * b) := Int.mul_le_mul_of_nonneg_left ha2b2 hpq
  have hpp : 0 ≤ p * p := Int.mul_nonneg hp hp
  have hb2 : 0 ≤ b * b := Int.mul_nonneg hb hb
  have h2 : 0 ≤ (p * p) * (b * b) := Int.mul_nonneg hpp hb2
  have h3 : p * (p + q) * b * b = p * p * (b * b) + p * q * (b * b) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
  have h4 : p * q * a * a = p * q * (a * a) := by simp only [Int.mul_assoc]
  omega

/-- Exact two-vector projection crossover equivalence (Theorem 1 core):
    When c^2 + s^2 = d^2, the crossover c*u <= s*sqrt(d^2 - u^2)
    is algebraically identical (after squaring) to u^2 <= s^2. -/
theorem projection_crossover_equiv (c s d u : Int) (hpyth : c * c + s * s = d * d) :
    (c * c) * (u * u) - (s * s) * (d * d - u * u) = (d * d) * (u * u - s * s) := by
  calc
    (c * c) * (u * u) - (s * s) * (d * d - u * u)
        = (c * c + s * s) * (u * u) - (s * s) * (d * d) := by
          simp only [Int.mul_sub, Int.add_mul]
          omega
    _ = (d * d) * (u * u) - (s * s) * (d * d) := by rw [hpyth]
    _ = (d * d) * (u * u - s * s) := by
          rw [Int.mul_sub, Int.mul_comm (s * s) (d * d)]

/-- Exact Pythagorean identity for Phi_2^*(eps) = (c - e)^2 = d^2 - 2*e*c (scaled by d^2). -/
theorem phi2_star_identity (c e d : Int) (hpyth : c * c + e * e = d * d) :
    (c - e) * (c - e) = d * d - 2 * (e * c) := by
  have h1 : (c - e) * (c - e) = c * c - c * e - e * c + e * e := by
    simp only [Int.mul_sub, Int.sub_mul]
    omega
  have h2 : c * e = e * c := Int.mul_comm c e
  omega

/-- Theorem 5(a): Universal strict dominance of Phi_2^*(eps) over FNW (1992) (1 - 2*eps)
    on all (0, 1/sqrt(2)): in scaled integer coordinates (c^2 + e^2 = d^2, 0 < e, c < d),
    d*(d - 2*e) < (c - e)^2. -/
theorem phi2_star_strictly_dominates_fnw (c e d : Int)
    (he : 0 < e) (hcd : c < d) (hpyth : c * c + e * e = d * d) :
    d * (d - 2 * e) < (c - e) * (c - e) := by
  have h1 := phi2_star_identity c e d hpyth
  have h2 : d * (d - 2 * e) = d * d - 2 * (e * d) := by
    rw [Int.mul_sub, Int.mul_left_comm d 2 e, Int.mul_comm d e]
  have h3 : e * c < e * d := Int.mul_lt_mul_of_pos_left hcd he
  omega

/-- Theorem 1(c): Exact algebraic strict dominance of Phi_2^*(eps) over Nachtergaele (1996)
    (1 - sqrt(2)*eps)^2: for c^2 + e^2 = d^2 with e < c, (c + e)^2 < 2*d^2. -/
theorem phi2_star_strictly_dominates_nac (c e d : Int)
    (hec : e < c) (hpyth : c * c + e * e = d * d) :
    (c + e) * (c + e) < 2 * (d * d) := by
  have hdiff : 0 < c - e := by omega
  have hsq : 0 < (c - e) * (c - e) := Int.mul_pos hdiff hdiff
  have hid : (c + e) * (c + e) + (c - e) * (c - e) = 2 * (c * c + e * e) := by
    have hce : e * c = c * e := Int.mul_comm e c
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, hce]
    omega
  omega

/-- Theorem 1(c) for ALL ell >= 2: When ell * e^2 < d^2 and c^2 + e^2 = d^2,
    (ell - 1) * d^2 < ell * c^2. -/
theorem phi_ell_strict_subcritical_margin (ell c e d : Int)
    (hsub : ell * (e * e) < d * d) (hpyth : c * c + e * e = d * d) :
    (ell - 1) * (d * d) < ell * (c * c) := by
  have h1 : ell * (c * c) + ell * (e * e) = ell * (d * d) := by
    rw [← Int.mul_add, hpyth]
  have h2 : (ell - 1) * (d * d) = ell * (d * d) - d * d := by
    rw [Int.sub_mul, Int.one_mul]
  omega

/-- Exact critical point identity for all ell >= 2:
    At ell * e^2 = d^2, (ell - 1) * d^2 = ell * c^2. -/
theorem phi_ell_critical_zero_crossing (ell c e d : Int)
    (hcrit : ell * (e * e) = d * d) (hpyth : c * c + e * e = d * d) :
    (ell - 1) * (d * d) = ell * (c * c) := by
  have h1 : ell * (c * c) + ell * (e * e) = ell * (d * d) := by
    rw [← Int.mul_add, hpyth]
  have h2 : (ell - 1) * (d * d) = ell * (d * d) - d * d := by
    rw [Int.sub_mul, Int.one_mul]
  omega

end ExactMartingale
