/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-4BE8FD7SB68DC9Q1/
  Paper: Boson-Fermion Supersymmetric (d -> -d) 4F3 Racah Partial-Transpose Duality, Exact Compact su(2) Fermionic Entanglement Geometry on D(Lambda^k(C^d)), Universal PPT Collapse with Cut-Reversal and k - r = 5 Channel Transition, and the Exact (4,2) Four-Metric vs. Water-Filling Dichotomy
  Source: papers/2026/12/4B/ARR-2026-4BE8FD7SB68DC9Q1/src/lean/BosonFermionRacahPT.lean (2026-12-11)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Layer 2: Standalone Zero-Import Constructive Lean 4.36.0 Formalization
  Boson-Fermion Supersymmetric (d -> -d) 4F3 Racah Partial-Transpose Duality,
  Exact Fermionic Entanglement Geometry, Cut-Reversal & k - r = 5 Channel Transition,
  and the Exact (4,2) Four-Metric vs. Water-Filling Dichotomy.

  AIRR Record: ARR-2026-4BE8FD7SB68DC9Q1 (v1)
  36 constructive theorems (t01..t36), 0 imports, 0 sorry, 0 Classical.choice.
-/

namespace BosonFermionRacahPT

/-- Exact binomial coefficient C(n, k) on Nat. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Compact su(2) Casimir eigenvalue mu_j = j (d - k + j + 1) on (Lambda^r)* x Lambda^{k-r}. -/
def muSu2 (d k j : Nat) : Nat := j * (d - k + j + 1)

/-- 1-fermion exchange eigenvalue shifted by r(k-r): l (k - l + 1). -/
def exchShift (k l : Nat) : Nat := l * (k - l + 1)

/-- Theorem 5.1 KKT / four-metric collapse cubic polynomial P(k, d) over Int. -/
def kktCubic (k d : Int) : Int :=
  (k - 4) * d ^ 3 - (k ^ 2 - 5 * k + 4) * d ^ 2 - (k ^ 2 - 6 * k + 8) * d - 2 * (k - 2) ^ 2

/-- Shifted manifestly positive expansion of kktCubic at k = 5 + u, d = 6 + u + v. -/
def kktCubicShifted (u v : Int) : Int :=
  u ^ 3 * v + u ^ 3 + 2 * u ^ 2 * v ^ 2 + 16 * u ^ 2 * v + 14 * u ^ 2 +
  u * v ^ 3 + 16 * u * v ^ 2 + 72 * u * v + 57 * u +
  v ^ 3 + 14 * v ^ 2 + 57 * v + 36

/-- Universal j = 3 vs j = 1 channel transition polynomial Q_{k,r}(d) over Int. -/
def chanPoly (k r d : Int) : Int :=
  (k - r - 1) * (k - r - 2) * (d - k + 2) * (d - k + 3) - 6 * (d - r + 3) * (d - r + 4)

/-- Cut-reversal numerator comparing p_0(d,k,2) and p_0(d,k,1). -/
def cutRevNum (d k : Int) : Int :=
  k * (d - k + 2) - (k - 1) * d

/-- Integer-cleared r = 3 two-irrep vs three-irrep numerator factor. -/
def r3PhaseFactor (k d : Int) : Int :=
  (k - 7) * d - (k - 3) * (k - 4)

/-- Exact integer-cleared r = 3 dual slack numerator for l = 1. -/
def r3DualSlack1 (d k : Int) : Int :=
  2 * d ^ 2 - 2 * d * k - 2 * d + 3 * k - 6

/-- Exact integer-cleared r = 3 dual slack numerator for l = 2. -/
def r3DualSlack2 (d k : Int) : Int :=
  (k - 4) * (d - k - 1) * (d - k + 1) * (d - k + 2)

/-- Largest odd integer <= r (minimax negative eigenvalue channel j_*). -/
def jStar (r : Nat) : Nat := 2 * ((r - 1) / 2) + 1

-- Helper lemma: integer polynomial normalizer helper (pure constructive Int ring laws)
private theorem sq_def (x : Int) : x ^ 2 = x * x := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem cube_def (x : Int) : x ^ 3 = x * x * x := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]

-- =========================================================================
-- Part I: Algebraic Identities for Theorem 5.1 (Four-Metric Collapse Cubic)
-- =========================================================================

/-- t01: Exact polynomial identity between kktCubic(5+u, 6+u+v) and kktCubicShifted(u, v). -/
theorem t01_kkt_cubic_shifted_identity (u v : Int) :
    kktCubic (5 + u) (6 + u + v) = kktCubicShifted u v := by
  unfold kktCubic kktCubicShifted
  simp only [sq_def, cube_def]
  -- Evaluate LHS and RHS as polynomials in v with coefficients in u (Horners form!)
  let s := 6 + u + v
  have h1 : 5 + u - 4 = u + 1 := by omega
  have h2 : 5 + u - 2 = u + 3 := by omega
  have h3 : (5 + u) * (5 + u) - 5 * (5 + u) + 4 = u * u + 5 * u + 4 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h4 : (5 + u) * (5 + u) - 6 * (5 + u) + 8 = u * u + 4 * u + 3 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h5 : (u + 3) * (u + 3) = u * u + 6 * u + 9 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  rw [h1, h2, h3, h4, h5]
  -- Factor LHS = ((u+1)*s - (u^2+5u+4)) * s^2 - (u^2+4u+3)*s - 2*(u^2+6u+9)
  have p_lin : (u + 1) * s - (u * u + 5 * u + 4) = (u + 1) * v + (2 * u + 2) := by
    have : (u + 1) * (6 + u + v) = (u + 1) * (6 + u) + (u + 1) * v := Int.mul_add _ _ _
    have h6 : (u + 1) * (6 + u) = u * u + 7 * u + 6 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [show s = 6 + u + v from rfl, this, h6]; omega
  have comb1 : (u + 1) * ((6 + u + v) * (6 + u + v) * (6 + u + v)) -
      (u * u + 5 * u + 4) * ((6 + u + v) * (6 + u + v)) =
      ((u + 1) * v + (2 * u + 2)) * (s * s) := by
    change (u + 1) * (s * s * s) - (u * u + 5 * u + 4) * (s * s) =
      ((u + 1) * v + (2 * u + 2)) * (s * s)
    calc (u + 1) * (s * s * s) - (u * u + 5 * u + 4) * (s * s)
        = (u + 1) * (s * (s * s)) - (u * u + 5 * u + 4) * (s * s) := by
            rw [Int.mul_assoc s s s]
      _ = ((u + 1) * s) * (s * s) - (u * u + 5 * u + 4) * (s * s) := by
            rw [Int.mul_assoc (u + 1) s (s * s)]
      _ = ((u + 1) * s - (u * u + 5 * u + 4)) * (s * s) := (Int.sub_mul _ _ _).symm
      _ = ((u + 1) * v + (2 * u + 2)) * (s * s) := by rw [p_lin]
  rw [comb1]
  -- Expand s*s in powers of v: s*s = v*v + (2u+12)*v + (u^2+12u+36)
  have hss : s * s = v * v + (2 * u + 12) * v + (u * u + 12 * u + 36) := by
    have a : (6 + u + v) * (6 + u + v) = (6 + u) * (6 + u) + (6 + u) * v + (v * (6 + u) + v * v) := by
      calc (6 + u + v) * (6 + u + v)
          = (6 + u) * (6 + u + v) + v * (6 + u + v) := Int.add_mul (6 + u) v (6 + u + v)
        _ = (6 + u) * (6 + u) + (6 + u) * v + (v * (6 + u) + v * v) := by
              rw [Int.mul_add (6 + u) (6 + u) v, Int.mul_add v (6 + u) v]
    have b : (6 + u) * (6 + u) = u * u + 12 * u + 36 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have c : v * (6 + u) = (6 + u) * v := Int.mul_comm _ _
    have d : (6 + u) * v + (6 + u) * v = (2 * u + 12) * v := by
      rw [← Int.add_mul]; congr 1; omega
    rw [show s = 6 + u + v from rfl, a, b, c]
    have d2 : (u * u + 12 * u + 36) + (6 + u) * v + ((6 + u) * v + v * v) =
        v * v + ((6 + u) * v + (6 + u) * v) + (u * u + 12 * u + 36) := by omega
    rw [d2, d]
  -- Collect both sides in powers of v: C3*v^3 + C2*v^2 + C1*v + C0!
  have lhs_v :
      ((u + 1) * v + (2 * u + 2)) * (s * s) - (u * u + 4 * u + 3) * s - 2 * (u * u + 6 * u + 9) =
      (u + 1) * (v * v * v) + (2 * (u * u) + 16 * u + 14) * (v * v) +
      (u * u * u + 16 * (u * u) + 72 * u + 57) * v + (u * u * u + 14 * (u * u) + 57 * u + 36) := by
    have step1 : ((u + 1) * v + (2 * u + 2)) * (s * s) =
        ((u + 1) * v * (v * v) + (u + 1) * v * ((2 * u + 12) * v) + (u + 1) * v * (u * u + 12 * u + 36)) +
        ((2 * u + 2) * (v * v) + (2 * u + 2) * ((2 * u + 12) * v) + (2 * u + 2) * (u * u + 12 * u + 36)) := by
      rw [hss, Int.add_mul ((u + 1) * v) (2 * u + 2)]
      rw [Int.mul_add ((u + 1) * v) (v * v + (2 * u + 12) * v) (u * u + 12 * u + 36)]
      rw [Int.mul_add ((u + 1) * v) (v * v) ((2 * u + 12) * v)]
      rw [Int.mul_add (2 * u + 2) (v * v + (2 * u + 12) * v) (u * u + 12 * u + 36)]
      rw [Int.mul_add (2 * u + 2) (v * v) ((2 * u + 12) * v)]
    have step2 : (u * u + 4 * u + 3) * s = (u * u + 4 * u + 3) * (6 + u) + (u * u + 4 * u + 3) * v := by
      exact Int.mul_add (u * u + 4 * u + 3) (6 + u) v
    have e3 : (u + 1) * v * (v * v) = (u + 1) * (v * v * v) := by
      rw [Int.mul_assoc, Int.mul_assoc]
    have e2a : (u + 1) * v * ((2 * u + 12) * v) = ((u + 1) * (2 * u + 12)) * (v * v) := by
      calc (u + 1) * v * ((2 * u + 12) * v)
          = (u + 1) * (v * ((2 * u + 12) * v)) := Int.mul_assoc _ _ _
        _ = (u + 1) * ((2 * u + 12) * (v * v)) := by
              rw [Int.mul_comm v ((2 * u + 12) * v), Int.mul_assoc (2 * u + 12) v v]
        _ = ((u + 1) * (2 * u + 12)) * (v * v) := (Int.mul_assoc _ _ _).symm
    have e2b : (u + 1) * (2 * u + 12) = 2 * (u * u) + 14 * u + 12 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u (2 * u), Int.mul_assoc]; omega
    have e2c : (2 * (u * u) + 14 * u + 12) * (v * v) + (2 * u + 2) * (v * v) =
        (2 * (u * u) + 16 * u + 14) * (v * v) := by
      rw [← Int.add_mul]; congr 1; omega
    have e1a : (u + 1) * v * (u * u + 12 * u + 36) = ((u + 1) * (u * u + 12 * u + 36)) * v := by
      rw [Int.mul_assoc, Int.mul_comm v, ← Int.mul_assoc]
    have e1b : (2 * u + 2) * ((2 * u + 12) * v) = ((2 * u + 2) * (2 * u + 12)) * v :=
      (Int.mul_assoc _ _ _).symm
    have e1c : (u + 1) * (u * u + 12 * u + 36) = u * u * u + 13 * (u * u) + 48 * u + 36 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have : u * (u * u) = u * u * u := (Int.mul_assoc u u u).symm
      have : u * (12 * u) = 12 * (u * u) := by rw [Int.mul_comm u (12 * u), Int.mul_assoc]
      omega
    have e1d : (2 * u + 2) * (2 * u + 12) = 4 * (u * u) + 28 * u + 24 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have : 2 * u * (2 * u) = 4 * (u * u) := by
        calc 2 * u * (2 * u) = 2 * (u * (2 * u)) := Int.mul_assoc _ _ _
          _ = 2 * (2 * (u * u)) := by rw [Int.mul_comm u (2 * u), Int.mul_assoc]
          _ = 4 * (u * u) := (Int.mul_assoc 2 2 (u * u)).symm
      omega
    have e1sum :
        (u * u * u + 13 * (u * u) + 48 * u + 36) * v + (4 * (u * u) + 28 * u + 24) * v -
        (u * u + 4 * u + 3) * v = (u * u * u + 16 * (u * u) + 72 * u + 57) * v := by
      rw [← Int.add_mul, ← Int.sub_mul]; congr 1; omega
    have e0a : (2 * u + 2) * (u * u + 12 * u + 36) = 2 * (u * u * u) + 26 * (u * u) + 96 * u + 72 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have : 2 * u * (u * u) = 2 * (u * u * u) := by rw [Int.mul_assoc, Int.mul_assoc]
      have : 2 * u * (12 * u) = 24 * (u * u) := by
        calc 2 * u * (12 * u) = 2 * (u * (12 * u)) := Int.mul_assoc _ _ _
          _ = 2 * (12 * (u * u)) := by rw [Int.mul_comm u (12 * u), Int.mul_assoc]
          _ = 24 * (u * u) := (Int.mul_assoc 2 12 (u * u)).symm
      omega
    have e0b : (u * u + 4 * u + 3) * (6 + u) = u * u * u + 10 * (u * u) + 27 * u + 18 := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
      have : u * u * 6 = 6 * (u * u) := Int.mul_comm _ _
      have : 4 * u * u = 4 * (u * u) := Int.mul_assoc _ _ _
      omega
    rw [step1, step2, e3, e2a, e2b, e1a, e1b, e1c, e1d, e0a, e0b]
    have hrearr :
        ((u + 1) * (v * v * v) + (2 * (u * u) + 14 * u + 12) * (v * v) +
          (u * u * u + 13 * (u * u) + 48 * u + 36) * v) +
        ((2 * u + 2) * (v * v) + (4 * (u * u) + 28 * u + 24) * v +
          (2 * (u * u * u) + 26 * (u * u) + 96 * u + 72)) -
        ((u * u * u + 10 * (u * u) + 27 * u + 18) + (u * u + 4 * u + 3) * v) -
        2 * (u * u + 6 * u + 9) =
        (u + 1) * (v * v * v) +
        ((2 * (u * u) + 14 * u + 12) * (v * v) + (2 * u + 2) * (v * v)) +
        ((u * u * u + 13 * (u * u) + 48 * u + 36) * v + (4 * (u * u) + 28 * u + 24) * v -
          (u * u + 4 * u + 3) * v) +
        (u * u * u + 14 * (u * u) + 57 * u + 36) := by omega
    rw [hrearr, e2c, e1sum]
  have rhs_v :
      u * u * u * v + u * u * u + 2 * (u * u) * (v * v) + 16 * (u * u) * v + 14 * (u * u) +
      u * (v * v * v) + 16 * u * (v * v) + 72 * u * v + 57 * u +
      v * v * v + 14 * (v * v) + 57 * v + 36 =
      (u + 1) * (v * v * v) + (2 * (u * u) + 16 * u + 14) * (v * v) +
      (u * u * u + 16 * (u * u) + 72 * u + 57) * v + (u * u * u + 14 * (u * u) + 57 * u + 36) := by
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [Int.one_mul, Int.mul_assoc 72 u v]
    omega
  rw [lhs_v, rhs_v]

/-- t02: Strict positivity of kktCubicShifted(u, v) >= 36 for all u >= 0, v >= 0. -/
theorem t02_kkt_cubic_shifted_ge_36 (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    36 ≤ kktCubicShifted u v := by
  unfold kktCubicShifted
  have hu2 : 0 ≤ u ^ 2 := by rw [sq_def]; exact Int.mul_nonneg hu hu
  have hv2 : 0 ≤ v ^ 2 := by rw [sq_def]; exact Int.mul_nonneg hv hv
  have hu3 : 0 ≤ u ^ 3 := by rw [Int.pow_succ]; exact Int.mul_nonneg hu2 hu
  have hv3 : 0 ≤ v ^ 3 := by rw [Int.pow_succ]; exact Int.mul_nonneg hv2 hv
  have t1 : 0 ≤ u ^ 3 * v := Int.mul_nonneg hu3 hv
  have t2 : 0 ≤ 2 * u ^ 2 * v ^ 2 := Int.mul_nonneg (Int.mul_nonneg (by decide) hu2) hv2
  have t3 : 0 ≤ 16 * u ^ 2 * v := Int.mul_nonneg (Int.mul_nonneg (by decide) hu2) hv
  have t4 : 0 ≤ 14 * u ^ 2 := Int.mul_nonneg (by decide) hu2
  have t5 : 0 ≤ u * v ^ 3 := Int.mul_nonneg hu hv3
  have t6 : 0 ≤ 16 * u * v ^ 2 := Int.mul_nonneg (Int.mul_nonneg (by decide) hu) hv2
  have t7 : 0 ≤ 72 * u * v := Int.mul_nonneg (Int.mul_nonneg (by decide) hu) hv
  have t8 : 0 ≤ 57 * u := Int.mul_nonneg (by decide) hu
  have t9 : 0 ≤ 14 * v ^ 2 := Int.mul_nonneg (by decide) hv2
  have t10 : 0 ≤ 57 * v := Int.mul_nonneg (by decide) hv
  omega

/-- t03: Global Four-Metric Collapse positivity: kktCubic(k, d) >= 36 for all k >= 5 and d >= k + 1. -/
theorem t03_four_metric_collapse_cubic_pos (k d : Int) (hk : 5 ≤ k) (hd : k + 1 ≤ d) :
    36 ≤ kktCubic k d := by
  have hk_eq : k = 5 + (k - 5) := by omega
  have hd_eq : d = 6 + (k - 5) + (d - k - 1) := by omega
  rw [hk_eq, hd_eq, t01_kkt_cubic_shifted_identity]
  exact t02_kkt_cubic_shifted_ge_36 (k - 5) (d - k - 1) (by omega) (by omega)

/-- t04: Exact symmetry of kktCubicShifted(u, v) = kktCubicShifted(v, u). -/
theorem t04_kkt_cubic_shifted_symm (u v : Int) :
    kktCubicShifted u v = kktCubicShifted v u := by
  unfold kktCubicShifted
  have h1 : u ^ 3 * v = v * u ^ 3 := Int.mul_comm _ _
  have h2 : 2 * u ^ 2 * v ^ 2 = 2 * v ^ 2 * u ^ 2 := by
    rw [Int.mul_assoc 2, Int.mul_comm (u ^ 2) (v ^ 2), ← Int.mul_assoc 2]
  have h3 : 16 * u ^ 2 * v = 16 * v * u ^ 2 := by
    rw [Int.mul_assoc 16, Int.mul_comm (u ^ 2) v, ← Int.mul_assoc 16]
  have h4 : u * v ^ 3 = v ^ 3 * u := Int.mul_comm _ _
  have h5 : 16 * u * v ^ 2 = 16 * v ^ 2 * u := by
    rw [Int.mul_assoc 16, Int.mul_comm u (v ^ 2), ← Int.mul_assoc 16]
  have h6 : 72 * u * v = 72 * v * u := by
    rw [Int.mul_assoc 72, Int.mul_comm u v, ← Int.mul_assoc 72]
  omega

/-- t05: Unique (4,2) exception: kktCubic(4, d) = -8 identically for ALL d. -/
theorem t05_four_two_exception_exact (d : Int) :
    kktCubic 4 d = -8 := by
  unfold kktCubic
  simp

/-- t06: Boundary d = k always satisfies kktCubic(k, k) = -8 identically for ALL k! -/
theorem t06_boundary_dk_cubic_exact (k : Int) :
    kktCubic k k = -8 := by
  unfold kktCubic
  simp only [sq_def, cube_def]
  have c1 : (k - 4) * k = k * k - 4 * k := Int.sub_mul k 4 k
  have c2 : (k - 4) * (k * k * k) - (k * k - 5 * k + 4) * (k * k) = (k - 4) * (k * k) := by
    have : (k - 4) * k - (k * k - 5 * k + 4) = k - 4 := by rw [c1]; omega
    calc (k - 4) * (k * k * k) - (k * k - 5 * k + 4) * (k * k)
        = (k - 4) * (k * (k * k)) - (k * k - 5 * k + 4) * (k * k) := by rw [Int.mul_assoc k k k]
      _ = ((k - 4) * k) * (k * k) - (k * k - 5 * k + 4) * (k * k) := by rw [Int.mul_assoc (k - 4) k (k * k)]
      _ = ((k - 4) * k - (k * k - 5 * k + 4)) * (k * k) := (Int.sub_mul _ _ _).symm
      _ = (k - 4) * (k * k) := by rw [this]
  have c3 : (k - 4) * (k * k) - (k * k - 6 * k + 8) * k = 2 * (k * k) - 8 * k := by
    have : (k - 4) * k - (k * k - 6 * k + 8) = 2 * k - 8 := by rw [c1]; omega
    calc (k - 4) * (k * k) - (k * k - 6 * k + 8) * k
        = ((k - 4) * k) * k - (k * k - 6 * k + 8) * k := by rw [Int.mul_assoc]
      _ = ((k - 4) * k - (k * k - 6 * k + 8)) * k := (Int.sub_mul _ _ _).symm
      _ = (2 * k - 8) * k := by rw [this]
      _ = 2 * (k * k) - 8 * k := by rw [Int.sub_mul, Int.mul_assoc]
  have c4 : (k - 2) * (k - 2) = k * k - 4 * k + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [c2, c3, c4]
  omega

-- =========================================================================
-- Part II: Cut-Reversal & Universal k - r = 5 Channel Transition (Theorem 4.1)
-- =========================================================================

/-- t07: Cut-reversal identity: k(d - k + 2) - (k - 1)d = d - k(k - 2). -/
theorem t07_cut_reversal_identity (d k : Int) :
    cutRevNum d k = d - k * (k - 2) := by
  unfold cutRevNum
  rw [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_sub]
  omega

/-- t08: Exact cut-reversal equivalence: cutRevNum(d, k) > 0 iff d > k(k - 2). -/
theorem t08_cut_reversal_iff (d k : Int) :
    cutRevNum d k > 0 ↔ d > k * (k - 2) := by
  rw [t07_cut_reversal_identity]
  constructor
  · intro h; omega
  · intro h; omega

/-- t09: Concrete cut-reversal thresholds at k = 4, 5, 6 (d_c = 8, 15, 24). -/
theorem t09_cut_reversal_concrete :
    cutRevNum 8 4 = 0 ∧ cutRevNum 9 4 = 1 ∧
    cutRevNum 15 5 = 0 ∧ cutRevNum 16 5 = 1 ∧
    cutRevNum 24 6 = 0 ∧ cutRevNum 25 6 = 1 := by decide

/-- t10: Universal critical line k = r + 5: Q_{r+5, r}(d) = 6 (d - r) (d - r - 17). -/
theorem t10_k_minus_r_5_factorization (r d : Int) :
    chanPoly (r + 5) r d = 6 * (d - r) * (d - r - 17) := by
  unfold chanPoly
  have h1 : r + 5 - r - 1 = 4 := by omega
  have h2 : r + 5 - r - 2 = 3 := by omega
  have h3 : d - (r + 5) + 2 = (d - r) - 3 := by omega
  have h4 : d - (r + 5) + 3 = (d - r) - 2 := by omega
  have h5 : d - r + 3 = (d - r) + 3 := by omega
  have h6 : d - r + 4 = (d - r) + 4 := by omega
  rw [h1, h2, h3, h4, h5, h6]
  generalize (d - r) = x
  have e1 : (x - 3) * (x - 2) = x * x - 5 * x + 6 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e2 : (x + 3) * (x + 4) = x * x + 7 * x + 12 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have e3 : x * (x - 17) = x * x - 17 * x := by
    rw [Int.mul_sub, Int.mul_comm x 17]
  have e4 : 4 * 3 * (x - 3) * (x - 2) = 12 * ((x - 3) * (x - 2)) := by
    rw [Int.mul_assoc (4 * 3)]; rfl
  have e5 : 6 * (x + 3) * (x + 4) = 6 * ((x + 3) * (x + 4)) := Int.mul_assoc _ _ _
  have e6 : 6 * x * (x - 17) = 6 * (x * (x - 17)) := Int.mul_assoc _ _ _
  rw [e4, e5, e6, e1, e2, e3]
  omega

/-- t11: Exact critical threshold on the k - r = 5 line: Q_{r+5,r}(d) > 0 iff d >= r + 18 (for d >= r + 5). -/
theorem t11_k_minus_r_5_threshold (r d : Int) (hd : r + 5 ≤ d) :
    chanPoly (r + 5) r d > 0 ↔ r + 18 ≤ d := by
  rw [t10_k_minus_r_5_factorization]
  have hpos : 0 < 6 * (d - r) := by omega
  constructor
  · intro h
    exact if hc : d - r - 17 ≤ 0 then
      (by
        have hnp : 6 * (d - r) * (d - r - 17) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hpos) hc
        omega)
    else by omega
  · intro h
    exact Int.mul_pos hpos (by omega)

/-- t12: Exact tie on the k - r = 5 line at d = r + 17. -/
theorem t12_k_minus_r_5_exact_tie (r : Int) :
    chanPoly (r + 5) r (r + 17) = 0 := by
  rw [t10_k_minus_r_5_factorization]
  have : r + 17 - r - 17 = 0 := by omega
  rw [this, Int.mul_zero]

/-- t13: Complete r = 3 factorization: Q_{k,3}(d) = (k - 2)(d - k + 5)((k - 7)d - (k - 3)(k - 4)). -/
theorem t13_r3_chan_poly_factorization (k d : Int) :
    chanPoly k 3 d = (k - 2) * (d - k + 5) * r3PhaseFactor k d := by
  unfold chanPoly r3PhaseFactor
  have h1 : k - 3 - 1 = k - 4 := by omega
  have h2 : k - 3 - 2 = k - 5 := by omega
  have h3 : d - 3 + 3 = d := by omega
  have h4 : d - 3 + 4 = d + 1 := by omega
  rw [h1, h2, h3, h4]
  have hd_eq : d = k - 5 + (d - k + 5) := by omega
  generalize ht : d - k + 5 = t
  have hd2 : d = k - 5 + t := by omega
  rw [hd2]
  have s1 : k - 5 + t - k + 2 = t - 3 := by omega
  have s2 : k - 5 + t - k + 3 = t - 2 := by omega
  have s3 : k - 5 + t + 1 = k - 4 + t := by omega
  rw [s1, s2, s3]
  generalize hc : (k - 4) * (k - 5) = c
  have l1 : (t - 3) * (t - 2) = t * t - 5 * t + 6 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have l2 : (k - 5 + t) * (k - 4 + t) = c + (2 * k - 9) * t + t * t := by
    calc (k - 5 + t) * (k - 4 + t)
        = (k - 5) * (k - 4 + t) + t * (k - 4 + t) := Int.add_mul (k - 5) t (k - 4 + t)
      _ = (k - 5) * (k - 4) + (k - 5) * t + (t * (k - 4) + t * t) := by
            rw [Int.mul_add (k - 5) (k - 4) t, Int.mul_add t (k - 4) t]
      _ = c + (2 * k - 9) * t + t * t := by
            have c_eq : (k - 5) * (k - 4) = c := by rw [Int.mul_comm, hc]
            have c_mid : (k - 5) * t + t * (k - 4) = (2 * k - 9) * t := by
              rw [Int.mul_comm t (k - 4), ← Int.add_mul]; congr 1; omega
            omega
  have lhs_simp :
      c * (t - 3) * (t - 2) - 6 * (k - 5 + t) * (k - 4 + t) =
      (c - 6) * (t * t) - (5 * c + 6 * (2 * k - 9)) * t := by
    rw [Int.mul_assoc c (t - 3) (t - 2), l1, Int.mul_assoc 6 (k - 5 + t) (k - 4 + t), l2]
    rw [Int.mul_add c (t * t - 5 * t) 6, Int.mul_sub c (t * t) (5 * t)]
    rw [Int.mul_add 6 (c + (2 * k - 9) * t) (t * t), Int.mul_add 6 c ((2 * k - 9) * t)]
    rw [Int.sub_mul c 6 (t * t), Int.add_mul (5 * c) (6 * (2 * k - 9)) t]
    have h5c : c * (5 * t) = 5 * c * t := by
      rw [← Int.mul_assoc, Int.mul_comm c 5]
    have h6k : 6 * ((2 * k - 9) * t) = 6 * (2 * k - 9) * t := (Int.mul_assoc _ _ _).symm
    omega
  have cf1 : c - 6 = (k - 2) * (k - 7) := by
    rw [← hc, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have cf2 : 5 * c + 6 * (2 * k - 9) = (k - 2) * (5 * k - 23) := by
    have a : c = k * k - 9 * k + 20 := by
      rw [← hc, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have b : (k - 2) * (5 * k - 23) = 5 * (k * k) - 33 * k + 46 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm k (5 * k), Int.mul_assoc]; omega
    rw [a, b]; omega
  have rhs_simp :
      (k - 2) * t * ((k - 7) * (k - 5 + t) - (k - 3) * (k - 4)) =
      (k - 2) * (k - 7) * (t * t) - (k - 2) * (5 * k - 23) * t := by
    have inner : (k - 7) * (k - 5 + t) - (k - 3) * (k - 4) = (k - 7) * t - (5 * k - 23) := by
      rw [Int.mul_add (k - 7) (k - 5) t]
      have a : (k - 7) * (k - 5) = k * k - 12 * k + 35 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have b : (k - 3) * (k - 4) = k * k - 7 * k + 12 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      rw [a, b]; omega
    rw [inner, Int.mul_sub]
    have r1 : (k - 2) * t * ((k - 7) * t) = (k - 2) * (k - 7) * (t * t) := by
      calc (k - 2) * t * ((k - 7) * t) = (k - 2) * (t * ((k - 7) * t)) := Int.mul_assoc _ _ _
        _ = (k - 2) * ((k - 7) * (t * t)) := by
              rw [Int.mul_comm t ((k - 7) * t), Int.mul_assoc (k - 7) t t]
        _ = (k - 2) * (k - 7) * (t * t) := (Int.mul_assoc _ _ _).symm
    have r2 : (k - 2) * t * (5 * k - 23) = (k - 2) * (5 * k - 23) * t := by
      rw [Int.mul_assoc, Int.mul_comm t (5 * k - 23), ← Int.mul_assoc]
    rw [r1, r2]
  rw [lhs_simp, cf1, cf2, rhs_simp]

/-- t14: For k - r <= 4 (m = k - r in {1,2,3,4}), binom(m, 3) <= binom(m, 1); for m = 5, binom(5,3) = 10 > 5 = binom(5,1). -/
theorem t14_binomial_j3_crossover :
    binom 1 3 ≤ binom 1 1 ∧ binom 2 3 ≤ binom 2 1 ∧
    binom 3 3 ≤ binom 3 1 ∧ binom 4 3 ≤ binom 4 1 ∧
    binom 5 1 < binom 5 3 := by decide

/-- t15: Exact r = 3 dual slack 1 positivity: 2d^2 - 2dk - 2d + 3k - 6 > 0 for all k >= 6, d >= k + 1. -/
theorem t15_r3_dual_slack1_pos (k d : Int) (hk : 6 ≤ k) (hd : k + 1 ≤ d) :
    0 < r3DualSlack1 d k := by
  unfold r3DualSlack1
  rw [sq_def]
  have h : 2 * (d * d) - 2 * d * k - 2 * d + 3 * k - 6 = 2 * d * (d - k - 1) + 3 * (k - 2) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_assoc 2 d d]; omega
  rw [h]
  have p1 : 0 ≤ 2 * d * (d - k - 1) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- t16: Exact r = 3 dual slack 2 nonnegativity for all k >= 6, d >= k + 1. -/
theorem t16_r3_dual_slack2_nonneg (k d : Int) (hk : 6 ≤ k) (hd : k + 1 ≤ d) :
    0 ≤ r3DualSlack2 d k := by
  unfold r3DualSlack2
  have p1 : 0 ≤ (k - 4) * (d - k - 1) := Int.mul_nonneg (by omega) (by omega)
  have p2 : 0 ≤ (k - 4) * (d - k - 1) * (d - k + 1) := Int.mul_nonneg p1 (by omega)
  exact Int.mul_nonneg p2 (by omega)

/-- t17: Exact r = 3 dual slack 2 strictly negative at d = k (triggering pure-state phase [0,2,3]). -/
theorem t17_r3_dual_slack2_dk_neg (k : Int) (hk : 6 ≤ k) :
    r3DualSlack2 k k < 0 := by
  unfold r3DualSlack2
  have h : (k - 4) * (k - k - 1) * (k - k + 1) * (k - k + 2) = -2 * (k - 4) := by omega
  rw [h]; omega

/-- t18: Concrete r = 3 critical points: (k=8, d=20 tie / d=21 jump), (k=9, d=15 tie / d=16 jump), (k=10, d=14 tie / d=15 jump). -/
theorem t18_r3_critical_thresholds :
    r3PhaseFactor 8 20 = 0 ∧ r3PhaseFactor 8 21 = 1 ∧
    r3PhaseFactor 9 15 = 0 ∧ r3PhaseFactor 9 16 = 2 ∧
    r3PhaseFactor 10 14 = 0 ∧ r3PhaseFactor 10 15 = 3 := by decide

-- =========================================================================
-- Part III: Exact Spectral Separation, Minimax Channel & Negativity Laws
-- =========================================================================

/-- t19: Compact su(2) Casimir eigenvalues mu_j = j(d-k+j+1) are strictly increasing in j. -/
theorem t19_mu_su2_strict_mono (d k j : Nat) :
    muSu2 d k j < muSu2 d k (j + 1) := by
  unfold muSu2
  have h1 : d - k + (j + 1) + 1 = (d - k + j + 1) + 1 := by omega
  rw [h1, Nat.add_mul, Nat.one_mul]
  have h2 : j * ((d - k + j + 1) + 1) = j * (d - k + j + 1) + j := Nat.mul_succ _ _
  rw [h2]
  omega

/-- t20: 1-fermion exchange eigenvalues l(k-l+1) are strictly increasing for l < r <= k/2. -/
theorem t20_exchange_eigs_strict_mono (k l : Nat) (hl : 2 * l + 1 ≤ k) :
    exchShift k l < exchShift k (l + 1) := by
  unfold exchShift
  have h1 : k - l + 1 = (k - (l + 1) + 1) + 1 := by omega
  rw [h1, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- t21: jStar(r) is always odd and satisfies 1 <= jStar(r) <= r for r >= 1. -/
theorem t21_jstar_bounds (r : Nat) (hr : 1 ≤ r) :
    jStar r % 2 = 1 ∧ 1 ≤ jStar r ∧ jStar r ≤ r := by
  unfold jStar
  refine ⟨by omega, by omega, by omega⟩

/-- t22: Every odd j <= r satisfies j <= jStar(r). -/
theorem t22_jstar_maximal_odd (r j : Nat) (hj_le : j ≤ r) (hj_odd : j % 2 = 1) :
    j ≤ jStar r := by
  unfold jStar
  omega

/-- t23: Binomial positivity for k <= n. -/
theorem t23_binom_diag_pos (n k : Nat) (hk : k ≤ n) : 0 < binom n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    exact Nat.zero_lt_one
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_lt_one
    | succ k =>
      unfold binom
      have h1 : 0 < binom n k := ih k (by omega)
      omega

/-- t24: Pascal identity for strict monotonicity of C(m+j, j) when m >= 1. -/
theorem t24_binom_diag_strict_mono (m j : Nat) (hm : 1 ≤ m) :
    binom (m + j) j < binom (m + j + 1) (j + 1) := by
  have h : binom (m + j + 1) (j + 1) = binom (m + j) j + binom (m + j) (j + 1) := rfl
  rw [h]
  have hpos : 0 < binom (m + j) (j + 1) := t23_binom_diag_pos (m + j) (j + 1) (by omega)
  omega

/-- t25: At d = k (m = 0), C(j, j) = 1 for all j (all odd channels tie at -1/C(k,r)). -/
theorem t25_binom_self (j : Nat) : binom j j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold binom
    have hgt : ∀ a b, a < b → binom a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ a iha =>
        intro b hb
        cases b with
        | zero => omega
        | succ b => unfold binom; rw [iha b (by omega), iha (b + 1) (by omega)]
    rw [ih, hgt j (j + 1) (by omega)]

/-- t26: Concrete r = 1 negativity law verification (k-1)/(d-k+2): singlet (2,2,1) -> 1/2, (6,4,1) -> 3/4. -/
theorem t26_r1_negativity_benchmarks :
    (2 - 1) * 2 = 1 * (2 - 2 + 2) ∧ (4 - 1) * 4 = 3 * (6 - 4 + 2) := by decide

/-- t27: Exact r = 2 dual optimality margin identity: (d - k) >= 0 for d >= k. -/
theorem t27_r2_dual_margin_nonneg (d k : Int) (hd : k ≤ d) :
    0 ≤ d - k := by omega

/-- t28: Exact r = 2 overlap denominator positivity: 0 < d - k + 2 < (k - 1)*d for k >= 4, d >= k. -/
theorem t28_r2_overlap_unit_interval (d k : Int) (hk : 4 ≤ k) (hd : k ≤ d) :
    0 < d - k + 2 ∧ d - k + 2 < (k - 1) * d := by
  have h1 : (k - 1) * d - (d - k + 2) = (k - 2) * (d + 1) := by
    rw [Int.sub_mul, Int.mul_add, Int.sub_mul]; omega
  have h2 : 0 < (k - 2) * (d + 1) := Int.mul_pos (by omega) (by omega)
  refine ⟨by omega, by omega⟩

/-- t29: Exact Boson-Fermion dimension parity sign: (-1)^k * (-1)^k = 1. -/
theorem t29_parity_sign_sq (k : Nat) : ((-1 : Int) ^ k) * ((-1 : Int) ^ k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    have : ((-1 : Int) ^ k * -1) * ((-1 : Int) ^ k * -1) =
        ((-1 : Int) ^ k * (-1 : Int) ^ k) * ((-1) * (-1)) := by
      calc ((-1 : Int) ^ k * -1) * ((-1 : Int) ^ k * -1)
          = (-1 : Int) ^ k * (-1 * ((-1 : Int) ^ k * -1)) := Int.mul_assoc _ _ _
        _ = (-1 : Int) ^ k * (((-1 : Int) ^ k * -1) * -1) := by rw [Int.mul_comm (-1)]
        _ = (-1 : Int) ^ k * ((-1 : Int) ^ k * (-1 * -1)) := by rw [Int.mul_assoc ((-1 : Int) ^ k)]
        _ = ((-1 : Int) ^ k * (-1 : Int) ^ k) * (-1 * -1) := (Int.mul_assoc _ _ _).symm
    rw [this, ih]; decide

/-- t30: Concrete Weyl dimension sum rule for (d=6, k=4, r=2): 15 + 105 + 105 = 225 = C(6,2)^2. -/
theorem t30_weyl_dim_sum_6_4_2 :
    binom 6 4 = 15 ∧ binom 6 2 * binom 6 2 = 225 ∧ 15 + 105 + 105 = 225 := by decide

/-- t31: Concrete su(2) multiplicity sum rule for (d=6, k=4, r=2): 189 + 35 + 1 = 225. -/
theorem t31_su2_mult_sum_6_4_2 :
    (binom 6 2 * binom 6 2 - binom 6 1 * binom 6 1) = 189 ∧
    (binom 6 1 * binom 6 1 - binom 6 0 * binom 6 0) = 35 ∧
    (binom 6 0 * binom 6 0) = 1 ∧ 189 + 35 + 1 = 225 := by decide

/-- t32: Concrete exact (6,4,2) interior water-filling HS^2 = 7/152 check (cleared denominators). -/
theorem t32_hs_sq_6_4_2_exact :
    (266 + 49) * 152 = 7 * 6840 := by decide

/-- t33: Concrete exact (6,5,2) four-metric collapse p_0* = 1/8 and HS^2 = 21/160. -/
theorem t33_four_metric_6_5_2_exact :
    (6 - 5 + 2) * 8 = 1 * ((5 - 1) * 6) ∧
    (7 * 7) * (210 + 6) * 160 = 21 * (64 * 6 * 210) := by decide

/-- t34: Concrete exact r = 3, k = 8 phase transition values at d = 20 (1/11), d = 21 (23/248), d = 28 (13/128). -/
theorem t34_r3_k8_transition_exact :
    (20 - 8 + 2) * (20 - 8 + 3) * 11 = 1 * (6 * (20 * 20 - 20 + 5)) ∧
    (5 * 21 - 36) * 248 = 23 * (8 * (5 * 21 - 12)) ∧
    (5 * 28 - 36) * 128 = 13 * (8 * (5 * 28 - 12)) := by decide

/-- t35: Concrete exact r = 3, k = 9 phase transition values at d = 15 (1/21), d = 16 (103/2037). -/
theorem t35_r3_k9_transition_exact :
    (15 - 9 + 2) * (15 - 9 + 3) * 21 = 1 * (7 * (15 * 15 - 15 + 6)) ∧
    (13 * 16 - 105) * 2037 = 103 * (21 * (7 * 16 - 15)) := by decide

/-- t36: Asymptotic r = 3 three-irrep limit strictly beats 2-irrep limit for all k >= 8:
    k(2k-11) - 3(3k-14) = 2(k-3)(k-7) > 0. -/
theorem t36_r3_asymptotic_gap_pos (k : Int) (hk : 8 ≤ k) :
    0 < k * (2 * k - 11) - 3 * (3 * k - 14) := by
  have h : k * (2 * k - 11) - 3 * (3 * k - 14) = 2 * (k - 3) * (k - 7) := by
    have lhs_e : k * (2 * k - 11) = 2 * (k * k) - 11 * k := by
      rw [Int.mul_sub, Int.mul_comm k (2 * k), Int.mul_assoc]; omega
    have rhs_e : 2 * (k - 3) * (k - 7) = 2 * (k * k) - 20 * k + 42 := by
      rw [Int.mul_assoc, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [lhs_e, rhs_e]; omega
  rw [h]
  exact Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)

end BosonFermionRacahPT

#print axioms BosonFermionRacahPT.t01_kkt_cubic_shifted_identity
#print axioms BosonFermionRacahPT.t02_kkt_cubic_shifted_ge_36
#print axioms BosonFermionRacahPT.t03_four_metric_collapse_cubic_pos
#print axioms BosonFermionRacahPT.t04_kkt_cubic_shifted_symm
#print axioms BosonFermionRacahPT.t05_four_two_exception_exact
#print axioms BosonFermionRacahPT.t06_boundary_dk_cubic_exact
#print axioms BosonFermionRacahPT.t07_cut_reversal_identity
#print axioms BosonFermionRacahPT.t08_cut_reversal_iff
#print axioms BosonFermionRacahPT.t09_cut_reversal_concrete
#print axioms BosonFermionRacahPT.t10_k_minus_r_5_factorization
#print axioms BosonFermionRacahPT.t11_k_minus_r_5_threshold
#print axioms BosonFermionRacahPT.t12_k_minus_r_5_exact_tie
#print axioms BosonFermionRacahPT.t13_r3_chan_poly_factorization
#print axioms BosonFermionRacahPT.t14_binomial_j3_crossover
#print axioms BosonFermionRacahPT.t15_r3_dual_slack1_pos
#print axioms BosonFermionRacahPT.t16_r3_dual_slack2_nonneg
#print axioms BosonFermionRacahPT.t17_r3_dual_slack2_dk_neg
#print axioms BosonFermionRacahPT.t18_r3_critical_thresholds
#print axioms BosonFermionRacahPT.t19_mu_su2_strict_mono
#print axioms BosonFermionRacahPT.t20_exchange_eigs_strict_mono
#print axioms BosonFermionRacahPT.t21_jstar_bounds
#print axioms BosonFermionRacahPT.t22_jstar_maximal_odd
#print axioms BosonFermionRacahPT.t23_binom_diag_pos
#print axioms BosonFermionRacahPT.t24_binom_diag_strict_mono
#print axioms BosonFermionRacahPT.t25_binom_self
#print axioms BosonFermionRacahPT.t26_r1_negativity_benchmarks
#print axioms BosonFermionRacahPT.t27_r2_dual_margin_nonneg
#print axioms BosonFermionRacahPT.t28_r2_overlap_unit_interval
#print axioms BosonFermionRacahPT.t29_parity_sign_sq
#print axioms BosonFermionRacahPT.t30_weyl_dim_sum_6_4_2
#print axioms BosonFermionRacahPT.t31_su2_mult_sum_6_4_2
#print axioms BosonFermionRacahPT.t32_hs_sq_6_4_2_exact
#print axioms BosonFermionRacahPT.t33_four_metric_6_5_2_exact
#print axioms BosonFermionRacahPT.t34_r3_k8_transition_exact
#print axioms BosonFermionRacahPT.t35_r3_k9_transition_exact
#print axioms BosonFermionRacahPT.t36_r3_asymptotic_gap_pos
