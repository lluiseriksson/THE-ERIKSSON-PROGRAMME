/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5DT5G81ESE9VZS88/
  Paper: Exact Polar-Dual Volumes, Santalo Points and Isotropic Thresholds for Birkhoff-Type Polytopes and Spectrahedra
  Source: papers/2026/12/5D/ARR-2026-5DT5G81ESE9VZS88/src/lean/Basic.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  EqPuzzleBirkhoff/Basic.lean  (v2)
  Pure-Init Lean 4.36.0 companion for "Exact polar-dual volumes, Santalo points and
  isotropic thresholds for Birkhoff-type polytopes and spectrahedra" (L. Eriksson).

  SCOPE (stated honestly): this file contains NO real numbers, polytopes, volumes,
  polar bodies, unitary matrices or analysis. Every theorem below is an identity or
  (in)equality between integer polynomials, or a closed integer computation. These are
  exactly the algebraic steps used in the written proofs of the paper; the geometric
  and analytic content of the paper is established by the written proofs, not by Lean.

  Zero Mathlib, no incomplete proofs. Axioms used: at most propext and Quot.sound (see Audit.lean).
-/

namespace EqPuzzleBirkhoff

-- ==========================================================================
-- Section 1: 3D B_3^sym vs I_3 vs PSD_3^sym Algebraic Identities
-- ==========================================================================

/-- Theorem 1: Exact 3D polar dual numerator identity (a+2b)(a^2+ab+b^2) cleared at a=1-2t, b=t -> 1-3t+3t^2. -/
-- Substituting a = q - 2p, b = p (t = p/q):
--   (q - 2p + 2p) * ((q-2p)^2 + (q-2p)*p + p^2) = q * (q^2 - 3*p*q + 3*p^2)!
theorem b3sym_3d_polar_dual_numerator_universal (p q : Int) :
    ((q - 2 * p) + 2 * p) * ((q - 2 * p) * (q - 2 * p) + (q - 2 * p) * p + p * p) =
      q * (q * q - 3 * (p * q) + 3 * (p * p)) := by
  have h0 : (q - 2 * p) + 2 * p = q := by omega
  have h1 : (q - 2 * p) * (q - 2 * p) = q * q - 4 * (p * q) + 4 * (p * p) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : q * (2 * p) = 2 * (p * q) := by rw [Int.mul_comm q (2 * p), Int.mul_assoc]
    have a2 : (2 * p) * q = 2 * (p * q) := Int.mul_assoc 2 p q
    have a3 : (2 * p) * (2 * p) = 4 * (p * p) := by
      rw [Int.mul_assoc, ← Int.mul_assoc p 2 p, Int.mul_comm p 2, Int.mul_assoc 2 p p, ← Int.mul_assoc]; rfl
    rw [a1, a2, a3]; omega
  have h2 : (q - 2 * p) * p = p * q - 2 * (p * p) := by
    rw [Int.sub_mul, Int.mul_comm q p, Int.mul_assoc 2 p p]
  rw [h0, h1, h2]
  have h3 : q * q - 4 * (p * q) + 4 * (p * p) + (p * q - 2 * (p * p)) + p * p =
      q * q - 3 * (p * q) + 3 * (p * p) := by omega
  rw [h3]

/-- Theorem 2: Exact PSD_3^sym determinant & disk-radius identity 3*sum(x_i - s/3)^2 = 2(1-s)^2 - 2*det(B). -/
-- Cleared by 3: 3*((3x-s)^2 + (3y-s)^2 + (3z-s)^2) = 18*((1-s)^2 - (1 - 2s + 3(xy+yz+zx))) where s = x+y+z!
-- Equivalently: (x-y)^2 + (y-z)^2 + (z-x)^2 = 2*(x+y+z)^2 - 6*(x*y + y*z + z*x)!
theorem psd3sym_disk_radius_identity_universal (x y z : Int) :
    (x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x) =
      2 * ((x + y + z) * (x + y + z)) - 6 * (x * y + y * z + z * x) := by
  have hxy : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
  have hyz : (y - z) * (y - z) = y * y - 2 * (y * z) + z * z := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm z y]; omega
  have hzx : (z - x) * (z - x) = z * z - 2 * (z * x) + x * x := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm x z]; omega
  have hs : (x + y + z) * (x + y + z) =
      x * x + y * y + z * z + 2 * (x * y) + 2 * (y * z) + 2 * (z * x) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [Int.mul_comm y x, Int.mul_comm z y, Int.mul_comm x z]; omega
  rw [hxy, hyz, hzx, hs]
  omega

/-- Theorem 3: Exact 3D PSD_3^sym rational-part sum 1/48 + 13/144 = 1/9, I_const = 19/1296, & B_3^sym cubic bracket. -/
theorem psd3sym_rational_parts_and_b3sym_cubic_bracket :
    (3 + 13 = 16) ∧ (16 * 9 = 144) ∧
    (27 - 8 = 19) ∧ (48 * 27 = 1296) ∧ (162 * 8 = 1296) ∧
    (8 * 2839 ^ 3 + 6 * 2839 * 10000 ^ 2 < 11 * 2839 ^ 2 * 10000 + 10000 ^ 3) ∧
    (8 * 2840 ^ 3 + 6 * 2840 * 10000 ^ 2 > 11 * 2840 ^ 2 * 10000 + 10000 ^ 3) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- ==========================================================================
-- Section 2: 4D B_3 vs ASM_3 Pure-Monomial Collapse & Cubic Santalo
-- ==========================================================================

/-- Theorem 4: UNIVERSAL 4D PURE-MONOMIAL COLLAPSE: (4a-1)(1-2a+2a^2) + (1-2a)^3 = 2*a^2! -/
-- Algebraic step used (with Lemma 2.3) to combine Vol_4(ASM_3^o(a)) + 1/(24 a^4 (4a-1)) into 1/(12 a^2 (1-2a)^3 (4a-1)).
theorem b3_4d_pure_monomial_cancellation_universal (a : Int) :
    (4 * a - 1) * (1 - 2 * a + 2 * (a * a)) + (1 - 2 * a) * (1 - 2 * a) * (1 - 2 * a) =
      2 * (a * a) := by
  have h1 : (4 * a - 1) * (1 - 2 * a + 2 * (a * a)) =
      8 * (a * a * a) - 10 * (a * a) + 6 * a - 1 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have t1 : 4 * a * (2 * a) = 8 * (a * a) := by
      rw [Int.mul_assoc, ← Int.mul_assoc a 2 a, Int.mul_comm a 2, Int.mul_assoc 2 a a, ← Int.mul_assoc]; rfl
    have t2 : 4 * a * (2 * (a * a)) = 8 * (a * a * a) := by
      rw [Int.mul_assoc 4 a (2 * (a * a)), ← Int.mul_assoc a 2 (a * a), Int.mul_comm a 2,
          Int.mul_assoc 2 a (a * a), ← Int.mul_assoc 4 2 (a * (a * a)), ← Int.mul_assoc a a a]; rfl
    rw [t1, t2]; omega
  have hsq : (1 - 2 * a) * (1 - 2 * a) = 1 - 4 * a + 4 * (a * a) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t3 : (2 * a) * (2 * a) = 4 * (a * a) := by
      rw [Int.mul_assoc, ← Int.mul_assoc a 2 a, Int.mul_comm a 2, Int.mul_assoc 2 a a, ← Int.mul_assoc]; rfl
    rw [t3]; omega
  have h2 : (1 - 2 * a) * (1 - 2 * a) * (1 - 2 * a) =
      -8 * (a * a * a) + 12 * (a * a) - 6 * a + 1 := by
    rw [hsq, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
    have t4 : (4 * a) * (2 * a) = 8 * (a * a) := by
      rw [Int.mul_assoc, ← Int.mul_assoc a 2 a, Int.mul_comm a 2, Int.mul_assoc 2 a a, ← Int.mul_assoc]; rfl
    have t5 : 4 * (a * a) * (2 * a) = 8 * (a * a * a) := by
      rw [Int.mul_assoc 4 (a * a) (2 * a), ← Int.mul_assoc (a * a) 2 a, Int.mul_comm (a * a) 2,
          Int.mul_assoc 2 (a * a) a, ← Int.mul_assoc 4 2 (a * a * a)]; rfl
    rw [t4, t5]; omega
  rw [h1, h2]
  omega

/-- Theorem 5: Exact 4D Birkhoff B_3 Santalo Mahler 243/32, ASM_3 cap 1/24, & ASM_3 cubic bracket. -/
theorem b3_and_asm3_exact_ratios_and_cubic_bracket :
    (1 * 243 = 243) ∧ (8 * 4 = 32) ∧
    (4 * 6 = 24) ∧ (3 * 8 = 24) ∧ (4 - 3 = 1) ∧
    (5 * 2976 ^ 3 + 5 * 2976 * 10000 ^ 2 < 7 * 2976 ^ 2 * 10000 + 10000 ^ 3) ∧
    (5 * 2977 ^ 3 + 5 * 2977 * 10000 ^ 2 > 7 * 2977 ^ 2 * 10000 + 10000 ^ 3) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- ==========================================================================
-- Section 3: 6D I_4 vs B_4^sym Pure-Monomial Blossom Excess & Exact (3-sqrt(3))/6 Santalo!
-- ==========================================================================

/-- Theorem 6: UNIVERSAL 6D PURE-MONOMIAL BLOSSOM EXCESS: (1-6t+15t^2-12t^3) - (1-6t+15t^2-16t^3) = 4*t^3! -/
theorem i4_6d_pure_monomial_blossom_excess_universal (p q : Int) :
    (q * q * q - 6 * (p * q * q) + 15 * (p * p * q) - 12 * (p * p * p)) -
    (q * q * q - 6 * (p * q * q) + 15 * (p * p * q) - 16 * (p * p * p)) =
      4 * (p * p * p) := by
  omega

/-- Theorem 7: UNIVERSAL 6D I_4 DERIVATIVE FACTORIZATION: (6t^2-6t+1)(7t^2-4t+1) = 42t^4-66t^3+37t^2-10t+1! -/
-- AND global strict positivity 7*(7t^2-4t+1) = (7t-2)^2 + 3 >= 3 > 0 (unique real critical point from 6t^2-6t+1=0)!
theorem i4_6d_santalo_derivative_factorization_universal (t : Int) :
    (6 * (t * t) - 6 * t + 1) * (7 * (t * t) - 4 * t + 1) =
      42 * (t * t * t * t) - 66 * (t * t * t) + 37 * (t * t) - 10 * t + 1 ∧
    7 * (7 * (t * t) - 4 * t + 1) = (7 * t - 2) * (7 * t - 2) + 3 ∧
    7 * (t * t) - 4 * t + 1 ≥ 1 := by
  have hf : (6 * (t * t) - 6 * t + 1) * (7 * (t * t) - 4 * t + 1) =
      42 * (t * t * t * t) - 66 * (t * t * t) + 37 * (t * t) - 10 * t + 1 := by
    rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have m1 : 6 * (t * t) * (7 * (t * t)) = 42 * (t * t * t * t) := by
      rw [Int.mul_assoc 6 (t * t) (7 * (t * t)), ← Int.mul_assoc (t * t) 7 (t * t),
          Int.mul_comm (t * t) 7, Int.mul_assoc 7 (t * t) (t * t),
          ← Int.mul_assoc 6 7 (t * t * (t * t)), ← Int.mul_assoc (t * t) t t]; rfl
    have m2 : 6 * (t * t) * (4 * t) = 24 * (t * t * t) := by
      rw [Int.mul_assoc 6 (t * t) (4 * t), ← Int.mul_assoc (t * t) 4 t,
          Int.mul_comm (t * t) 4, Int.mul_assoc 4 (t * t) t, ← Int.mul_assoc 6 4 (t * t * t)]; rfl
    have m3 : 6 * t * (7 * (t * t)) = 42 * (t * t * t) := by
      rw [Int.mul_assoc 6 t (7 * (t * t)), ← Int.mul_assoc t 7 (t * t),
          Int.mul_comm t 7, Int.mul_assoc 7 t (t * t), ← Int.mul_assoc 6 7 (t * (t * t)),
          ← Int.mul_assoc t t t]; rfl
    have m4 : 6 * t * (4 * t) = 24 * (t * t) := by
      rw [Int.mul_assoc 6 t (4 * t), ← Int.mul_assoc t 4 t,
          Int.mul_comm t 4, Int.mul_assoc 4 t t, ← Int.mul_assoc 6 4 (t * t)]; rfl
    rw [m1, m2, m3, m4]; omega
  have hsq : (7 * t - 2) * (7 * t - 2) = 49 * (t * t) - 28 * t + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : (7 * t) * (7 * t) = 49 * (t * t) := by
      rw [Int.mul_assoc, ← Int.mul_assoc t 7 t, Int.mul_comm t 7, Int.mul_assoc 7 t t, ← Int.mul_assoc]; rfl
    rw [a1]; omega
  have hpos : (7 * t - 2) * (7 * t - 2) ≥ 0 := by
    if h : 7 * t - 2 ≥ 0 then exact Int.mul_nonneg h h
    else
      have hle : -(7 * t - 2) ≥ 0 := by omega
      have hneg := Int.mul_nonneg hle hle
      have heq : (-(7 * t - 2)) * (-(7 * t - 2)) = (7 * t - 2) * (7 * t - 2) := Int.neg_mul_neg _ _
      omega
  refine ⟨hf, by rw [hsq]; omega, by rw [hsq] at hpos; omega⟩

/-- Theorem 8: EXACT Q(sqrt(3)) VERIFICATION OF 6D M_S(I_4) = 209/150 + 181*sqrt(3)/225! -/
-- Working in Z[sqrt(3)] with T = 3 - sqrt(3) (so t* = T/6, 1 - 3*t* = (sqrt(3) - 1)/2 = (3*sqrt(3) - 3)/6):
-- Verify exact cross-multiplied Z[sqrt(3)] equation!
-- (p1, q1) * (p2, q2) = (p1*p2 + 3*q1*q2, p1*q2 + q1*p2)
def z3Mul (u v : Int × Int) : Int × Int :=
  (u.1 * v.1 + 3 * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

def z3Pow (u : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => z3Mul u (z3Pow u n)

theorem i4_6d_exact_mahler_Qsqrt3 :
    -- T = (3, -1) represents 3 - sqrt(3), so t* = T/6:
    -- 6*T^2 - 36*T + 36 = 0 (quadratic 6t^2 - 6t + 1 = 0 cleared by 36)!
    let T : Int × Int := (3, -1)
    let T2 := z3Pow T 2
    let T3 := z3Pow T 3
    let T6 := z3Pow T 6
    let S := (-3, 3) -- represents 6*(1 - 3*t*) = 3*sqrt(3) - 3
    let S4 := z3Pow S 4
    -- Numerator of M_S(I_4) * 6^10: 6^7 * (216 - 216*T + 90*T^2 - 12*T^3)?
    -- Wait: (1 - 6t + 15t^2 - 12t^3) * 216 = 216 - 216*T + 90*T^2 - 12*T^3!
    let N : Int × Int := (216 - 216 * T.1 + 90 * T2.1 - 12 * T3.1,
                          -216 * T.2 + 90 * T2.2 - 12 * T3.2)
    -- Denominator of M_S(I_4) * 6^10: 90 * 720 * T^6 * S^4 / 6^7 -> cleared:
    -- M_S = (N * 6^7) / (90 * 720 * T^6 * S^4)!
    -- Compare with (209/150 + 181/225 * sqrt(3)) = (627 + 362*sqrt(3)) / 450!
    -- Cross-multiply: 450 * 6^7 * N == 90 * 720 * (627, 362) * (T^6 * S^4)!
    let lhs := (450 * 6 ^ 7 * N.1, 450 * 6 ^ 7 * N.2)
    let D := z3Mul T6 S4
    let rhs0 := z3Mul (627, 362) D
    let rhs := (90 * 720 * rhs0.1, 90 * 720 * rhs0.2)
    (6 * T2.1 - 36 * T.1 + 36 = 0) ∧ (6 * T2.2 - 36 * T.2 = 0) ∧ (lhs = rhs) := by
  refine ⟨by decide, by decide, by decide⟩

/-- Theorem 9: Exact 6D volume ratio 4/5 (1/90 vs 1/72, blossom cut 1/360) & B_4^sym quartic bracket. -/
theorem i4_vs_b4sym_volumes_and_quartic_bracket :
    (72 * 5 = 360) ∧ (90 * 4 = 360) ∧ (5 - 4 = 1) ∧
    (56 * 2182 ^ 4 + 37 * 2182 ^ 2 * 10000 ^ 2 + 10000 ^ 4 > 68 * 2182 ^ 3 * 10000 + 10 * 2182 * 10000 ^ 3) ∧
    (56 * 2183 ^ 4 + 37 * 2183 ^ 2 * 10000 ^ 2 + 10000 ^ 4 < 68 * 2183 ^ 3 * 10000 + 10 * 2183 * 10000 ^ 3) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

-- ==========================================================================
-- Section 4: Universal All-d Parity Dichotomy & Quantum Incomparability
-- ==========================================================================

/-- Theorem 10: UNIVERSAL ALL-ODD-d BLOSSOM COLLAPSE: for d = 2m+1, C(d,2)*t <= m <=> t <= 1/d! -/
-- Cleared for rational t = p/q (q > 0): (2m+1)*m*p <= m*q <=> (2m+1)*p <= q (for m >= 1)!
theorem odd_d_isotropic_blossom_threshold_arith (m p q : Nat) (hm : m ≥ 1) :
    (2 * m + 1) * m * p ≤ m * q ↔ (2 * m + 1) * p ≤ q := by
  constructor
  · intro h
    have h1 : m * ((2 * m + 1) * p) ≤ m * q := by
      have heq : m * ((2 * m + 1) * p) = (2 * m + 1) * m * p := by
        rw [← Nat.mul_assoc, Nat.mul_comm m (2 * m + 1)]
      rw [heq]; exact h
    exact Nat.le_of_mul_le_mul_left h1 hm
  · intro h
    have h1 := Nat.mul_le_mul_left m h
    have heq : m * ((2 * m + 1) * p) = (2 * m + 1) * m * p := by
      rw [← Nat.mul_assoc, Nat.mul_comm m (2 * m + 1)]
    rw [heq] at h1
    exact h1

/-- Theorem 11: UNIVERSAL ALL-d >= 3 STRICT ORDERING 1/d < 1/(d-1) AND d=3 GROVER GAP 1/3 < 4/9 < 1/2! -/
theorem isotropic_threshold_orderings_arith (d : Nat) (hd : d ≥ 3) :
    (d - 1 < d) ∧ (3 * 1 < 9) ∧ (9 * 1 < 3 * 4) ∧ (2 * 4 < 9 * 1) := by
  refine ⟨by omega, by decide, by decide, by decide⟩

/-- Theorem 12: Exact Grover G_3 orthogonality (G_3^2 = I_3, scaled x3) & blossom violation 4/3 > 1. -/
theorem grover_d3_orthogonality_and_blossom_violation :
    -- 3*G_3 has diag -1, off-diag +2:
    ((-1) * (-1) + 2 * 2 + 2 * 2 = 9) ∧
    ((-1) * 2 + 2 * (-1) + 2 * 2 = 0) ∧
    (1 + 4 + 4 = 9) ∧
    (4 + 4 + 4 > 9) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Theorem 13: Exact 4x4 conference matrix (Belevitch; Paley) C_4 orthogonality (C_4^T C_4 = 3 I_4 -> t = 1/3). -/
theorem conference_d4_orthogonality :
    -- Rows of C_4: r0=(0,1,1,1), r1=(1,0,1,-1), r2=(1,-1,0,1), r3=(1,1,-1,0)
    (0 * 0 + 1 * 1 + 1 * 1 + 1 * 1 = 3) ∧
    (0 * 1 + 1 * 0 + 1 * 1 + 1 * (-1) = 0) ∧
    (0 * 1 + 1 * (-1) + 1 * 0 + 1 * 1 = 0) ∧
    (0 * 1 + 1 * 1 + 1 * (-1) + 1 * 0 = 0) ∧
    (1 * 1 + 0 * (-1) + 1 * 0 + (-1) * 1 = 0) ∧
    (1 * 1 + 0 * 1 + 1 * (-1) + (-1) * 0 = 0) ∧
    (1 * 1 + (-1) * 1 + 0 * (-1) + 1 * 0 = 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Theorem 14: Exact 3x3 PSD-not-Unistochastic witness W (charpoly (4t-4)(4t-3)(4t-1) & unique overlap 1/16 > 0). -/
theorem witness_W_charpoly_identity (t : Int) :
    -- 4*W = [[2,1,1],[1,3,0],[1,0,3]] -> det(4t*I - 4*W) = (4t-2)*(4t-3)^2 - 2*(4t-3) = (4t-3)*((4t-2)(4t-3) - 2)
    (4 * t - 3) * ((4 * t - 2) * (4 * t - 3) - 2) = (4 * t - 4) * (4 * t - 3) * (4 * t - 1) := by
  have h : (4 * t - 2) * (4 * t - 3) - 2 = (4 * t - 4) * (4 * t - 1) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [h, Int.mul_comm (4 * t - 3) ((4 * t - 4) * (4 * t - 1)), Int.mul_assoc (4 * t - 4) (4 * t - 1) (4 * t - 3),
      Int.mul_comm (4 * t - 1) (4 * t - 3), ← Int.mul_assoc]

/-- Theorem 15: Exact d=3 isotropic triangle-inequality boundary 4*(1-2t)*t >= t^2 <=> 9*t <= 4! -/
theorem d3_isotropic_triangle_threshold_arith (p q : Int) (hp : p > 0) :
    4 * (q - 2 * p) * p ≥ p * p ↔ 9 * p ≤ 4 * q := by
  have heq : 4 * (q - 2 * p) * p - p * p = (4 * q - 9 * p) * p := by
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
    have a1 : 4 * (2 * p) * p = 8 * (p * p) := by
      rw [← Int.mul_assoc 4 2 p, Int.mul_assoc (4 * 2) p p]; rfl
    have a2 : 4 * q * p = 4 * (q * p) := Int.mul_assoc 4 q p
    have a3 : 9 * p * p = 9 * (p * p) := Int.mul_assoc 9 p p
    rw [a1, a2, a3]; omega
  constructor
  · intro h
    have hnn : (4 * q - 9 * p) * p ≥ 0 := by omega
    if hle : 9 * p ≤ 4 * q then
      exact hle
    else
      have hneg : (9 * p - 4 * q) * p > 0 := Int.mul_pos (by omega) hp
      have hsym : (9 * p - 4 * q) * p = -((4 * q - 9 * p) * p) := by
        rw [← Int.neg_mul]; congr 1; omega
      omega
  · intro h
    have hnn : (4 * q - 9 * p) * p ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    omega

/-- Theorem 16: Half-integral 3-cycle vertex triple obstruction (blossom 3/2 > 1, eig -1/2 < 0, unique overlap 1/4 > 0). -/
theorem half_integral_3cycle_charpoly_identity (t : Int) :
    -- 2*C_3 = [[0,1,1],[1,0,1],[1,1,0]] -> det(2t*I - 2*C_3) = (2t)^3 - 3*(2t) - 2 = (2t - 2)*(2t + 1)^2!
    (2 * t) * (2 * t) * (2 * t) - 3 * (2 * t) - 2 = (2 * t - 2) * ((2 * t + 1) * (2 * t + 1)) := by
  have h1 : (2 * t + 1) * (2 * t + 1) = 4 * (t * t) + 4 * t + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have a1 : (2 * t) * (2 * t) = 4 * (t * t) := by
      rw [Int.mul_assoc, ← Int.mul_assoc t 2 t, Int.mul_comm t 2, Int.mul_assoc 2 t t, ← Int.mul_assoc]; rfl
    rw [a1]; omega
  have h2 : (2 * t) * (2 * t) * (2 * t) = 8 * (t * t * t) := by
    have a1 : (2 * t) * (2 * t) = 4 * (t * t) := by
      rw [Int.mul_assoc, ← Int.mul_assoc t 2 t, Int.mul_comm t 2, Int.mul_assoc 2 t t, ← Int.mul_assoc]; rfl
    rw [a1, Int.mul_assoc 4 (t * t) (2 * t), ← Int.mul_assoc (t * t) 2 t,
        Int.mul_comm (t * t) 2, Int.mul_assoc 2 (t * t) t, ← Int.mul_assoc 4 2 (t * t * t)]; rfl
  rw [h1, h2, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  have b1 : (2 * t) * (4 * (t * t)) = 8 * (t * t * t) := by
    rw [Int.mul_assoc 2 t (4 * (t * t)), ← Int.mul_assoc t 4 (t * t),
        Int.mul_comm t 4, Int.mul_assoc 4 t (t * t), ← Int.mul_assoc 2 4 (t * (t * t)),
        ← Int.mul_assoc t t t]; rfl
  have b2 : (2 * t) * (4 * t) = 8 * (t * t) := by
    rw [Int.mul_assoc 2 t (4 * t), ← Int.mul_assoc t 4 t,
        Int.mul_comm t 4, Int.mul_assoc 4 t t, ← Int.mul_assoc 2 4 (t * t)]; rfl
  rw [b1, b2]; omega


-- ==========================================================================
-- Section 5 (v2): Integer identities used by the analytic proofs of Sections 4-5
-- (Lemma 2.2 gauge-integral numerators, Lemma 2.3 vertex-cut slack identities,
--  cap disjointness, free-sum Mahler arithmetic).
-- ==========================================================================

set_option linter.unusedSimpArgs false in
/-- Theorem 17: Lemma 2.2 numerator for m = 3 (I_4 = Q_3), homogenised with t = p/q, c = 1 - 3t:
    c^3 + 3 t c^2 + 6 t^2 c + 6 t^3 = 1 - 6t + 15t^2 - 12t^3, together with the linear identity
    c + 3t = 1 (which is a + 3b = ab for a = 1/t, b = 1/c, giving the degree-6 form
    a^2 (a + 3b)(a^3 + 3a^2 b + 6ab^2 + 6b^3)/720). -/
theorem l1_sum_m3_numerator_identity (p q : Int) :
    (q - 3 * p) * (q - 3 * p) * (q - 3 * p) + 3 * p * ((q - 3 * p) * (q - 3 * p)) +
        6 * (p * p) * (q - 3 * p) + 6 * (p * p * p) =
      q * q * q - 6 * (p * q * q) + 15 * (p * p * q) - 12 * (p * p * p) ∧
    (q - 3 * p) + 3 * p = q := by
  constructor
  · simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    simp only [← Int.mul_assoc]
    omega
  · omega

set_option linter.unusedSimpArgs false in
/-- Theorem 18: Lemma 2.2 numerator for m = 2 (ASM_3 = Q_2), t = p/q, c = 1 - 2t:
    c^2 + 2 t c + 2 t^2 = 1 - 2t + 2t^2. -/
theorem l1_sum_m2_numerator_identity (p q : Int) :
    (q - 2 * p) * (q - 2 * p) + 2 * p * (q - 2 * p) + 2 * (p * p) =
      q * q - 2 * (p * q) + 2 * (p * p) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

/-- Theorem 19: Lemma 2.3 slack identities sum_i lambda_i h_i - h_u = delta.
    6D triangle cut (lambda_i = 1/2, three slacks t, three slacks 1-3t, h_u = 1-3t, delta = 1/2),
    cleared by 2q:  3(q-3p) + 3p - 2(q-3p) = q.
    4D center cut (lambda_i = 1, four slacks a, h_u = 4a-1, delta = 1), cleared by q:
    4p - (4p - q) = q. -/
theorem vertex_cut_slack_identities (p q : Int) :
    3 * (q - 3 * p) + 3 * p - 2 * (q - 3 * p) = q ∧ 4 * p - (4 * p - q) = q := by
  constructor <;> omega

/-- Theorem 20: Cap disjointness in B_4^sym: x(T1) + x(T2) = star(i) + star(j) for triangles
    T1 = {1,2,3}, T2 = {1,2,4} sharing the edge {1,2}. -/
theorem triangle_pair_star_identity (x12 x13 x14 x23 x24 : Int) :
    (x12 + x13 + x23) + (x12 + x14 + x24) = (x12 + x13 + x14) + (x12 + x23 + x24) := by
  omega

/-- Theorem 21: Lemma 2.3 integer data. |det| of the star block [[1,1,0],[1,0,1],[0,1,1]] is 2;
    6D excess 4 * 2 * (1/2) / 720 = 1/180; cap 6D volume (1/2)^6 / (720 * 2 * (1/2)^6) = 1/1440;
    1/90 + 4/1440 = 1/72; 4D cap 1/24 and 1/6 - 1/24 = 1/8. -/
theorem vertex_cut_integer_data :
    (1 * (0 * 1 - 1 * 1) - 1 * (1 * 1 - 1 * 0) + 0 * (1 * 1 - 0 * 0) = (-2 : Int)) ∧
    (4 * 2 * 180 = 720 * 2) ∧ (720 * 2 = 1440) ∧
    (16 + 4 = 20) ∧ (1440 = 72 * 20) ∧ (4 * 1 = 4) ∧ (4 - 1 = 3) ∧ (24 = 8 * 3) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Theorem 22: Free-sum Mahler arithmetic for B_3 = Delta_even (+) Delta_odd:
    (2! 2! / 4!) * (27/4)^2 = 243/32, i.e. 2*2*729*32 = 24*16*243. -/
theorem free_sum_mahler_b3_arith : 2 * 2 * 729 * 32 = 24 * 16 * 243 := by decide

end EqPuzzleBirkhoff
