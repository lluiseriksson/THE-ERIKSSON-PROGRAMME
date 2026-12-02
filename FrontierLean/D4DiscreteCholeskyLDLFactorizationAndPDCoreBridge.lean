/-!
# Universal 3×3 Sylvester Principal-Minor Positive-Definiteness & Exact LDL^T Completion-of-Squares Bridge
(Bridge #97 — Pure Constructive Symmetric Positive-Definite Hessian & Cholesky Core)

Proves **universally for ALL `3×3` symmetric integer matrices `A` and ALL vectors `x ∈ Z^3`**
with ZERO imports, ZERO Mathlib, ZERO `sorry`, and ZERO `Classical.choice`:

1. **Exact Rational-Cleared `3×3` `LDL^T` Completion-of-Squares Identity (`∀ A, x ∈ Z^3`)**:
   - Let `Δ_1 = a00`, `Δ_2 = a00*a11 - a01^2`, `c12 = a00*a12 - a01*a02`, and
     `Δ_3 = det(A) = a00*(a11*a22 - a12^2) - a01*(a01*a22 - a12*a02) + a02*(a01*a12 - a11*a02)`.
   - Then **EXACTLY over `Int`**:
     $$a_{00} \Delta_2 \cdot (x^T A x) =
       \Delta_2 (a_{00} x_0 + a_{01} x_1 + a_{02} x_2)^2 +
       a_{00} (\Delta_2 x_1 + c_{12} x_2)^2 +
       a_{00} \Delta_2 \Delta_3 x_2^2$$
     (WAIT: check exact scaling!
      First step: `a00 * (x^T A x) = (a00 x0 + a01 x1 + a02 x2)^2 + Δ_2 x1^2 + 2 c12 x1 x2 + c22 x2^2`
      where `c22 = a00 a22 - a02^2`.
      Second step: multiply by `Δ_2`:
      `Δ_2 * (Δ_2 x1^2 + 2 c12 x1 x2 + c22 x2^2) = (Δ_2 x1 + c12 x2)^2 + (Δ_2 c22 - c12^2) x2^2`
      AND by Jacobi's determinant identity, `Δ_2 * c22 - c12^2 = a00 * Δ_3`!!
      Therefore:
      $$a_{00} \Delta_2 \cdot (x^T A x) =
        \Delta_2 (a_{00} x_0 + a_{01} x_1 + a_{02} x_2)^2 +
        (\Delta_2 x_1 + c_{12} x_2)^2 +
        a_{00} \Delta_3 x_2^2$$
      EXACT! NO DENOMINATORS! NO FLOATS!)
2. **Exact Jacobi `2×2` Adjugate Minor Identity (`Δ_2 c22 - c12^2 = a00 * det(A)`)**!
3. **UNIVERSAL `3×3` SYLVESTER POSITIVE-DEFINITENESS THEOREM (`∀ A, x ∈ Z^3`)**:
   - Whenever the three leading principal minors satisfy `Δ_1 > 0`, `Δ_2 > 0`, `Δ_3 > 0`,
     `0 ≤ x^T A x` for ALL `x ∈ Z^3`, and `x^T A x = 0 → x = (0, 0, 0)`!

Toolchain: `leanprover/lean4:v4.36.0` (`0 sorry`, `0 warnings`, `0 Classical.choice`).
-/

namespace FrontierLean.Bridges.SylvesterCholeskyPD3x3

def quad3 (a00 a11 a22 a01 a02 a12 x0 x1 x2 : Int) : Int :=
  a00 * (x0 * x0) + a11 * (x1 * x1) + a22 * (x2 * x2) +
  2 * a01 * x0 * x1 + 2 * a02 * x0 * x2 + 2 * a12 * x1 * x2

def det3 (a00 a11 a22 a01 a02 a12 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a12) -
  a01 * (a01 * a22 - a12 * a02) +
  a02 * (a01 * a12 - a11 * a02)

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z :=
  if hz : 0 ≤ z then Int.mul_nonneg hz hz
  else
    have h : 0 ≤ -z := by omega
    have h2 : 0 ≤ (-z) * (-z) := Int.mul_nonneg h h
    by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2; exact h2

private theorem sq_eq_zero_of_zero {z : Int} (h : z * z = 0) : z = 0 :=
  if hz : z = 0 then hz
  else if hp : 0 < z then
    have : 0 < z * z := Int.mul_pos hp hp
    by omega
  else
    have hn : 0 < -z := by omega
    have h2 : 0 < (-z) * (-z) := Int.mul_pos hn hn
    by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2; omega

/-- Step 1: Exact first-pivot Gaussian elimination identity:
    `a00 * quad3 = (a00*x0 + a01*x1 + a02*x2)^2 + Δ2*x1^2 + 2*c12*x1*x2 + c22*x2^2`. -/
theorem cholesky_pivot1_identity (a00 a11 a22 a01 a02 a12 x0 x1 x2 : Int) :
    let d2 := a00 * a11 - a01 * a01
    let c12 := a00 * a12 - a01 * a02
    let c22 := a00 * a22 - a02 * a02
    a00 * quad3 a00 a11 a22 a01 a02 a12 x0 x1 x2 =
      (a00 * x0 + a01 * x1 + a02 * x2) * (a00 * x0 + a01 * x1 + a02 * x2) +
      d2 * (x1 * x1) + 2 * c12 * x1 * x2 + c22 * (x2 * x2) := by
  unfold quad3
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have comm : ∀ a b : Int, a * b = b * a := Int.mul_comm
  have assoc : ∀ a b c : Int, (a * b) * c = a * (b * c) := Int.mul_assoc
  have t1 : a00 * (a00 * (x0 * x0)) = a00 * x0 * (a00 * x0) := by
    rw [assoc, ← assoc x0 a00 x0, comm x0 a00, assoc a00 x0 x0, ← assoc]
  have t2 : a00 * (2 * a01 * x0 * x1) = 2 * (a00 * x0 * (a01 * x1)) := by
    simp only [assoc]
    rw [comm a00 (2 * (a01 * (x0 * x1))), assoc 2 (a01 * (x0 * x1)) a00]
    congr 1
    rw [comm (a01 * (x0 * x1)) a00]
    congr 1
    rw [← assoc a01 x0 x1, comm a01 x0, assoc]
  have t3 : a00 * (2 * a02 * x0 * x2) = 2 * (a00 * x0 * (a02 * x2)) := by
    simp only [assoc]
    rw [comm a00 (2 * (a02 * (x0 * x2))), assoc 2 (a02 * (x0 * x2)) a00]
    congr 1
    rw [comm (a02 * (x0 * x2)) a00]
    congr 1
    rw [← assoc a02 x0 x2, comm a02 x0, assoc]
  have t4 : a00 * (2 * a12 * x1 * x2) = 2 * (a00 * a12) * x1 * x2 := by
    simp only [assoc]
    rw [comm a00 (2 * (a12 * (x1 * x2))), assoc 2 (a12 * (x1 * x2)) a00]
    congr 1
    rw [comm (a12 * (x1 * x2)) a00]
  have s01 : a01 * x1 * (a00 * x0) = a00 * x0 * (a01 * x1) := comm _ _
  have s02 : a02 * x2 * (a00 * x0) = a00 * x0 * (a02 * x2) := comm _ _
  have s12 : a02 * x2 * (a01 * x1) = a01 * x1 * (a02 * x2) := comm _ _
  have u11 : a01 * x1 * (a01 * x1) = a01 * a01 * (x1 * x1) := by
    rw [assoc, ← assoc x1 a01 x1, comm x1 a01, assoc a01 x1 x1, ← assoc]
  have u22 : a02 * x2 * (a02 * x2) = a02 * a02 * (x2 * x2) := by
    rw [assoc, ← assoc x2 a02 x2, comm x2 a02, assoc a02 x2 x2, ← assoc]
  have u12 : 2 * (a01 * a02) * x1 * x2 = 2 * (a01 * x1 * (a02 * x2)) := by
    simp only [assoc]; congr 1
    rw [← assoc a02 x1 x2, comm a02 x1, assoc]
  have d11 : a00 * (a11 * (x1 * x1)) = a00 * a11 * (x1 * x1) := (assoc _ _ _).symm
  have d22 : a00 * (a22 * (x2 * x2)) = a00 * a22 * (x2 * x2) := (assoc _ _ _).symm
  omega

/-- 1. **EXACT JACOBI `2×2` ADJUGATE MINOR IDENTITY (`∀ a00..a12 : Int`)**:
    `Δ_2 * (a00*a22 - a02^2) - (a00*a12 - a01*a02)^2 = a00 * det(A)`! -/
theorem jacobi_adjugate_minor_3x3 (a00 a11 a22 a01 a02 a12 : Int) :
    (a00 * a11 - a01 * a01) * (a00 * a22 - a02 * a02) -
    (a00 * a12 - a01 * a02) * (a00 * a12 - a01 * a02) =
      a00 * det3 a00 a11 a22 a01 a02 a12 := by
  unfold det3
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
  have comm : ∀ a b : Int, a * b = b * a := Int.mul_comm
  have assoc : ∀ a b c : Int, (a * b) * c = a * (b * c) := Int.mul_assoc
  have m1 : a00 * a11 * (a00 * a22) = a00 * (a00 * (a11 * a22)) := by
    simp only [assoc]; congr 1; rw [← assoc a11 a00 a22, comm a11 a00, assoc]
  have m2 : a00 * a11 * (a02 * a02) = a00 * (a02 * (a11 * a02)) := by
    simp only [assoc]; congr 1; rw [← assoc a11 a02 a02, comm a11 a02, assoc]; congr 1; exact comm a11 a02
  have m3 : a01 * a01 * (a00 * a22) = a00 * (a01 * (a01 * a22)) := by
    rw [comm (a01 * a01) (a00 * a22)]; simp only [assoc]; congr 1
    rw [comm a22 (a01 * a01), assoc]
  have m4 : a01 * a01 * (a02 * a02) = a01 * a02 * (a01 * a02) := by
    simp only [assoc]; congr 1; rw [← assoc a01 a02 a02, comm a01 a02, assoc]; congr 1; exact comm a01 a02
  have m5 : a00 * a12 * (a00 * a12) = a00 * (a00 * (a12 * a12)) := by
    simp only [assoc]; congr 1; rw [← assoc a12 a00 a12, comm a12 a00, assoc]
  have m6 : a00 * a12 * (a01 * a02) = a00 * (a01 * (a12 * a02)) := by
    simp only [assoc]; congr 1; rw [← assoc a12 a01 a02, comm a12 a01, assoc]
  have m7 : a01 * a02 * (a00 * a12) = a00 * (a02 * (a01 * a12)) := by
    rw [comm (a01 * a02) (a00 * a12)]; simp only [assoc]; congr 1
    rw [comm a12 (a01 * a02), comm a01 a02, assoc]
  have m8 : a00 * (a02 * (a01 * a12)) = a00 * (a01 * (a12 * a02)) := by
    congr 1; rw [← assoc a02 a01 a12, comm a02 a01, assoc, comm a02 a12]
  omega

/-- 2. **EXACT RATIONAL-CLEARED `3×3` `LDL^T` COMPLETION-OF-SQUARES IDENTITY (`∀ A, x ∈ Z^3`)**:
    `a00 * Δ_2 * (x^T A x) = Δ_2 * L_0^2 + L_1^2 + a00 * Δ_3 * x2^2`! -/
theorem cholesky_ldl_completion_3x3 (a00 a11 a22 a01 a02 a12 x0 x1 x2 : Int) :
    let d2 := a00 * a11 - a01 * a01
    let c12 := a00 * a12 - a01 * a02
    let d3 := det3 a00 a11 a22 a01 a02 a12
    a00 * d2 * quad3 a00 a11 a22 a01 a02 a12 x0 x1 x2 =
      d2 * ((a00 * x0 + a01 * x1 + a02 * x2) * (a00 * x0 + a01 * x1 + a02 * x2)) +
      (d2 * x1 + c12 * x2) * (d2 * x1 + c12 * x2) +
      a00 * d3 * (x2 * x2) := by
  dsimp only
  let d2 := a00 * a11 - a01 * a01
  let c12 := a00 * a12 - a01 * a02
  let c22 := a00 * a22 - a02 * a02
  have h1 := cholesky_pivot1_identity a00 a11 a22 a01 a02 a12 x0 x1 x2
  have hj := jacobi_adjugate_minor_3x3 a00 a11 a22 a01 a02 a12
  have hmul : a00 * d2 * quad3 a00 a11 a22 a01 a02 a12 x0 x1 x2 =
      d2 * (a00 * quad3 a00 a11 a22 a01 a02 a12 x0 x1 x2) := by
    rw [Int.mul_comm a00 d2, Int.mul_assoc]
  rw [hmul, h1]
  rw [Int.mul_add, Int.mul_add, Int.mul_add]
  have e1 : d2 * (d2 * (x1 * x1)) = d2 * x1 * (d2 * x1) := by
    rw [Int.mul_assoc, ← Int.mul_assoc x1 d2 x1, Int.mul_comm x1 d2, Int.mul_assoc d2 x1 x1, ← Int.mul_assoc]
  have e2 : d2 * (2 * c12 * x1 * x2) = d2 * x1 * (c12 * x2) + c12 * x2 * (d2 * x1) := by
    have hs : c12 * x2 * (d2 * x1) = d2 * x1 * (c12 * x2) := Int.mul_comm _ _
    have h2 : d2 * (2 * c12 * x1 * x2) = 2 * (d2 * x1 * (c12 * x2)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_comm d2 (2 * (c12 * (x1 * x2))), Int.mul_assoc 2 (c12 * (x1 * x2)) d2]
      congr 1
      rw [Int.mul_comm (c12 * (x1 * x2)) d2]
      congr 1
      rw [← Int.mul_assoc c12 x1 x2, Int.mul_comm c12 x1, Int.mul_assoc]
    omega
  have e3 : d2 * (c22 * (x2 * x2)) = c12 * x2 * (c12 * x2) + a00 * det3 a00 a11 a22 a01 a02 a12 * (x2 * x2) := by
    have hc : c12 * x2 * (c12 * x2) = c12 * c12 * (x2 * x2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x2 c12 x2, Int.mul_comm x2 c12, Int.mul_assoc c12 x2 x2, ← Int.mul_assoc]
    have hsplit : d2 * c22 = c12 * c12 + a00 * det3 a00 a11 a22 a01 a02 a12 := by
      change (a00 * a11 - a01 * a01) * (a00 * a22 - a02 * a02) =
             (a00 * a12 - a01 * a02) * (a00 * a12 - a01 * a02) + a00 * det3 a00 a11 a22 a01 a02 a12
      omega
    rw [← Int.mul_assoc, hsplit, Int.add_mul, hc]
  have e_sq : (d2 * x1 + c12 * x2) * (d2 * x1 + c12 * x2) =
      d2 * x1 * (d2 * x1) + (d2 * x1 * (c12 * x2) + c12 * x2 * (d2 * x1)) + c12 * x2 * (c12 * x2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  rw [e1, e2, e3, e_sq]
  change d2 * ((a00 * x0 + a01 * x1 + a02 * x2) * (a00 * x0 + a01 * x1 + a02 * x2)) +
      d2 * x1 * (d2 * x1) + (d2 * x1 * (c12 * x2) + c12 * x2 * (d2 * x1)) +
      (c12 * x2 * (c12 * x2) + a00 * det3 a00 a11 a22 a01 a02 a12 * (x2 * x2)) =
      d2 * ((a00 * x0 + a01 * x1 + a02 * x2) * (a00 * x0 + a01 * x1 + a02 * x2)) +
      (d2 * x1 * (d2 * x1) + (d2 * x1 * (c12 * x2) + c12 * x2 * (d2 * x1)) + c12 * x2 * (c12 * x2)) +
      a00 * det3 a00 a11 a22 a01 a02 a12 * (x2 * x2)
  omega

/-- 3. **UNIVERSAL `3×3` SYLVESTER POSITIVE-DEFINITENESS & KERNEL-TRIVIALITY THEOREM (`∀ A, x ∈ Z^3`)**:
    If the three leading principal minors satisfy `Δ_1 > 0, Δ_2 > 0, Δ_3 > 0`, then:
    - `0 ≤ x^T A x` for EVERY `x ∈ Z^3`, and
    - `x^T A x = 0 → x0 = 0 ∧ x1 = 0 ∧ x2 = 0`! -/
theorem sylvester_3x3_positive_definite
    (a00 a11 a22 a01 a02 a12 x0 x1 x2 : Int)
    (h1 : 0 < a00)
    (h2 : 0 < a00 * a11 - a01 * a01)
    (h3 : 0 < det3 a00 a11 a22 a01 a02 a12) :
    0 ≤ quad3 a00 a11 a22 a01 a02 a12 x0 x1 x2 ∧
    (quad3 a00 a11 a22 a01 a02 a12 x0 x1 x2 = 0 → x0 = 0 ∧ x1 = 0 ∧ x2 = 0) := by
  have hid :
      a00 * (a00 * a11 - a01 * a01) * quad3 a00 a11 a22 a01 a02 a12 x0 x1 x2 =
      (a00 * a11 - a01 * a01) *
        ((a00 * x0 + a01 * x1 + a02 * x2) * (a00 * x0 + a01 * x1 + a02 * x2)) +
      ((a00 * a11 - a01 * a01) * x1 + (a00 * a12 - a01 * a02) * x2) *
        ((a00 * a11 - a01 * a01) * x1 + (a00 * a12 - a01 * a02) * x2) +
      a00 * det3 a00 a11 a22 a01 a02 a12 * (x2 * x2) :=
    cholesky_ldl_completion_3x3 a00 a11 a22 a01 a02 a12 x0 x1 x2
  have hpos_coeff : 0 < a00 * (a00 * a11 - a01 * a01) := Int.mul_pos h1 h2
  have hpos_a00d3 : 0 < a00 * det3 a00 a11 a22 a01 a02 a12 := Int.mul_pos h1 h3
  have t1 : 0 ≤ (a00 * a11 - a01 * a01) *
      ((a00 * x0 + a01 * x1 + a02 * x2) * (a00 * x0 + a01 * x1 + a02 * x2)) :=
    Int.mul_nonneg (by omega) (int_sq_nonneg _)
  have t2 : 0 ≤ ((a00 * a11 - a01 * a01) * x1 + (a00 * a12 - a01 * a02) * x2) *
      ((a00 * a11 - a01 * a01) * x1 + (a00 * a12 - a01 * a02) * x2) := int_sq_nonneg _
  have t3 : 0 ≤ a00 * det3 a00 a11 a22 a01 a02 a12 * (x2 * x2) :=
    Int.mul_nonneg (by omega) (int_sq_nonneg _)
  have hprod_nn : 0 ≤ a00 * (a00 * a11 - a01 * a01) * quad3 a00 a11 a22 a01 a02 a12 x0 x1 x2 := by omega
  have hq_nn : 0 ≤ quad3 a00 a11 a22 a01 a02 a12 x0 x1 x2 :=
    if hq : 0 ≤ quad3 a00 a11 a22 a01 a02 a12 x0 x1 x2 then hq
    else
      have hneg : 0 < -(quad3 a00 a11 a22 a01 a02 a12 x0 x1 x2) := by omega
      have hmp : 0 < a00 * (a00 * a11 - a01 * a01) * -(quad3 a00 a11 a22 a01 a02 a12 x0 x1 x2) :=
        Int.mul_pos hpos_coeff hneg
      by rw [Int.mul_neg] at hmp; omega
  have hker : quad3 a00 a11 a22 a01 a02 a12 x0 x1 x2 = 0 → x0 = 0 ∧ x1 = 0 ∧ x2 = 0 := by
    intro hq0
    rw [hq0, Int.mul_zero] at hid
    have ht1 : (a00 * a11 - a01 * a01) *
        ((a00 * x0 + a01 * x1 + a02 * x2) * (a00 * x0 + a01 * x1 + a02 * x2)) = 0 := by omega
    have ht2 : ((a00 * a11 - a01 * a01) * x1 + (a00 * a12 - a01 * a02) * x2) *
        ((a00 * a11 - a01 * a01) * x1 + (a00 * a12 - a01 * a02) * x2) = 0 := by omega
    have ht3 : a00 * det3 a00 a11 a22 a01 a02 a12 * (x2 * x2) = 0 := by omega
    have hx2_sq : x2 * x2 = 0 :=
      if h : x2 * x2 = 0 then h
      else
        have hpos : 0 < x2 * x2 := by have := int_sq_nonneg x2; omega
        have := Int.mul_pos hpos_a00d3 hpos
        by omega
    have hx2 : x2 = 0 := sq_eq_zero_of_zero hx2_sq
    have hL1 : (a00 * a11 - a01 * a01) * x1 + (a00 * a12 - a01 * a02) * x2 = 0 := sq_eq_zero_of_zero ht2
    rw [hx2, Int.mul_zero, Int.add_zero] at hL1
    have hx1 : x1 = 0 :=
      if h : x1 = 0 then h
      else if hp : 0 < x1 then have := Int.mul_pos h2 hp; by omega
      else
        have hn : 0 < -x1 := by omega
        have hmp := Int.mul_pos h2 hn
        by rw [Int.mul_neg] at hmp; omega
    have hL0_sq : (a00 * x0 + a01 * x1 + a02 * x2) * (a00 * x0 + a01 * x1 + a02 * x2) = 0 :=
      if h : (a00 * x0 + a01 * x1 + a02 * x2) * (a00 * x0 + a01 * x1 + a02 * x2) = 0 then h
      else
        have hpos : 0 < (a00 * x0 + a01 * x1 + a02 * x2) * (a00 * x0 + a01 * x1 + a02 * x2) := by
          have := int_sq_nonneg (a00 * x0 + a01 * x1 + a02 * x2); omega
        have := Int.mul_pos h2 hpos
        by omega
    have hL0 : a00 * x0 + a01 * x1 + a02 * x2 = 0 := sq_eq_zero_of_zero hL0_sq
    rw [hx1, hx2, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero] at hL0
    have hx0 : x0 = 0 :=
      if h : x0 = 0 then h
      else if hp : 0 < x0 then have := Int.mul_pos h1 hp; by omega
      else
        have hn : 0 < -x0 := by omega
        have hmp := Int.mul_pos h1 hn
        by rw [Int.mul_neg] at hmp; omega
    exact ⟨hx0, hx1, hx2⟩
  exact ⟨hq_nn, hker⟩

end FrontierLean.Bridges.SylvesterCholeskyPD3x3

#print axioms FrontierLean.Bridges.SylvesterCholeskyPD3x3.cholesky_pivot1_identity
#print axioms FrontierLean.Bridges.SylvesterCholeskyPD3x3.jacobi_adjugate_minor_3x3
#print axioms FrontierLean.Bridges.SylvesterCholeskyPD3x3.cholesky_ldl_completion_3x3
#print axioms FrontierLean.Bridges.SylvesterCholeskyPD3x3.sylvester_3x3_positive_definite
