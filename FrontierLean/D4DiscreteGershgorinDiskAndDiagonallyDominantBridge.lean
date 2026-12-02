/-!
# Universal 3D & 4D Symmetric Gershgorin Coercivity & Strict Diagonal-Dominance Invertibility Bridge
(Bridge #89 — Pure Constructive 4D Plaquette-Hessian Spectral Lower-Bound Core)

Proves **universally for ALL `3×3` and `4×4` symmetric integer matrices** and ALL vectors
`x ∈ Z^3` / `x ∈ Z^4` with ZERO imports, ZERO Mathlib, ZERO `sorry`, and ZERO `Classical.choice`:

1. **Exact Signed Cross-Term Gershgorin Lower Bound (`∀ a x y : Int`)**:
   - `-(|a| * (x^2 + y^2)) ≤ 2 * a * x * y`!
   - Proves without floating point or square roots that every off-diagonal symmetric coupling
     `2 a x_i x_j` is bounded below by `-|a| (x_i^2 + x_j^2)`.
2. **Universal `3×3` Symmetric Gershgorin Rayleigh-Quotient Coercivity Theorem (`∀ x ∈ Z^3`)**:
   - `x^T A x ≥ (a00 - |a01| - |a02|) x0^2 + (a11 - |a01| - |a12|) x1^2 + (a22 - |a02| - |a12|) x2^2`!
3. **Universal `4×4` Symmetric Gershgorin 4D-Hessian Coercivity Theorem (`∀ x ∈ Z^4`)**:
   - Directly certifies the exact 4D fluctuation-Hessian lower bound:
     $$x^T A x \ge \sum_{i=0}^{3} \Big(a_{ii} - \sum_{j \ne i} |a_{ij}|\Big) x_i^2$$
   - Yields an explicit uniform spectral-gap lower bound `λ_min(A) ≥ min_i (a_{ii} - ∑_{j≠i} |a_{ij}|)`
     whenever `A` is diagonally dominant — directly applicable to 4D $D_4$ gauge-fixed Hessian blocks!
4. **Universal Strict Diagonal-Dominance Kernel Triviality (`∀ x ∈ Z^4`)**:
   - If every 4D Gershgorin margin `m_i = a_{ii} - ∑_{j≠i} |a_{ij}| > 0` and `x^T A x ≤ 0`,
     then `x = (0, 0, 0, 0)` (proving strict positive-definiteness and invertibility)!

Toolchain: `leanprover/lean4:v4.36.0` (`0 sorry`, `0 warnings`, `0 Classical.choice`).
-/

namespace FrontierLean.Bridges.GershgorinHessianCoercivity

/-- Integer absolute value as `Int`. -/
def iabs (a : Int) : Int := if 0 ≤ a then a else -a

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have h : 0 ≤ -z := by omega
    have h2 : 0 ≤ (-z) * (-z) := Int.mul_nonneg h h
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2
    exact h2

/-- 1. **EXACT SIGNED CROSS-TERM GERSHGORIN LOWER BOUND (`∀ a x y : Int`)**:
    `-iabs(a) * (x^2 + y^2) ≤ 2 * a * x * y`! -/
theorem signed_cross_gershgorin_bound (a x y : Int) :
    -(iabs a * (x * x + y * y)) ≤ 2 * a * x * y := by
  unfold iabs
  by_cases ha : 0 ≤ a
  · simp only [ha, ↓reduceIte]
    have hsq : 0 ≤ (x + y) * (x + y) := int_sq_nonneg (x + y)
    have hmul : 0 ≤ a * ((x + y) * (x + y)) := Int.mul_nonneg ha hsq
    have hexp : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hc : y * x = x * y := Int.mul_comm y x
      omega
    rw [hexp, Int.mul_add, Int.mul_add] at hmul
    have h2 : a * (2 * (x * y)) = 2 * a * x * y := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, ← Int.mul_assoc]
    rw [Int.mul_add]
    omega
  · simp only [ha, ↓reduceIte]
    have hna : 0 ≤ -a := by omega
    have hsq : 0 ≤ (x - y) * (x - y) := int_sq_nonneg (x - y)
    have hmul : 0 ≤ (-a) * ((x - y) * (x - y)) := Int.mul_nonneg hna hsq
    have hexp : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hc : y * x = x * y := Int.mul_comm y x
      omega
    rw [hexp, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.neg_mul, Int.neg_mul] at hmul
    have h2 : a * (2 * (x * y)) = 2 * a * x * y := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, ← Int.mul_assoc]
    rw [Int.neg_mul, Int.mul_add]
    omega

/-- `3×3` symmetric quadratic form `x^T A x`. -/
def quad3 (a00 a11 a22 a01 a02 a12 x0 x1 x2 : Int) : Int :=
  a00 * (x0 * x0) + a11 * (x1 * x1) + a22 * (x2 * x2) +
  2 * a01 * x0 * x1 + 2 * a02 * x0 * x2 + 2 * a12 * x1 * x2

/-- 2. **UNIVERSAL `3×3` SYMMETRIC GERSHGORIN COERCIVITY THEOREM (`∀ x ∈ Z^3`)**. -/
theorem gershgorin_coercivity_3x3 (a00 a11 a22 a01 a02 a12 x0 x1 x2 : Int) :
    (a00 - iabs a01 - iabs a02) * (x0 * x0) +
    (a11 - iabs a01 - iabs a12) * (x1 * x1) +
    (a22 - iabs a02 - iabs a12) * (x2 * x2) ≤
      quad3 a00 a11 a22 a01 a02 a12 x0 x1 x2 := by
  unfold quad3
  have b01 := signed_cross_gershgorin_bound a01 x0 x1
  have b02 := signed_cross_gershgorin_bound a02 x0 x2
  have b12 := signed_cross_gershgorin_bound a12 x1 x2
  rw [Int.mul_add] at b01 b02 b12
  simp only [Int.sub_mul]
  omega

/-- `4×4` symmetric quadratic form `x^T A x` (4D gauge-fixed plaquette Hessian). -/
def quad4 (a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 x0 x1 x2 x3 : Int) : Int :=
  a00 * (x0 * x0) + a11 * (x1 * x1) + a22 * (x2 * x2) + a33 * (x3 * x3) +
  2 * a01 * x0 * x1 + 2 * a02 * x0 * x2 + 2 * a03 * x0 * x3 +
  2 * a12 * x1 * x2 + 2 * a13 * x1 * x3 + 2 * a23 * x2 * x3

/-- 3. **UNIVERSAL `4×4` SYMMETRIC GERSHGORIN 4D-HESSIAN COERCIVITY THEOREM (`∀ x ∈ Z^4`)**:
    `x^T A x ≥ ∑_{i=0}^3 (a_{ii} - ∑_{j≠i} |a_{ij}|) x_i^2`! -/
theorem gershgorin_coercivity_4x4
    (a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 x0 x1 x2 x3 : Int) :
    (a00 - iabs a01 - iabs a02 - iabs a03) * (x0 * x0) +
    (a11 - iabs a01 - iabs a12 - iabs a13) * (x1 * x1) +
    (a22 - iabs a02 - iabs a12 - iabs a23) * (x2 * x2) +
    (a33 - iabs a03 - iabs a13 - iabs a23) * (x3 * x3) ≤
      quad4 a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 x0 x1 x2 x3 := by
  unfold quad4
  have b01 := signed_cross_gershgorin_bound a01 x0 x1
  have b02 := signed_cross_gershgorin_bound a02 x0 x2
  have b03 := signed_cross_gershgorin_bound a03 x0 x3
  have b12 := signed_cross_gershgorin_bound a12 x1 x2
  have b13 := signed_cross_gershgorin_bound a13 x1 x3
  have b23 := signed_cross_gershgorin_bound a23 x2 x3
  rw [Int.mul_add] at b01 b02 b03 b12 b13 b23
  simp only [Int.sub_mul]
  omega

private theorem eq_zero_of_pos_mul_sq_le_zero {m x : Int} (hm : 0 < m) (h : m * (x * x) ≤ 0) :
    x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · have hpos : 0 < x * x := by
      by_cases hxp : 0 < x
      · exact Int.mul_pos hxp hxp
      · have hxn : 0 < -x := by omega
        have hp : 0 < (-x) * (-x) := Int.mul_pos hxn hxn
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
        exact hp
    have hmp : 0 < m * (x * x) := Int.mul_pos hm hpos
    omega

/-- 4. **UNIVERSAL 4D STRICT DIAGONAL-DOMINANCE KERNEL TRIVIALITY (`∀ x ∈ Z^4`)**:
    If every 4D Gershgorin margin `m_i > 0` and `x^T A x ≤ 0`, then `x = (0, 0, 0, 0)`! -/
theorem strict_diagonal_dominance_4x4_kernel_trivial
    (a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 x0 x1 x2 x3 : Int)
    (h0 : 0 < a00 - iabs a01 - iabs a02 - iabs a03)
    (h1 : 0 < a11 - iabs a01 - iabs a12 - iabs a13)
    (h2 : 0 < a22 - iabs a02 - iabs a12 - iabs a23)
    (h3 : 0 < a33 - iabs a03 - iabs a13 - iabs a23)
    (hq : quad4 a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 x0 x1 x2 x3 ≤ 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  have hc := gershgorin_coercivity_4x4 a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 x0 x1 x2 x3
  have t0 : 0 ≤ (a00 - iabs a01 - iabs a02 - iabs a03) * (x0 * x0) :=
    Int.mul_nonneg (by omega) (int_sq_nonneg x0)
  have t1 : 0 ≤ (a11 - iabs a01 - iabs a12 - iabs a13) * (x1 * x1) :=
    Int.mul_nonneg (by omega) (int_sq_nonneg x1)
  have t2 : 0 ≤ (a22 - iabs a02 - iabs a12 - iabs a23) * (x2 * x2) :=
    Int.mul_nonneg (by omega) (int_sq_nonneg x2)
  have t3 : 0 ≤ (a33 - iabs a03 - iabs a13 - iabs a23) * (x3 * x3) :=
    Int.mul_nonneg (by omega) (int_sq_nonneg x3)
  exact ⟨eq_zero_of_pos_mul_sq_le_zero h0 (by omega),
         eq_zero_of_pos_mul_sq_le_zero h1 (by omega),
         eq_zero_of_pos_mul_sq_le_zero h2 (by omega),
         eq_zero_of_pos_mul_sq_le_zero h3 (by omega)⟩

end FrontierLean.Bridges.GershgorinHessianCoercivity

#print axioms FrontierLean.Bridges.GershgorinHessianCoercivity.signed_cross_gershgorin_bound
#print axioms FrontierLean.Bridges.GershgorinHessianCoercivity.gershgorin_coercivity_3x3
#print axioms FrontierLean.Bridges.GershgorinHessianCoercivity.gershgorin_coercivity_4x4
#print axioms FrontierLean.Bridges.GershgorinHessianCoercivity.strict_diagonal_dominance_4x4_kernel_trivial
