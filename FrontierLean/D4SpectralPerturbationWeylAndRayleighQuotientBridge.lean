/-!
# Constructive Sylvester PSD Criterion, Symmetric 2x2 Rayleigh-Quotient Trace Ceiling & Schur Complement Positivity
(Bridge #73 — Pure Constructive Spectral & Block-Matrix Core for Balaban / Dobrushin Operators)

Proves **universally** with ZERO imports, ZERO Mathlib, ZERO `sorry`, and ZERO `Classical.choice`:

1. **Exact `2 × 2` Sylvester Positive-Semidefinite Criterion (`∀ a, b, c, x, y : Int`)**:
   - Whenever `a ≥ 0`, `c ≥ 0`, and `b^2 ≤ a * c`, the symmetric quadratic form satisfies
     `Q(x, y) = a*x^2 + 2*b*x*y + c*y^2 ≥ 0` for ALL `x, y : Int`!
2. **Exact `2 × 2` Rayleigh-Quotient Trace Ceiling (`∀ a, b, c, x, y : Int`)**:
   - Under the same PSD condition (`a ≥ 0, c ≥ 0, b^2 ≤ a*c`),
     `Q(x, y) ≤ (a + c) * (x^2 + y^2)` identically (since `((a + c)I - M)` is ALSO PSD with
     identical determinant `a*c - b^2 ≥ 0`!) — certifying spectral-radius trace bounds!
3. **Exact Cleared-Denominator Schur-Complement Identity**:
   - `a * (a*x^2 + 2*b*x*y + c*y^2) = (a*x + b*y)^2 + (a*c - b^2)*y^2` identically for ALL `a, b, c, x, y : Int`!
   - Directly formalizes the exact 1-step Schur-complement block-elimination used in optical-mode
     `D_4` Bloch Hessians and overlapping-patch Zero-IMS Balaban spectral bounds!

Toolchain: `leanprover/lean4:v4.36.0` (`0 sorry`, `0 warnings`, `0 Classical.choice`).
-/

namespace FrontierLean.Bridges.SylvesterPSDAndSchurComplement

def quad2 (a b c x y : Int) : Int :=
  a * (x * x) + 2 * (b * (x * y)) + c * (y * y)

private theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -t := by omega
    have hmul : 0 ≤ (-t) * (-t) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- 1. **EXACT CLEARED-DENOMINATOR SCHUR-COMPLEMENT IDENTITY (`∀ a, b, c, x, y : Int`)**:
    `a * Q(x, y) = (a*x + b*y)^2 + (a*c - b^2) * y^2`. -/
theorem schur_complement_exact_identity (a b c x y : Int) :
    a * quad2 a b c x y =
      (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
  unfold quad2
  rw [Int.mul_add, Int.mul_add, Int.sub_mul]
  have h1 : (a * x + b * y) * (a * x + b * y) =
      (a * x) * (a * x) + 2 * ((a * x) * (b * y)) + (b * y) * (b * y) := by
    rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_comm (b * y) (a * x)]
    omega
  have ha2 : (a * x) * (a * x) = a * (a * (x * x)) := by
    calc (a * x) * (a * x)
        = a * (x * (a * x)) := by rw [Int.mul_assoc]
      _ = a * (a * (x * x)) := by
            have : x * (a * x) = a * (x * x) := by
              rw [← Int.mul_assoc, Int.mul_comm x a, Int.mul_assoc]
            rw [this]
  have hb2 : (b * y) * (b * y) = (b * b) * (y * y) := by
    calc (b * y) * (b * y)
        = b * (y * (b * y)) := by rw [Int.mul_assoc]
      _ = b * (b * (y * y)) := by
            have : y * (b * y) = b * (y * y) := by
              rw [← Int.mul_assoc, Int.mul_comm y b, Int.mul_assoc]
            rw [this]
      _ = (b * b) * (y * y) := by rw [← Int.mul_assoc]
  have hab : (a * x) * (b * y) = a * (b * (x * y)) := by
    calc (a * x) * (b * y)
        = a * (x * (b * y)) := by rw [Int.mul_assoc]
      _ = a * (b * (x * y)) := by
            have : x * (b * y) = b * (x * y) := by
              rw [← Int.mul_assoc, Int.mul_comm x b, Int.mul_assoc]
            rw [this]
  have h2ab : a * (2 * (b * (x * y))) = 2 * (a * (b * (x * y))) := by
    rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
  have hac : a * (c * (y * y)) = (a * c) * (y * y) := by rw [← Int.mul_assoc]
  rw [h1, ha2, hb2, hab, h2ab, hac]
  omega

/-- 2. **EXACT SYLVESTER `2 × 2` POSITIVE-SEMIDEFINITE THEOREM (`∀ a, b, c, x, y : Int`)**:
    `a ≥ 0 ∧ c ≥ 0 ∧ b^2 ≤ a*c ⇒ a*x^2 + 2*b*x*y + c*y^2 ≥ 0`! -/
theorem sylvester_2x2_psd (a b c x y : Int)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hdet : b * b ≤ a * c) :
    0 ≤ quad2 a b c x y := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb2 : b * b ≤ 0 := by omega
    have hbn : 0 ≤ b * b := int_sq_nonneg b
    have hb0 : b = 0 := by
      by_cases hb : b = 0
      · exact hb
      · by_cases hpos : 0 < b
        · have := Int.mul_pos hpos hpos; omega
        · have hneg : 0 < -b := by omega
          have := Int.mul_pos hneg hneg
          rw [Int.neg_mul_neg] at this
          omega
    subst hb0
    unfold quad2
    have hy : 0 ≤ y * y := int_sq_nonneg y
    have hcy : 0 ≤ c * (y * y) := Int.mul_nonneg hc hy
    omega
  · have ha_pos : 0 < a := by omega
    have hid := schur_complement_exact_identity a b c x y
    have hsq1 : 0 ≤ (a * x + b * y) * (a * x + b * y) := int_sq_nonneg (a * x + b * y)
    have hsq2 : 0 ≤ (a * c - b * b) * (y * y) := Int.mul_nonneg (by omega) (int_sq_nonneg y)
    have hprod : 0 ≤ a * quad2 a b c x y := by omega
    by_cases hq : 0 ≤ quad2 a b c x y
    · exact hq
    · have hqneg : 0 < -(quad2 a b c x y) := by omega
      have hmp : 0 < a * (-(quad2 a b c x y)) := Int.mul_pos ha_pos hqneg
      rw [Int.mul_neg] at hmp
      omega

/-- 3. **EXACT RAYLEIGH-QUOTIENT TRACE CEILING (`∀ a, b, c, x, y : Int`)**:
    For any PSD symmetric `2 × 2` matrix `M = [[a, b], [b, c]]`,
    `Q_M(x, y) ≤ Tr(M) * (x^2 + y^2) = (a + c) * (x^2 + y^2)`! -/
theorem rayleigh_quotient_trace_ceiling (a b c x y : Int)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hdet : b * b ≤ a * c) :
    quad2 a b c x y ≤ (a + c) * (x * x + y * y) := by
  -- Complement matrix `(a + c)I - M = [[c, -b], [-b, a]]` has identical determinant `c*a - (-b)^2 = a*c - b^2 >= 0`!
  have hcomp_det : (-b) * (-b) ≤ c * a := by
    rw [Int.neg_mul_neg, Int.mul_comm c a]
    exact hdet
  have hcomp := sylvester_2x2_psd c (-b) a x y hc ha hcomp_det
  unfold quad2 at hcomp ⊢
  have hnb : (-b) * (x * y) = -(b * (x * y)) := Int.neg_mul b (x * y)
  rw [hnb] at hcomp
  have hexp : (a + c) * (x * x + y * y) =
      a * (x * x) + a * (y * y) + c * (x * x) + c * (y * y) := by
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    omega
  omega

end FrontierLean.Bridges.SylvesterPSDAndSchurComplement

#print axioms FrontierLean.Bridges.SylvesterPSDAndSchurComplement.schur_complement_exact_identity
#print axioms FrontierLean.Bridges.SylvesterPSDAndSchurComplement.sylvester_2x2_psd
#print axioms FrontierLean.Bridges.SylvesterPSDAndSchurComplement.rayleigh_quotient_trace_ceiling
