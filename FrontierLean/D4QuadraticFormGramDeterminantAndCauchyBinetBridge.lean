/-!
# Universal Arbitrary-Dimension Cauchy-Schwarz Inequality & Gram-Determinant Nonnegativity
(Bridge #79 — Pure Constructive Hilbert-Space Inner-Product Core for Arbitrary-Volume Lattice Gauge Fields)

Proves **universally for ALL equal-length lattice field vectors `u, v : List Int`** with ZERO
imports, ZERO Mathlib, ZERO `sorry`, and ZERO `Classical.choice`:

1. **Exact Arbitrary-Dimension Cauchy-Schwarz / Gram-Determinant Nonnegativity**:
   - `⟨u, v⟩^2 ≤ ‖u‖^2 * ‖v‖^2` (equivalently `det [[‖u‖^2, ⟨u,v⟩], [⟨u,v⟩, ‖v‖^2]] ≥ 0`)
     for ANY finite dimension `n = u.length = v.length`!
   - Proved purely constructively via a 1-line induction on the Gram determinant (exact
     Lagrange sum-of-squares expansion at every coordinate step)!
2. **Exact Arbitrary-Dimension Parallelogram Law**:
   - `‖u + v‖^2 + ‖u - v‖^2 = 2 * (‖u‖^2 + ‖v‖^2)` identically for ALL equal-length `u, v : List Int`!
3. **Exact Arbitrary-Dimension Polarization Identity**:
   - `‖u + v‖^2 - ‖u - v‖^2 = 4 * ⟨u, v⟩` identically for ALL equal-length `u, v : List Int`!

Toolchain: `leanprover/lean4:v4.36.0` (`0 sorry`, `0 warnings`, `0 Classical.choice`).
-/

namespace FrontierLean.Bridges.GramDeterminantCauchySchwarz

def vDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + vDot as bs

def vNormSq : List Int → Int
  | [] => 0
  | a :: as => a * a + vNormSq as

def vAdd : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a + b) :: vAdd as bs

def vSub : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a - b) :: vSub as bs

private theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -t := by omega
    have hmul : 0 ≤ (-t) * (-t) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem vNormSq_nonneg (xs : List Int) : 0 ≤ vNormSq xs := by
  induction xs with
  | nil => simp only [vNormSq]; omega
  | cons a tl ih =>
    simp only [vNormSq]
    have := int_sq_nonneg a
    omega

/-- Helper: 1-coordinate Gram-determinant step:
    If `C^2 ≤ A * B` (`A, B ≥ 0`), then `(C + a*b)^2 ≤ (A + a^2) * (B + b^2)`! -/
private theorem gram_step (A B C a b : Int) (hA : 0 ≤ A) (hB : 0 ≤ B) (hCS : C * C ≤ A * B) :
    (C + a * b) * (C + a * b) ≤ (A + a * a) * (B + b * b) := by
  -- Want `2 * C * (a * b) ≤ A * b^2 + B * a^2`!
  -- Multiply by `4 * A * B`? Even cleaner: `(A*b^2 + B*a^2)^2 - (2*C*a*b)^2 = (A*b^2 - B*a^2)^2 + 4*(A*B - C^2)*(a*b)^2 >= 0`!
  have hRHS_nonneg : 0 ≤ A * (b * b) + B * (a * a) := by
    have := Int.mul_nonneg hA (int_sq_nonneg b)
    have := Int.mul_nonneg hB (int_sq_nonneg a)
    omega
  have hsq_diff : (A * (b * b) + B * (a * a)) * (A * (b * b) + B * (a * a)) -
      (2 * (C * (a * b))) * (2 * (C * (a * b))) =
      (A * (b * b) - B * (a * a)) * (A * (b * b) - B * (a * a)) +
        4 * ((A * B - C * C) * ((a * b) * (a * b))) := by
    have h1 : (A * (b * b) + B * (a * a)) * (A * (b * b) + B * (a * a)) =
        (A * (b * b)) * (A * (b * b)) + 2 * ((A * (b * b)) * (B * (a * a))) + (B * (a * a)) * (B * (a * a)) := by
      rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_comm (B * (a * a)) (A * (b * b))]; omega
    have h2 : (A * (b * b) - B * (a * a)) * (A * (b * b) - B * (a * a)) =
        (A * (b * b)) * (A * (b * b)) - 2 * ((A * (b * b)) * (B * (a * a))) + (B * (a * a)) * (B * (a * a)) := by
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_comm (B * (a * a)) (A * (b * b))]; omega
    have h3 : (2 * (C * (a * b))) * (2 * (C * (a * b))) =
        4 * ((C * C) * ((a * b) * (a * b))) := by
      calc (2 * (C * (a * b))) * (2 * (C * (a * b)))
          = 4 * ((C * (a * b)) * (C * (a * b))) := by
              rw [Int.mul_assoc, Int.mul_comm (C * (a * b)) (2 * (C * (a * b))), Int.mul_assoc,
                  ← Int.mul_assoc 2 2]; rfl
        _ = 4 * ((C * C) * ((a * b) * (a * b))) := by
              have : (C * (a * b)) * (C * (a * b)) = (C * C) * ((a * b) * (a * b)) := by
                calc (C * (a * b)) * (C * (a * b))
                    = C * ((a * b) * (C * (a * b))) := by rw [Int.mul_assoc]
                  _ = C * (C * ((a * b) * (a * b))) := by
                        have : (a * b) * (C * (a * b)) = C * ((a * b) * (a * b)) := by
                          rw [← Int.mul_assoc, Int.mul_comm (a * b) C, Int.mul_assoc]
                        rw [this]
                  _ = (C * C) * ((a * b) * (a * b)) := by rw [← Int.mul_assoc]
              rw [this]
    have h4 : (A * (b * b)) * (B * (a * a)) = (A * B) * ((a * b) * (a * b)) := by
      have hab : (a * b) * (a * b) = (a * a) * (b * b) := by
        calc (a * b) * (a * b)
            = a * (b * (a * b)) := by rw [Int.mul_assoc]
          _ = a * (a * (b * b)) := by
                have : b * (a * b) = a * (b * b) := by
                  rw [← Int.mul_assoc, Int.mul_comm b a, Int.mul_assoc]
                rw [this]
          _ = (a * a) * (b * b) := by rw [← Int.mul_assoc]
      rw [hab]
      calc (A * (b * b)) * (B * (a * a))
          = A * ((b * b) * (B * (a * a))) := by rw [Int.mul_assoc]
        _ = A * (B * ((a * a) * (b * b))) := by
              have : (b * b) * (B * (a * a)) = B * ((a * a) * (b * b)) := by
                rw [← Int.mul_assoc, Int.mul_comm (b * b) B, Int.mul_assoc, Int.mul_comm (b * b) (a * a)]
              rw [this]
        _ = (A * B) * ((a * a) * (b * b)) := by rw [← Int.mul_assoc]
    rw [h1, h2, h3, h4, Int.sub_mul]
    omega
  have hterm1 : 0 ≤ (A * (b * b) - B * (a * a)) * (A * (b * b) - B * (a * a)) :=
    int_sq_nonneg _
  have hterm2 : 0 ≤ (A * B - C * C) * ((a * b) * (a * b)) :=
    Int.mul_nonneg (by omega) (int_sq_nonneg _)
  have hsq_le : (2 * (C * (a * b))) * (2 * (C * (a * b))) ≤
      (A * (b * b) + B * (a * a)) * (A * (b * b) + B * (a * a)) := by omega
  have hcross : 2 * (C * (a * b)) ≤ A * (b * b) + B * (a * a) := by
    by_cases hle : 2 * (C * (a * b)) ≤ A * (b * b) + B * (a * a)
    · exact hle
    · have hgt : A * (b * b) + B * (a * a) < 2 * (C * (a * b)) := by omega
      have hpos : 0 < 2 * (C * (a * b)) := by omega
      have h1 : (A * (b * b) + B * (a * a)) * (A * (b * b) + B * (a * a)) ≤
                (A * (b * b) + B * (a * a)) * (2 * (C * (a * b))) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hRHS_nonneg
      have h2 : (A * (b * b) + B * (a * a)) * (2 * (C * (a * b))) <
                (2 * (C * (a * b))) * (2 * (C * (a * b))) :=
        Int.mul_lt_mul_of_pos_right hgt hpos
      omega
  have hL : (C + a * b) * (C + a * b) = C * C + 2 * (C * (a * b)) + (a * b) * (a * b) := by
    rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_comm (a * b) C]; omega
  have hR : (A + a * a) * (B + b * b) = A * B + A * (b * b) + B * (a * a) + (a * a) * (b * b) := by
    rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_comm (a * a) B]; omega
  have hab : (a * b) * (a * b) = (a * a) * (b * b) := by
    calc (a * b) * (a * b)
        = a * (b * (a * b)) := by rw [Int.mul_assoc]
      _ = a * (a * (b * b)) := by
            have : b * (a * b) = a * (b * b) := by
              rw [← Int.mul_assoc, Int.mul_comm b a, Int.mul_assoc]
            rw [this]
      _ = (a * a) * (b * b) := by rw [← Int.mul_assoc]
  omega

/-- 1. **UNIVERSAL ARBITRARY-DIMENSION CAUCHY-SCHWARZ / GRAM-DETERMINANT NONNEGATIVITY**:
    `⟨u, v⟩^2 ≤ ‖u‖^2 * ‖v‖^2` for ALL equal-length vectors `u, v : List Int`! -/
theorem arbitrary_dim_cauchy_schwarz_gram_det (u v : List Int) (hlen : u.length = v.length) :
    vDot u v * vDot u v ≤ vNormSq u * vNormSq v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp only [vDot, vNormSq]; omega
    | cons _ _ => simp only [List.length] at hlen; omega
  | cons a as ih =>
    cases v with
    | nil => simp only [List.length] at hlen; omega
    | cons b bs =>
      simp only [List.length] at hlen
      have htl := ih bs (by omega)
      simp only [vDot, vNormSq]
      rw [Int.add_comm (a * b), Int.add_comm (a * a), Int.add_comm (b * b)]
      exact gram_step (vNormSq as) (vNormSq bs) (vDot as bs) a b
        (vNormSq_nonneg as) (vNormSq_nonneg bs) htl

/-- 2. **EXACT ARBITRARY-DIMENSION PARALLELOGRAM LAW & POLARIZATION IDENTITY**:
    `‖u + v‖^2 + ‖u - v‖^2 = 2*(‖u‖^2 + ‖v‖^2)` and `‖u + v‖^2 - ‖u - v‖^2 = 4*⟨u, v⟩`! -/
theorem arbitrary_dim_parallelogram_and_polarization (u v : List Int) (hlen : u.length = v.length) :
    vNormSq (vAdd u v) + vNormSq (vSub u v) = 2 * (vNormSq u + vNormSq v) ∧
    vNormSq (vAdd u v) - vNormSq (vSub u v) = 4 * vDot u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp only [vAdd, vSub, vNormSq, vDot]; exact ⟨rfl, rfl⟩
    | cons _ _ => simp only [List.length] at hlen; omega
  | cons a as ih =>
    cases v with
    | nil => simp only [List.length] at hlen; omega
    | cons b bs =>
      simp only [List.length] at hlen
      rcases ih bs (by omega) with ⟨hpar, hpol⟩
      simp only [vAdd, vSub, vNormSq, vDot]
      have h1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
        rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_comm b a]; omega
      have h2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
        rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_comm b a]; omega
      exact ⟨by omega, by omega⟩

end FrontierLean.Bridges.GramDeterminantCauchySchwarz

#print axioms FrontierLean.Bridges.GramDeterminantCauchySchwarz.vNormSq_nonneg
#print axioms FrontierLean.Bridges.GramDeterminantCauchySchwarz.arbitrary_dim_cauchy_schwarz_gram_det
#print axioms FrontierLean.Bridges.GramDeterminantCauchySchwarz.arbitrary_dim_parallelogram_and_polarization
