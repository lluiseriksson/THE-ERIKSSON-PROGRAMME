/-!
# Universal 3D Lagrange Cross-Product, 4D Cauchy–Binet Exterior 2-Form & Grassmannian Gr(2,4) Plücker Identity Bridge
(Bridge #101 — Pure Constructive 4D Exterior Field-Strength & Plücker Geometry Core)

Proves **universally for ALL vectors `u, v ∈ Z^3` and `u, v ∈ Z^4`** with ZERO imports,
ZERO Mathlib, ZERO `sorry`, and ZERO `Classical.choice`:

1. **Exact 3D Lagrange / `2×3` Cauchy–Binet Identity (`∀ u, v ∈ Z^3`)**:
   - `‖u‖^2 ‖v‖^2 - ⟨u, v⟩^2 = (u1 v2 - u2 v1)^2 + (u2 v0 - u0 v2)^2 + (u0 v1 - u1 v0)^2 = ‖u × v‖^2 ≥ 0`!
2. **Exact 4D `2×4` Cauchy–Binet / Exterior 2-Form Norm Identity (`∀ u, v ∈ Z^4`)**:
   - For the 6 Plücker coordinates `p_{ij} = u_i v_j - u_j v_i` (`0 ≤ i < j ≤ 3`),
     $$\|u\|^2 \|v\|^2 - \langle u, v\rangle^2 = p_{01}^2 + p_{02}^2 + p_{03}^2 + p_{12}^2 + p_{13}^2 + p_{23}^2 = \|u \wedge v\|^2 \ge 0$$
3. **Exact 4D Grassmannian `Gr(2,4)` Plücker Quadratic Identity (`∀ u, v ∈ Z^4`)**:
   - `p_{01} p_{23} - p_{02} p_{13} + p_{03} p_{12} = 0`!
   - Directly proves that every simple/decomposable 4D 2-form `F = u ∧ v` has **identically zero
     Pontryagin topological charge density** `F ∧ F = 0` (so nonzero instanton charge `Q ≠ 0`
     REQUIRES genuinely non-decomposable 4D curvature)!
4. **Exact 3D Vector Triple-Product / BAC–CAB Identity (`∀ a, b, c ∈ Z^3`)**:
   - `a × (b × c) = ⟨a, c⟩ b - ⟨a, b⟩ c` entrywise for ALL `a, b, c ∈ Z^3`!

Toolchain: `leanprover/lean4:v4.36.0` (`0 sorry`, `0 warnings`, `0 Classical.choice`).
-/

namespace FrontierLean.Bridges.CauchyBinetPlucker4D

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z :=
  if hz : 0 ≤ z then Int.mul_nonneg hz hz
  else
    have h : 0 ≤ -z := by omega
    have h2 : 0 ≤ (-z) * (-z) := Int.mul_nonneg h h
    by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2; exact h2

private theorem sq_pair_diff (a b c d : Int) :
    (a * d - b * c) * (a * d - b * c) =
      (a * a) * (d * d) + (b * b) * (c * c) - 2 * ((a * c) * (b * d)) := by
  simp only [Int.sub_mul, Int.mul_sub]
  have t1 : (a * d) * (a * d) = (a * a) * (d * d) := by
    rw [Int.mul_assoc, ← Int.mul_assoc d a d, Int.mul_comm d a, Int.mul_assoc a d d, ← Int.mul_assoc]
  have t2 : (b * c) * (b * c) = (b * b) * (c * c) := by
    rw [Int.mul_assoc, ← Int.mul_assoc c b c, Int.mul_comm c b, Int.mul_assoc b c c, ← Int.mul_assoc]
  have t3 : (a * d) * (b * c) = (a * c) * (b * d) := by
    rw [Int.mul_assoc, ← Int.mul_assoc d b c, Int.mul_comm d b, Int.mul_assoc b d c,
        Int.mul_comm d c, ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d, ← Int.mul_assoc]
  have t4 : (b * c) * (a * d) = (a * c) * (b * d) := by
    rw [Int.mul_comm (b * c) (a * d), t3]
  omega

/-- 1. **EXACT 3D LAGRANGE / `2×3` CAUCHY–BINET IDENTITY (`∀ u, v ∈ Z^3`)**:
    `‖u‖^2 ‖v‖^2 - ⟨u, v⟩^2 = ‖u × v‖^2 ≥ 0`! -/
theorem lagrange_cauchy_binet_3d (u0 u1 u2 v0 v1 v2 : Int) :
    (u0 * u0 + u1 * u1 + u2 * u2) * (v0 * v0 + v1 * v1 + v2 * v2) -
    (u0 * v0 + u1 * v1 + u2 * v2) * (u0 * v0 + u1 * v1 + u2 * v2) =
      (u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0) +
      (u0 * v2 - u2 * v0) * (u0 * v2 - u2 * v0) +
      (u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) ∧
    (u0 * v0 + u1 * v1 + u2 * v2) * (u0 * v0 + u1 * v1 + u2 * v2) ≤
      (u0 * u0 + u1 * u1 + u2 * u2) * (v0 * v0 + v1 * v1 + v2 * v2) := by
  have h01 := sq_pair_diff u0 u1 v0 v1
  have h02 := sq_pair_diff u0 u2 v0 v2
  have h12 := sq_pair_diff u1 u2 v1 v2
  have hid :
      (u0 * u0 + u1 * u1 + u2 * u2) * (v0 * v0 + v1 * v1 + v2 * v2) -
      (u0 * v0 + u1 * v1 + u2 * v2) * (u0 * v0 + u1 * v1 + u2 * v2) =
      (u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0) +
      (u0 * v2 - u2 * v0) * (u0 * v2 - u2 * v0) +
      (u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) := by
    rw [h01, h02, h12]
    simp only [Int.add_mul, Int.mul_add]
    have d0 : (u0 * v0) * (u0 * v0) = (u0 * u0) * (v0 * v0) := by
      rw [Int.mul_assoc, ← Int.mul_assoc v0 u0 v0, Int.mul_comm v0 u0, Int.mul_assoc u0 v0 v0, ← Int.mul_assoc]
    have d1 : (u1 * v1) * (u1 * v1) = (u1 * u1) * (v1 * v1) := by
      rw [Int.mul_assoc, ← Int.mul_assoc v1 u1 v1, Int.mul_comm v1 u1, Int.mul_assoc u1 v1 v1, ← Int.mul_assoc]
    have d2 : (u2 * v2) * (u2 * v2) = (u2 * u2) * (v2 * v2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc v2 u2 v2, Int.mul_comm v2 u2, Int.mul_assoc u2 v2 v2, ← Int.mul_assoc]
    have c01 : (u1 * v1) * (u0 * v0) = (u0 * v0) * (u1 * v1) := Int.mul_comm _ _
    have c02 : (u2 * v2) * (u0 * v0) = (u0 * v0) * (u2 * v2) := Int.mul_comm _ _
    have c12 : (u2 * v2) * (u1 * v1) = (u1 * v1) * (u2 * v2) := Int.mul_comm _ _
    omega
  have s01 := int_sq_nonneg (u0 * v1 - u1 * v0)
  have s02 := int_sq_nonneg (u0 * v2 - u2 * v0)
  have s12 := int_sq_nonneg (u1 * v2 - u2 * v1)
  exact ⟨hid, by omega⟩

/-- 2. **EXACT 4D `2×4` CAUCHY–BINET / EXTERIOR 2-FORM NORM IDENTITY (`∀ u, v ∈ Z^4`)**:
    `‖u‖^2 ‖v‖^2 - ⟨u, v⟩^2 = ∑_{0 ≤ i < j ≤ 3} (u_i v_j - u_j v_i)^2 = ‖u ∧ v‖^2`! -/
theorem cauchy_binet_4d_exterior_2form (u0 u1 u2 u3 v0 v1 v2 v3 : Int) :
    (u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3) * (v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3) -
    (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3) * (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3) =
      (u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0) +
      (u0 * v2 - u2 * v0) * (u0 * v2 - u2 * v0) +
      (u0 * v3 - u3 * v0) * (u0 * v3 - u3 * v0) +
      (u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) +
      (u1 * v3 - u3 * v1) * (u1 * v3 - u3 * v1) +
      (u2 * v3 - u3 * v2) * (u2 * v3 - u3 * v2) := by
  have h01 := sq_pair_diff u0 u1 v0 v1
  have h02 := sq_pair_diff u0 u2 v0 v2
  have h03 := sq_pair_diff u0 u3 v0 v3
  have h12 := sq_pair_diff u1 u2 v1 v2
  have h13 := sq_pair_diff u1 u3 v1 v3
  have h23 := sq_pair_diff u2 u3 v2 v3
  rw [h01, h02, h03, h12, h13, h23]
  simp only [Int.add_mul, Int.mul_add]
  have d0 : (u0 * v0) * (u0 * v0) = (u0 * u0) * (v0 * v0) := by
    rw [Int.mul_assoc, ← Int.mul_assoc v0 u0 v0, Int.mul_comm v0 u0, Int.mul_assoc u0 v0 v0, ← Int.mul_assoc]
  have d1 : (u1 * v1) * (u1 * v1) = (u1 * u1) * (v1 * v1) := by
    rw [Int.mul_assoc, ← Int.mul_assoc v1 u1 v1, Int.mul_comm v1 u1, Int.mul_assoc u1 v1 v1, ← Int.mul_assoc]
  have d2 : (u2 * v2) * (u2 * v2) = (u2 * u2) * (v2 * v2) := by
    rw [Int.mul_assoc, ← Int.mul_assoc v2 u2 v2, Int.mul_comm v2 u2, Int.mul_assoc u2 v2 v2, ← Int.mul_assoc]
  have d3 : (u3 * v3) * (u3 * v3) = (u3 * u3) * (v3 * v3) := by
    rw [Int.mul_assoc, ← Int.mul_assoc v3 u3 v3, Int.mul_comm v3 u3, Int.mul_assoc u3 v3 v3, ← Int.mul_assoc]
  have c01 : (u1 * v1) * (u0 * v0) = (u0 * v0) * (u1 * v1) := Int.mul_comm _ _
  have c02 : (u2 * v2) * (u0 * v0) = (u0 * v0) * (u2 * v2) := Int.mul_comm _ _
  have c03 : (u3 * v3) * (u0 * v0) = (u0 * v0) * (u3 * v3) := Int.mul_comm _ _
  have c12 : (u2 * v2) * (u1 * v1) = (u1 * v1) * (u2 * v2) := Int.mul_comm _ _
  have c13 : (u3 * v3) * (u1 * v1) = (u1 * v1) * (u3 * v3) := Int.mul_comm _ _
  have c23 : (u3 * v3) * (u2 * v2) = (u2 * v2) * (u3 * v3) := Int.mul_comm _ _
  omega

/-- 3. **EXACT 4D GRASSMANNIAN `Gr(2,4)` PLÜCKER QUADRATIC IDENTITY (`∀ u, v ∈ Z^4`)**:
    `p_{01} p_{23} - p_{02} p_{13} + p_{03} p_{12} = 0` (`F ∧ F = 0` for decomposable 2-forms)! -/
theorem grassmannian_gr24_plucker_identity (u0 u1 u2 u3 v0 v1 v2 v3 : Int) :
    (u0 * v1 - u1 * v0) * (u2 * v3 - u3 * v2) -
    (u0 * v2 - u2 * v0) * (u1 * v3 - u3 * v1) +
    (u0 * v3 - u3 * v0) * (u1 * v2 - u2 * v1) = 0 := by
  simp only [Int.sub_mul, Int.mul_sub]
  have norm4 : ∀ a b c d : Int, (a * b) * (c * d) = (a * c) * (b * d) := by
    intro a b c d
    rw [Int.mul_assoc, ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d, ← Int.mul_assoc]
  have s1 : (u0 * v1) * (u2 * v3) = (u0 * u2) * (v1 * v3) := norm4 _ _ _ _
  have s2 : (u0 * v1) * (u3 * v2) = (u0 * u3) * (v1 * v2) := norm4 _ _ _ _
  have s3 : (u1 * v0) * (u2 * v3) = (u1 * u2) * (v0 * v3) := norm4 _ _ _ _
  have s4 : (u1 * v0) * (u3 * v2) = (u1 * u3) * (v0 * v2) := norm4 _ _ _ _
  have s5 : (u0 * v2) * (u1 * v3) = (u0 * u1) * (v2 * v3) := norm4 _ _ _ _
  have s6 : (u0 * v2) * (u3 * v1) = (u0 * u3) * (v1 * v2) := by
    rw [norm4, Int.mul_comm v2 v1]
  have s7 : (u2 * v0) * (u1 * v3) = (u1 * u2) * (v0 * v3) := by
    rw [norm4, Int.mul_comm u2 u1]
  have s8 : (u2 * v0) * (u3 * v1) = (u2 * u3) * (v0 * v1) := norm4 _ _ _ _
  have s9 : (u0 * v3) * (u1 * v2) = (u0 * u1) * (v2 * v3) := by
    rw [norm4, Int.mul_comm v3 v2]
  have s10 : (u0 * v3) * (u2 * v1) = (u0 * u2) * (v1 * v3) := by
    rw [norm4, Int.mul_comm v3 v1]
  have s11 : (u3 * v0) * (u1 * v2) = (u1 * u3) * (v0 * v2) := by
    rw [norm4, Int.mul_comm u3 u1]
  have s12 : (u3 * v0) * (u2 * v1) = (u2 * u3) * (v0 * v1) := by
    rw [norm4, Int.mul_comm u3 u2]
  omega

/-- 4. **EXACT 3D VECTOR TRIPLE-PRODUCT (BAC–CAB) IDENTITY (`∀ a, b, c ∈ Z^3`)**:
    `a × (b × c) = ⟨a, c⟩ b - ⟨a, b⟩ c` entrywise! -/
theorem vector_triple_product_bac_cab (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int) :
    let bc0 := b1 * c2 - b2 * c1
    let bc1 := b2 * c0 - b0 * c2
    let bc2 := b0 * c1 - b1 * c0
    let ac := a0 * c0 + a1 * c1 + a2 * c2
    let ab := a0 * b0 + a1 * b1 + a2 * b2
    (a1 * bc2 - a2 * bc1 = ac * b0 - ab * c0) ∧
    (a2 * bc0 - a0 * bc2 = ac * b1 - ab * c1) ∧
    (a0 * bc1 - a1 * bc0 = ac * b2 - ab * c2) := by
  dsimp only
  have comm : ∀ x y : Int, x * y = y * x := Int.mul_comm
  have assoc : ∀ x y z : Int, (x * y) * z = x * (y * z) := Int.mul_assoc
  have r3 : ∀ x y z : Int, (x * y) * z = x * (z * y) := by
    intro x y z; rw [assoc, comm y z]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Int.mul_sub, Int.add_mul]
    have h1 : a0 * c0 * b0 = a0 * b0 * c0 := by rw [assoc, comm c0 b0, ← assoc]
    have h2 : a1 * (b0 * c1) = a1 * c1 * b0 := by rw [comm b0 c1, ← assoc]
    have h3 : a1 * (b1 * c0) = a1 * b1 * c0 := (assoc _ _ _).symm
    have h4 : a2 * (b2 * c0) = a2 * b2 * c0 := (assoc _ _ _).symm
    have h5 : a2 * (b0 * c2) = a2 * c2 * b0 := by rw [comm b0 c2, ← assoc]
    omega
  · simp only [Int.mul_sub, Int.add_mul]
    have h1 : a1 * c1 * b1 = a1 * b1 * c1 := by rw [assoc, comm c1 b1, ← assoc]
    have h2 : a2 * (b1 * c2) = a2 * c2 * b1 := by rw [comm b1 c2, ← assoc]
    have h3 : a2 * (b2 * c1) = a2 * b2 * c1 := (assoc _ _ _).symm
    have h4 : a0 * (b0 * c1) = a0 * b0 * c1 := (assoc _ _ _).symm
    have h5 : a0 * (b1 * c0) = a0 * c0 * b1 := by rw [comm b1 c0, ← assoc]
    omega
  · simp only [Int.mul_sub, Int.add_mul]
    have h1 : a2 * c2 * b2 = a2 * b2 * c2 := by rw [assoc, comm c2 b2, ← assoc]
    have h2 : a0 * (b2 * c0) = a0 * c0 * b2 := by rw [comm b2 c0, ← assoc]
    have h3 : a0 * (b0 * c2) = a0 * b0 * c2 := (assoc _ _ _).symm
    have h4 : a1 * (b1 * c2) = a1 * b1 * c2 := (assoc _ _ _).symm
    have h5 : a1 * (b2 * c1) = a1 * c1 * b2 := by rw [comm b2 c1, ← assoc]
    omega

end FrontierLean.Bridges.CauchyBinetPlucker4D

#print axioms FrontierLean.Bridges.CauchyBinetPlucker4D.lagrange_cauchy_binet_3d
#print axioms FrontierLean.Bridges.CauchyBinetPlucker4D.cauchy_binet_4d_exterior_2form
#print axioms FrontierLean.Bridges.CauchyBinetPlucker4D.grassmannian_gr24_plucker_identity
#print axioms FrontierLean.Bridges.CauchyBinetPlucker4D.vector_triple_product_bac_cab
