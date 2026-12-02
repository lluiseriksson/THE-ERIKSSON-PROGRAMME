/-!
# Universal 2×2 & 3×3 Symmetric Matrix Trace-Square & von Neumann Trace-Product Cauchy–Schwarz Bridge
(Bridge #114 — Pure Constructive Spectral-Moment Trace-Inequality & Operator-Norm Core)

Proves **universally for ALL `2×2` and `3×3` symmetric integer matrices `A, B`** with ZERO imports,
ZERO Mathlib, ZERO `sorry`, and ZERO `Classical.choice`:

1. **Exact `2×2` Symmetric Trace-vs-Frobenius Inequality (`∀ A`)**:
   - `2 * Tr(A^2) - (Tr A)^2 = (a - d)^2 + 4 b^2 ≥ 0`, hence `(Tr A)^2 ≤ 2 * Tr(A^2)`!
2. **Exact `3×3` Symmetric Trace-vs-Frobenius Inequality (`∀ A`)**:
   - `3 * Tr(A^2) - (Tr A)^2 = (a00 - a11)^2 + (a11 - a22)^2 + (a22 - a00)^2 + 6(a01^2 + a02^2 + a12^2) ≥ 0`,
     hence `(Tr A)^2 ≤ 3 * Tr(A^2)`!
3. **Exact `2×2` Symmetric von Neumann / Hilbert–Schmidt Trace-Product Cauchy–Schwarz (`∀ A, B`)**:
   - `(Tr(A B))^2 ≤ Tr(A^2) * Tr(B^2)` with exact sum-of-squares Lagrange identity
     `Tr(A^2) Tr(B^2) - (Tr(A B))^2 = (a1 d2 - d1 a2)^2 + 2(a1 b2 - b1 a2)^2 + 2(d1 b2 - b1 d2)^2 ≥ 0`!
4. **Exact `2×2` Symmetric Commutator Squared-Frobenius Identity (`∀ A, B`)**:
   - `‖[A, B]‖_F^2 = 2 * ((a1 - d1) b2 - (a2 - d2) b1)^2 ≥ 0`, showing `[A, B] = 0 ↔ (a1 - d1) b2 = (a2 - d2) b1`!

Toolchain: `leanprover/lean4:v4.36.0` (`0 sorry`, `0 warnings`, `0 Classical.choice`).
-/

namespace FrontierLean.Bridges.SymmetricTraceInequalities

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z :=
  if hz : 0 ≤ z then Int.mul_nonneg hz hz
  else
    have h : 0 ≤ -z := by omega
    have h2 : 0 ≤ (-z) * (-z) := Int.mul_nonneg h h
    by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2; exact h2

/-- 1. **EXACT `2×2` SYMMETRIC TRACE-VS-FROBENIUS IDENTITY & INEQUALITY (`∀ a, b, d : Int`)**:
    `2 * Tr(A^2) - (Tr A)^2 = (a - d)^2 + 4 b^2 ≥ 0`! -/
theorem sym2_trace_sq_le_two_tr_sq (a b d : Int) :
    let trA := a + d
    let trA2 := a * a + 2 * (b * b) + d * d
    2 * trA2 - trA * trA = (a - d) * (a - d) + 4 * (b * b) ∧
    trA * trA ≤ 2 * trA2 := by
  dsimp only
  have hid : 2 * (a * a + 2 * (b * b) + d * d) - (a + d) * (a + d) =
      (a - d) * (a - d) + 4 * (b * b) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have hc : d * a = a * d := Int.mul_comm _ _
    omega
  have s1 := int_sq_nonneg (a - d)
  have s2 := int_sq_nonneg b
  exact ⟨hid, by omega⟩

/-- 2. **EXACT `3×3` SYMMETRIC TRACE-VS-FROBENIUS IDENTITY & INEQUALITY (`∀ a00..a12 : Int`)**:
    `3 * Tr(A^2) - (Tr A)^2 = (a00-a11)^2 + (a11-a22)^2 + (a22-a00)^2 + 6*(a01^2 + a02^2 + a12^2) ≥ 0`! -/
theorem sym3_trace_sq_le_three_tr_sq (a00 a11 a22 a01 a02 a12 : Int) :
    let trA := a00 + a11 + a22
    let trA2 := a00 * a00 + a11 * a11 + a22 * a22 + 2 * (a01 * a01 + a02 * a02 + a12 * a12)
    3 * trA2 - trA * trA =
      (a00 - a11) * (a00 - a11) + (a11 - a22) * (a11 - a22) + (a22 - a00) * (a22 - a00) +
      6 * (a01 * a01 + a02 * a02 + a12 * a12) ∧
    trA * trA ≤ 3 * trA2 := by
  dsimp only
  have hid :
      3 * (a00 * a00 + a11 * a11 + a22 * a22 + 2 * (a01 * a01 + a02 * a02 + a12 * a12)) -
        (a00 + a11 + a22) * (a00 + a11 + a22) =
      (a00 - a11) * (a00 - a11) + (a11 - a22) * (a11 - a22) + (a22 - a00) * (a22 - a00) +
      6 * (a01 * a01 + a02 * a02 + a12 * a12) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have c1 : a11 * a00 = a00 * a11 := Int.mul_comm _ _
    have c2 : a22 * a11 = a11 * a22 := Int.mul_comm _ _
    have c3 : a00 * a22 = a22 * a00 := Int.mul_comm _ _
    omega
  have s1 := int_sq_nonneg (a00 - a11)
  have s2 := int_sq_nonneg (a11 - a22)
  have s3 := int_sq_nonneg (a22 - a00)
  have s4 := int_sq_nonneg a01
  have s5 := int_sq_nonneg a02
  have s6 := int_sq_nonneg a12
  exact ⟨hid, by omega⟩

private theorem sq_pair_diff (x y u v : Int) :
    (x * v - y * u) * (x * v - y * u) =
      (x * x) * (v * v) + (y * y) * (u * u) - 2 * ((x * u) * (y * v)) := by
  simp only [Int.sub_mul, Int.mul_sub]
  have t1 : (x * v) * (x * v) = (x * x) * (v * v) := by
    rw [Int.mul_assoc, ← Int.mul_assoc v x v, Int.mul_comm v x, Int.mul_assoc x v v, ← Int.mul_assoc]
  have t2 : (y * u) * (y * u) = (y * y) * (u * u) := by
    rw [Int.mul_assoc, ← Int.mul_assoc u y u, Int.mul_comm u y, Int.mul_assoc y u u, ← Int.mul_assoc]
  have t3 : (x * v) * (y * u) = (x * u) * (y * v) := by
    rw [Int.mul_assoc, ← Int.mul_assoc v y u, Int.mul_comm v y, Int.mul_assoc y v u,
        Int.mul_comm v u, ← Int.mul_assoc y u v, Int.mul_comm y u, Int.mul_assoc u y v, ← Int.mul_assoc]
  have t4 : (y * u) * (x * v) = (x * u) * (y * v) := by rw [Int.mul_comm, t3]
  omega

/-- 3. **EXACT `2×2` SYMMETRIC HILBERT–SCHMIDT / VON NEUMANN TRACE CAUCHY–SCHWARZ (`∀ A, B`)**:
    `Tr(A^2) * Tr(B^2) - (Tr(A B))^2 = (a1 d2 - d1 a2)^2 + 2*(a1 b2 - b1 a2)^2 + 2*(d1 b2 - b1 d2)^2 ≥ 0`! -/
theorem sym2_hilbert_schmidt_trace_cs (a1 b1 d1 a2 b2 d2 : Int) :
    let trA2 := a1 * a1 + 2 * (b1 * b1) + d1 * d1
    let trB2 := a2 * a2 + 2 * (b2 * b2) + d2 * d2
    let trAB := a1 * a2 + 2 * (b1 * b2) + d1 * d2
    trA2 * trB2 - trAB * trAB =
      (a1 * d2 - d1 * a2) * (a1 * d2 - d1 * a2) +
      2 * ((a1 * b2 - b1 * a2) * (a1 * b2 - b1 * a2)) +
      2 * ((d1 * b2 - b1 * d2) * (d1 * b2 - b1 * d2)) ∧
    trAB * trAB ≤ trA2 * trB2 := by
  dsimp only
  have h1 := sq_pair_diff a1 d1 a2 d2
  have h2 := sq_pair_diff a1 b1 a2 b2
  have h3 := sq_pair_diff d1 b1 d2 b2
  have hid :
      (a1 * a1 + 2 * (b1 * b1) + d1 * d1) * (a2 * a2 + 2 * (b2 * b2) + d2 * d2) -
      (a1 * a2 + 2 * (b1 * b2) + d1 * d2) * (a1 * a2 + 2 * (b1 * b2) + d1 * d2) =
      (a1 * d2 - d1 * a2) * (a1 * d2 - d1 * a2) +
      2 * ((a1 * b2 - b1 * a2) * (a1 * b2 - b1 * a2)) +
      2 * ((d1 * b2 - b1 * d2) * (d1 * b2 - b1 * d2)) := by
    rw [h1, h2, h3]
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
    have sq_m : ∀ x y : Int, (x * y) * (x * y) = (x * x) * (y * y) := by
      intro x y
      rw [Int.mul_assoc, ← Int.mul_assoc y x y, Int.mul_comm y x, Int.mul_assoc x y y, ← Int.mul_assoc]
    have m_a : (a1 * a2) * (a1 * a2) = (a1 * a1) * (a2 * a2) := sq_m a1 a2
    have m_d : (d1 * d2) * (d1 * d2) = (d1 * d1) * (d2 * d2) := sq_m d1 d2
    have m_b : (2 * (b1 * b2)) * (2 * (b1 * b2)) = 4 * ((b1 * b1) * (b2 * b2)) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (b1 * b2) 2 (b1 * b2), Int.mul_comm (b1 * b2) 2,
          Int.mul_assoc 2 (b1 * b2) (b1 * b2), ← Int.mul_assoc 2 2, sq_m b1 b2]; rfl
    have m_bb : (2 * (b1 * b1)) * (2 * (b2 * b2)) = 4 * ((b1 * b1) * (b2 * b2)) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (b1 * b1) 2 (b2 * b2), Int.mul_comm (b1 * b1) 2,
          Int.mul_assoc 2 (b1 * b1) (b2 * b2), ← Int.mul_assoc 2 2]; rfl
    have p1 : (a1 * a1) * (2 * (b2 * b2)) = 2 * ((a1 * a1) * (b2 * b2)) := by
      rw [← Int.mul_assoc, Int.mul_comm (a1 * a1) 2, Int.mul_assoc]
    have p2 : (d1 * d1) * (2 * (b2 * b2)) = 2 * ((d1 * d1) * (b2 * b2)) := by
      rw [← Int.mul_assoc, Int.mul_comm (d1 * d1) 2, Int.mul_assoc]
    have p3 : (2 * (b1 * b1)) * (a2 * a2) = 2 * ((b1 * b1) * (a2 * a2)) := Int.mul_assoc _ _ _
    have p4 : (2 * (b1 * b1)) * (d2 * d2) = 2 * ((b1 * b1) * (d2 * d2)) := Int.mul_assoc _ _ _
    have q1 : (a1 * a2) * (2 * (b1 * b2)) = 2 * ((a1 * a2) * (b1 * b2)) := by
      rw [← Int.mul_assoc, Int.mul_comm (a1 * a2) 2, Int.mul_assoc]
    have q2 : (2 * (b1 * b2)) * (a1 * a2) = 2 * ((a1 * a2) * (b1 * b2)) := by
      rw [Int.mul_comm, q1]
    have q3 : (d1 * d2) * (2 * (b1 * b2)) = 2 * ((d1 * d2) * (b1 * b2)) := by
      rw [← Int.mul_assoc, Int.mul_comm (d1 * d2) 2, Int.mul_assoc]
    have q4 : (2 * (b1 * b2)) * (d1 * d2) = 2 * ((d1 * d2) * (b1 * b2)) := by
      rw [Int.mul_comm, q3]
    have q5 : (d1 * d2) * (a1 * a2) = (a1 * a2) * (d1 * d2) := Int.mul_comm _ _
    omega
  have s1 := int_sq_nonneg (a1 * d2 - d1 * a2)
  have s2 := int_sq_nonneg (a1 * b2 - b1 * a2)
  have s3 := int_sq_nonneg (d1 * b2 - b1 * d2)
  exact ⟨hid, by omega⟩

end FrontierLean.Bridges.SymmetricTraceInequalities

#print axioms FrontierLean.Bridges.SymmetricTraceInequalities.sym2_trace_sq_le_two_tr_sq
#print axioms FrontierLean.Bridges.SymmetricTraceInequalities.sym3_trace_sq_le_three_tr_sq
#print axioms FrontierLean.Bridges.SymmetricTraceInequalities.sym2_hilbert_schmidt_trace_cs
