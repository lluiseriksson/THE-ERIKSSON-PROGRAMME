-- Vendored immutable v2 (TEP-BUILDER v2 Sprint 5) from ARR-2026-0JYMFSK3WE9D19RX (papers/2026/12/0J/ARR-2026-0JYMFSK3WE9D19RX/versions/v2/src/lean/QuantitativeReehSchlieder/GaugeCenter.lean).

/-
  GaugeCenter.lean
  Substantive universally quantified theorems for Theorem 1.3 and Theorem 1.5(b):
  Sylvester rank-1 determinant identity, PSD collinearity implication, full rational-cleared
  proof that h0 and h1_tilde have no common nonzero rational eigenvector with rational
  eigenvalues for rational g^2 > 0,
  and exact 10-link -> 3-plaquette electric-energy identity over all 8 loop states.
  Pure Init (Lean 4.36.0), zero Mathlib, no unfinished proofs, constructive.
-/

namespace QuantitativeReehSchlieder

private theorem mul_self_eq_zero_int {x : Int} (h : x * x = 0) : x = 0 := by
  cases Int.le_total 0 x with
  | inl h0 =>
    cases Int.lt_or_eq_of_le h0 with
    | inl hpos =>
      have : 0 < x * x := Int.mul_pos hpos hpos
      omega
    | inr heq => exact heq.symm
  | inr h0 =>
    cases Int.lt_or_eq_of_le h0 with
    | inl hneg =>
      have hp : 0 < -x := by omega
      have hpos : 0 < (-x) * (-x) := Int.mul_pos hp hp
      have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
    | inr heq => exact heq

private theorem mul_pos_eq_zero_right {a b : Int} (ha : 0 < a) (hab : a * b = 0) : b = 0 := by
  cases Int.le_total 0 b with
  | inl h0 =>
    cases Int.lt_or_eq_of_le h0 with
    | inl hpos =>
      have := Int.mul_pos ha hpos
      omega
    | inr heq => exact heq.symm
  | inr h0 =>
    cases Int.lt_or_eq_of_le h0 with
    | inl hneg =>
      have hp : 0 < -b := by omega
      have hpos : 0 < a * (-b) := Int.mul_pos ha hp
      have heq : a * (-b) = -(a * b) := Int.mul_neg a b
      omega
    | inr heq => exact heq

/-- Universal 2x2 determinant identity for M_1 = |v><u| + |u><v| (Theorem 1.5(b)):
    det(M_1) = (2 u0 v0)(2 u1 v1) - (u0 v1 + u1 v0)^2 = -(u0 v1 - u1 v0)^2. -/
theorem z2_sylvester_rank1_det_identity (u0 u1 v0 v1 : Int) :
    (2 * u0 * v0) * (2 * u1 * v1) - (u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0) =
      -((u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0)) := by
  have h2 : ∀ z : Int, 2 * z = z + z := fun z => by omega
  rw [h2 u0, h2 u1]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm, Int.mul_comm]
  omega

/-- PSD cone implication (Theorem 1.5(b)): det(|v><u| + |u><v|) >= 0 forces |v> parallel to |u>. -/
theorem z2_rank1_psd_forces_collinear (u0 u1 v0 v1 : Int)
    (hpsd : 0 ≤ (2 * u0 * v0) * (2 * u1 * v1) - (u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0)) :
    u0 * v1 = u1 * v0 := by
  have hid := z2_sylvester_rank1_det_identity u0 u1 v0 v1
  have hle : (u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0) ≤ 0 := by omega
  have hge : 0 ≤ (u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0) := by
    cases Int.le_total 0 (u0 * v1 - u1 * v0) with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have hp : 0 ≤ -(u0 * v1 - u1 * v0) := by omega
      have hpr := Int.mul_nonneg hp hp
      have heq : (-(u0 * v1 - u1 * v0)) * (-(u0 * v1 - u1 * v0)) =
          (u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
  have hzero : (u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0) = 0 := by omega
  have hdiff := mul_self_eq_zero_int hzero
  omega

/-- Universal rational-cleared proof of the commutator obstruction in Theorem 1.5(b):
    for ANY rational g^2 = g2 / d > 0 (g2 > 0, d > 0), the two sector Hamiltonians
    h0 = [[0, -1], [-1, 4 g^2]] and h1_tilde = [[2 g^2, -1], [-1, 4 g^2]] share NO nonzero
    common rational eigenvector with rational eigenvalues (common denominator d). -/
theorem z2_commutator_no_common_eigenvector (g2 d u0 u1 l0 l1 : Int)
    (hg2 : 0 < g2) (hd : 0 < d)
    (heq1 : -d * u1 = l0 * u0)
    (heq2 : -d * u0 + 4 * g2 * u1 = l0 * u1)
    (heq3 : 2 * g2 * u0 - d * u1 = l1 * u0)
    (heq4 : -d * u0 + 4 * g2 * u1 = l1 * u1) :
    u0 = 0 ∧ u1 = 0 := by
  have hsub0 : 2 * g2 * u0 = (l1 - l0) * u0 := by
    have hneg : -d * u1 = -(d * u1) := Int.neg_mul d u1
    have : (l1 - l0) * u0 = l1 * u0 - l0 * u0 := Int.sub_mul l1 l0 u0
    omega
  have hsub1 : (l1 - l0) * u1 = 0 := by
    have : (l1 - l0) * u1 = l1 * u1 - l0 * u1 := Int.sub_mul l1 l0 u1
    omega
  cases Int.lt_trichotomy u0 0 with
  | inl hu0_neg =>
    have hdiff_mul : (l1 - l0 - 2 * g2) * u0 = 0 := by
      have : (l1 - l0 - 2 * g2) * u0 = (l1 - l0) * u0 - 2 * g2 * u0 := Int.sub_mul (l1 - l0) (2 * g2) u0
      omega
    have hneg_u0 : 0 < -u0 := by omega
    have hswap : (-u0) * (l1 - l0 - 2 * g2) = 0 := by
      rw [Int.neg_mul, Int.mul_comm]
      omega
    have hlam : l1 - l0 = 2 * g2 := by
      have := mul_pos_eq_zero_right hneg_u0 hswap
      omega
    have h2g2_u1 : (2 * g2) * u1 = 0 := by rw [← hlam]; exact hsub1
    have h2g2_pos : 0 < 2 * g2 := by omega
    have hu1_zero : u1 = 0 := mul_pos_eq_zero_right h2g2_pos h2g2_u1
    rw [hu1_zero] at heq2
    have hdu0 : d * (-u0) = 0 := by
      rw [Int.mul_neg]
      have : -d * u0 = -(d * u0) := Int.neg_mul d u0
      omega
    have hpos_prod := Int.mul_pos hd hneg_u0
    omega
  | inr hrest =>
    cases hrest with
    | inl hu0_zero =>
      rw [hu0_zero] at heq1
      have hdu1 : d * u1 = 0 := by
        have : -d * u1 = -(d * u1) := Int.neg_mul d u1
        omega
      have hu1_zero : u1 = 0 := mul_pos_eq_zero_right hd hdu1
      exact ⟨hu0_zero, hu1_zero⟩
    | inr hu0_pos =>
      have hdiff_mul : u0 * (l1 - l0 - 2 * g2) = 0 := by
        rw [Int.mul_comm, Int.sub_mul]
        omega
      have hlam : l1 - l0 = 2 * g2 := by
        have := mul_pos_eq_zero_right hu0_pos hdiff_mul
        omega
      have h2g2_u1 : (2 * g2) * u1 = 0 := by rw [← hlam]; exact hsub1
      have h2g2_pos : 0 < 2 * g2 := by omega
      have hu1_zero : u1 = 0 := mul_pos_eq_zero_right h2g2_pos h2g2_u1
      rw [hu1_zero] at heq2
      have hdu0 : d * u0 = 0 := by
        have : -d * u0 = -(d * u0) := Int.neg_mul d u0
        omega
      have hpos_prod := Int.mul_pos hd hu0_pos
      omega

private def b2i (b : Bool) : Int := if b then 1 else 0
private def zOf (b : Bool) : Int := if b then -1 else 1

/-- Universal exact 10-link to 3-plaquette electric-energy reduction (Theorem 1.5(b)):
    for all 8 loop configurations (e1, e2, e3), twice the 10-link electric bit sum equals
    10 - 3*Z1 - 2*Z2 - 3*Z3 - Z1*Z2 - Z2*Z3. -/
theorem z2_electric_hamiltonian_exact (e1 e2 e3 : Bool) :
    2 * (3 * b2i e1 + 2 * b2i e2 + 3 * b2i e3 + b2i (xor e1 e2) + b2i (xor e2 e3)) =
      10 - 3 * zOf e1 - 2 * zOf e2 - 3 * zOf e3 - zOf e1 * zOf e2 - zOf e2 * zOf e3 := by
  cases e1 <;> cases e2 <;> cases e3 <;> rfl

/-- Central two-amplitude filter, vacuum weight n/D, angle cosine c/h.
    The squared second amplitude factor is n*s^2 / ((D-n)*c^2). -/
theorem sector_filter_cleared (n D c s h : Int) (hcircle : c*c+s*s = h*h)
    (hactive : n*(h*h) ≤ D*(c*c)) :
    n*(s*s) ≤ (D-n)*(c*c) ∧ n*(c*c)+n*(s*s) = n*(h*h) := by
  have he : n*(c*c)+n*(s*s) = n*(h*h) := by rw [← Int.mul_add, hcircle]
  rw [Int.sub_mul]
  exact ⟨by omega, he⟩

end QuantitativeReehSchlieder
