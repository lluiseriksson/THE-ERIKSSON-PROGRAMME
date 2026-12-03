/-
  D4DiscreteFeynmanParameterSchwingerDenominatorBridge.lean
  Constructive Flagship Bridge #278 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Euclidean Feynman-Parameter Loop-Integral Denominator Identities:
  - Exact convex-combination positivity bracket: if 0 < A <= B and 0 <= u <= D (D > 0), then
      D * A <= u * A + (D - u) * B <= D * B  (no spurious IR poles in Euclidean loop integrals!),
  - Exact Feynman momentum-shift completing the square (cleared by D^2 for x = u / D):
      D * (u * (k + p)^2 + (D - u) * k^2) = (D * k + u * p)^2 + u * (D - u) * p^2!
  - Exact Euclidean non-negativity of the shifted effective mass term u * (D - u) * p^2 >= 0!
-/

namespace D4DiscreteFeynmanParameterSchwingerDenominatorBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

/-- Theorem 1: Exact Euclidean Feynman-parameter denominator bracket:
    if A <= B and 0 <= u <= D, then D * A <= u * A + (D - u) * B <= D * B! -/
theorem feynman_parameter_convex_bracket (A B u D : Int)
    (hAB : A ≤ B) (hu0 : 0 ≤ u) (huD : u ≤ D) :
    D * A ≤ u * A + (D - u) * B ∧ u * A + (D - u) * B ≤ D * B := by
  have h1 : 0 ≤ (D - u) * (B - A) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ u * (B - A) := Int.mul_nonneg hu0 (by omega)
  simp only [Int.mul_sub, Int.sub_mul] at h1 h2 ⊢
  exact ⟨by omega, by omega⟩

/-- Theorem 2: Exact 1-loop Feynman momentum-shift completing the square (cleared by D):
    D * (u * (k + p)^2 + (D - u) * k^2) = (D * k + u * p)^2 + u * (D - u) * p^2
    for ALL D, u, k, p ∈ Z! -/
theorem feynman_loop_momentum_shift_identity (D u k p : Int) :
    D * (u * ((k + p) * (k + p)) + (D - u) * (k * k)) =
    (D * k + u * p) * (D * k + u * p) + u * (D - u) * (p * p) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  have sD : D * k * (D * k) = D * (D * (k * k)) := by
    rw [Int.mul_assoc D k (D * k), Int.mul_left_comm k D k]
  have su : u * p * (u * p) = u * (u * (p * p)) := by
    rw [Int.mul_assoc u p (u * p), Int.mul_left_comm p u p]
  have c1 : D * k * (u * p) = D * (u * (k * p)) := by
    rw [Int.mul_assoc D k (u * p), Int.mul_left_comm k u p]
  have c2 : u * p * (D * k) = D * (u * (k * p)) := by
    rw [Int.mul_comm (u * p) (D * k), c1]
  have c3 : u * D * (p * p) = D * (u * (p * p)) := by
    rw [Int.mul_comm u D, Int.mul_assoc D u (p * p)]
  have c4 : u * u * (p * p) = u * (u * (p * p)) := Int.mul_assoc u u (p * p)
  rw [sD, su, c1, c2, c3, c4, Int.mul_comm p k]
  omega

/-- Theorem 3: Exact Euclidean Feynman-shift positivity: for 0 <= u <= D,
    the induced momentum-space mass term u * (D - u) * p^2 >= 0! -/
theorem feynman_induced_mass_term_nonneg (D u p : Int) (hu0 : 0 ≤ u) (huD : u ≤ D) :
    0 ≤ u * (D - u) * (p * p) :=
  Int.mul_nonneg (Int.mul_nonneg hu0 (by omega)) (sq_nonneg p)

end D4DiscreteFeynmanParameterSchwingerDenominatorBridge
