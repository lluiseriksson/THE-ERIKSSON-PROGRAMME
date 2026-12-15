/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-0JYMFSK3WE9D19RX/
  Paper: Quantitative Reeh-Schlieder Theory in General von Neumann Algebras: Commutant-Resolvent Duality, Gauge-Center Obstructions, Transfer-Matrix Mass-Gap Barriers, and Vacuum Entanglement Bounds
  Source: papers/2026/12/0J/ARR-2026-0JYMFSK3WE9D19RX/src/lean/QuantitativeReehSchlieder/ResolventDuality.lean (2026-12-15)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  ResolventDuality.lean
  Substantive universally quantified algebraic identities for Theorem 1.1 and Theorem 1.2(a):
  weak duality, rational-cleared Hockey-Stick optimality & attainment,
  and rank-one Stieltjes-Legendre completing-the-square.
  Pure Init (Lean 4.36.0), zero Mathlib, no unfinished proofs, constructive.
-/

namespace QuantitativeReehSchlieder

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hprod : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

/-- Universal cleared-denominator weak duality identity (Theorem 1.1(a), Step 2):
    (1 + h)(a - b)^2 + (1 + h) h b^2 - h a^2 = ((1 + h) b - a)^2. -/
theorem weak_duality_scalar_cleared (a b h : Int) :
    (1 + h) * ((a - b) * (a - b)) + (1 + h) * h * (b * b) - h * (a * a) =
      ((1 + h) * b - a) * ((1 + h) * b - a) := by
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_left_comm, Int.mul_comm]
  omega

/-- Non-negativity form of weak duality for all integers a, b, h. -/
theorem weak_duality_scalar_nonneg (a b h : Int) :
    h * (a * a) ≤ (1 + h) * ((a - b) * (a - b)) + (1 + h) * h * (b * b) := by
  have heq := weak_duality_scalar_cleared a b h
  have hsq := sq_nonneg_int ((1 + h) * b - a)
  omega

/-- Universal rational-cleared Hockey-Stick scalar optimality (Theorem 1.1(c)):
    for every rational alpha = p/q >= 0 and all a, b,
      q(q + p)(a - b)^2 - (q p a^2 - p(q + p) b^2) = (q a - (q + p) b)^2 >= 0. -/
theorem hockey_stick_scalar_optimality_rational (a b p q : Int) :
    q * (q + p) * ((a - b) * (a - b)) - (q * p * (a * a) - p * (q + p) * (b * b)) =
      (q * a - (q + p) * b) * (q * a - (q + p) * b) := by
  simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm, Int.mul_comm]
  omega

/-- Rational-cleared upper bound consequence of Hockey-Stick scalar optimality. -/
theorem hockey_stick_scalar_bound_rational (a b p q : Int) :
    q * p * (a * a) - p * (q + p) * (b * b) ≤ q * (q + p) * ((a - b) * (a - b)) := by
  have heq := hockey_stick_scalar_optimality_rational a b p q
  have hsq := sq_nonneg_int (q * a - (q + p) * b)
  omega

/-- Exact attainment of the Hockey-Stick scalar supremum at alpha = (a - b)/b (p = a - b, q = b). -/
theorem hockey_stick_scalar_attainment (a b : Int) :
    b * (a - b) * (a * a) - (a - b) * (b + (a - b)) * (b * b) =
      b * (b + (a - b)) * ((a - b) * (a - b)) := by
  have h := hockey_stick_scalar_optimality_rational a b (a - b) b
  have hz : b * a - (b + (a - b)) * b = 0 := by
    have h1 : b + (a - b) = a := by omega
    rw [h1, Int.mul_comm]
    omega
  rw [hz] at h
  omega

/-- Universal completing-the-square identity for Theorem 1.2(a) (Stieltjes-Legendre trust region):
    (s^2 + m)((s w - v)^2 + m w^2) = ((s^2 + m) w - s v)^2 + m v^2. -/
theorem rank1_completing_square_universal (s m w v : Int) :
    (s * s + m) * ((s * w - v) * (s * w - v) + m * (w * w)) =
      ((s * s + m) * w - s * v) * ((s * s + m) * w - s * v) + m * (v * v) := by
  simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm, Int.mul_comm]
  omega

end QuantitativeReehSchlieder
