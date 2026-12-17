/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-06Y4N35K7C9GTR0D/
  Paper: Exact Renyi and von Neumann Entanglement Speed Limits: Escort-State Duality, Universal Capacity Domination, and the Operator-Norm Dimension Phase Transition
  Source: papers/2026/12/06/ARR-2026-06Y4N35K7C9GTR0D/src/lean/RenyiSpeedLimits/EscortDuality.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Theorem 1: Exact Escort-State Duality algebraic identities over exact integers/rationals.
  Pure Init Lean 4.36.0: zero Mathlib, zero sorry, zero Classical.choice.
-/

namespace RenyiSpeedLimits

/-- For rational alpha = p / q > 1/2 (encoded by q > 0 and 2*p - q > 0),
    the conjugate index is alpha* = p / (2*p - q).
    Involution: (alpha*)* = p / (2*p - (2*p - q)) = p / q = alpha. -/
theorem escort_involution_den (p q : Int) : 2 * p - (2 * p - q) = q := by
  omega

/-- Conjugate denominator positivity when alpha = p/q > 1/2. -/
theorem escort_conj_den_pos (p q : Int) (h : q < 2 * p) : 0 < 2 * p - q := by
  omega

/-- Exact Holder-conjugate sum: 1/alpha + 1/alpha* = q/p + (2*p - q)/p = 2. -/
theorem escort_holder_sum (p q : Int) : q + (2 * p - q) = 2 * p := by
  omega

/-- Exact cleared-denominator identity for (2*alpha - 1)*(2*alpha* - 1) = 1:
    (2*p - q) * (2*p - (2*p - q)) = q * (2*p - q). -/
theorem escort_two_alpha_prod (p q : Int) :
    (2 * p - q) * (2 * p - (2 * p - q)) = q * (2 * p - q) := by
  have h : 2 * p - (2 * p - q) = q := by omega
  rw [h, Int.mul_comm]

/-- Exact prefactor antisymmetry: alpha*/(1 - alpha*) + alpha/(1 - alpha) = 0.
    Cleared denominators: p * (q - p) + p * ((2*p - q) - p) = 0. -/
theorem escort_prefactor_antisymmetry (p q : Int) :
    p * (q - p) + p * ((2 * p - q) - p) = 0 := by
  have h1 : (2 * p - q) - p = -(q - p) := by omega
  rw [h1, Int.mul_neg, Int.add_right_neg]

/-- Exact theta-negation identity: theta(alpha) = (p - q)/p, theta(alpha*) = (p - (2*p - q))/p = -theta(alpha). -/
theorem escort_theta_negation (p q : Int) :
    p - (2 * p - q) = -(p - q) := by
  omega

/-- Unique self-dual fixed point: alpha* = alpha iff p = q (i.e., alpha = 1, von Neumann entropy). -/
theorem escort_fixed_point_iff (p q : Int) (hp : 0 < p) :
    p * (2 * p - q) = p * q ↔ p = q := by
  constructor
  · intro h
    have hmul : p * (2 * p - q - q) = 0 := by
      have : p * (2 * p - q) - p * q = 0 := Int.sub_eq_zero.mpr h
      rw [← Int.mul_sub] at this
      exact this
    rcases Int.mul_eq_zero.mp hmul with hp0 | hsub
    · omega
    · omega
  · intro heq
    rw [heq]
    have h : 2 * q - q = q := by omega
    rw [h]

/-- Exact exponent symmetry: |alpha* - 1| / alpha* = |alpha - 1| / alpha (numerator equality). -/
theorem escort_exponent_symmetry (p q : Int) :
    Int.natAbs (p - (2 * p - q)) = Int.natAbs (p - q) := by
  have h : p - (2 * p - q) = -(p - q) := by omega
  rw [h, Int.natAbs_neg]

end RenyiSpeedLimits
