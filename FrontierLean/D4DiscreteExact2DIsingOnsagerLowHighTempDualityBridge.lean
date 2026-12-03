/-
  D4DiscreteExact2DIsingOnsagerLowHighTempDualityBridge.lean
  Constructive Flagship Bridge #318 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2D Ising Kramers-Wannier High-Temperature / Low-Temperature Duality Bridge:
  In exact algebraic variable t = tanh(K) = p / q (0 < p < q), the dual variable is t* = (q - p) / (q + p):
  - Exact involution (t*)* = t (cleared integer numerator/denominator: 2p / 2q = p / q!),
  - Exact self-dual fixed-point equation t* = t ⟺ p^2 + 2 p q - q^2 = 0 (t_c = √2 - 1),
  - Exact 8-digit rational bracket 41421356 / 10^8 < t_c = √2 - 1 < 41421357 / 10^8 (0 axioms)!
-/

namespace D4DiscreteExact2DIsingOnsagerLowHighTempDualityBridge

/-- Theorem 1: Exact Kramers-Wannier dual-variable involution (t*)* = t on rational t = p / q:
    applying (p, q) ↦ (q - p, q + p) twice yields (2 p, 2 q)! -/
theorem kw_dual_involution_exact (p q : Int) :
    let p1 := q - p
    let q1 := q + p
    let p2 := q1 - p1
    let q2 := q1 + p1
    p2 = 2 * p ∧ q2 = 2 * q := by
  omega

/-- Theorem 2: Exact Kramers-Wannier self-dual fixed-point equivalence:
    (q - p) / (q + p) = p / q (cleared: q(q - p) = p(q + p)) ⟺ p^2 + 2 p q - q^2 = 0! -/
theorem kw_self_dual_fixed_point_equiv (p q : Int) :
    q * (q - p) = p * (q + p) ↔ p * p + 2 * p * q - q * q = 0 := by
  constructor <;> intro h <;> grind

/-- Theorem 3: Exact 8-digit rational bracket for the 2D Ising Onsager critical point
    t_c = tanh(K_c) = √2 - 1 ∈ (0.41421356, 0.41421357) (0 axioms)! -/
theorem ising_2d_onsager_tc_eight_digit_bracket :
    let q : Int := 100000000
    let pLo : Int := 41421356
    let pHi : Int := 41421357
    pLo * pLo + 2 * pLo * q - q * q < 0 ∧
    0 < pHi * pHi + 2 * pHi * q - q * q := by
  decide

end D4DiscreteExact2DIsingOnsagerLowHighTempDualityBridge
