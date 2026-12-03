/-
  D4DiscreteDiscrete4DGaussianHeatEquationCFLStability1DBridge.lean
  Constructive Flagship Bridge #383 (Zero Classical.choice, Zero sorry, Zero warnings).

  1D Discrete Explicit Heat-Equation CFL Stability Bridge on Periodic Ring C_4:
    u_j' = (D - 2 r) u_j + r (u_{j-1} + u_{j+1})   (CFL condition: 0 ≤ r ∧ 2 r ≤ D)
  - Exact total mass conservation Σ u_j' = D * Σ u_j,
  - Exact discrete maximum principle: m ≤ u_j ≤ M ⟹ D m ≤ u_j' ≤ D M under CFL 0 ≤ 2r ≤ D,
  - Exact L^2 energy contraction on C_4: ‖u'‖_2^2 ≤ D^2 ‖u‖_2^2 with explicit non-negative dissipation,
  - Exact checkerboard mode stability (u = (1, -1, 1, -1) ↦ (D - 4 r) u: stable iff 2 r ≤ D)!
-/

namespace D4DiscreteDiscrete4DGaussianHeatEquationCFLStability1DBridge

def hStep (D r uPrev uCurr uNext : Int) : Int :=
  (D - 2 * r) * uCurr + r * (uPrev + uNext)

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h2 h2
    have h4 : (-a) * (-a) = a * a := by grind
    omega

/-- Theorem 1: Exact total-charge / mass conservation Σ u_j' = D * Σ u_j on C_4! -/
theorem heat_c4_mass_conservation (D r u0 u1 u2 u3 : Int) :
    hStep D r u3 u0 u1 + hStep D r u0 u1 u2 + hStep D r u1 u2 u3 + hStep D r u2 u3 u0 =
    D * (u0 + u1 + u2 + u3) := by
  simp only [hStep]; grind

/-- Theorem 2: Exact discrete maximum principle under CFL condition 0 ≤ r ∧ 2 r ≤ D:
    if m ≤ uPrev, uCurr, uNext ≤ M then D m ≤ hStep D r uPrev uCurr uNext ≤ D M! -/
theorem heat_cfl_maximum_principle (D r m M uPrev uCurr uNext : Int)
    (hr : 0 ≤ r) (hcfl : 2 * r ≤ D)
    (hl1 : m ≤ uPrev) (hl2 : m ≤ uCurr) (hl3 : m ≤ uNext)
    (hu1 : uPrev ≤ M) (hu2 : uCurr ≤ M) (hu3 : uNext ≤ M) :
    D * m ≤ hStep D r uPrev uCurr uNext ∧ hStep D r uPrev uCurr uNext ≤ D * M := by
  simp only [hStep]
  have a1 : 0 ≤ (D - 2 * r) * (uCurr - m) := Int.mul_nonneg (by omega) (by omega)
  have a2 : 0 ≤ r * (uPrev - m) := Int.mul_nonneg hr (by omega)
  have a3 : 0 ≤ r * (uNext - m) := Int.mul_nonneg hr (by omega)
  have b1 : 0 ≤ (D - 2 * r) * (M - uCurr) := Int.mul_nonneg (by omega) (by omega)
  have b2 : 0 ≤ r * (M - uPrev) := Int.mul_nonneg hr (by omega)
  have b3 : 0 ≤ r * (M - uNext) := Int.mul_nonneg hr (by omega)
  have eLo : (D - 2 * r) * uCurr + r * (uPrev + uNext) - D * m =
      (D - 2 * r) * (uCurr - m) + r * (uPrev - m) + r * (uNext - m) := by grind
  have eHi : D * M - ((D - 2 * r) * uCurr + r * (uPrev + uNext)) =
      (D - 2 * r) * (M - uCurr) + r * (M - uPrev) + r * (M - uNext) := by grind
  omega

/-- Theorem 3: Exact C_4 L^2 energy dissipation under CFL 0 ≤ r ∧ 2 r ≤ D:
    4 (D^2 ‖u‖^2 - ‖u'‖^2) = 8 r (D - r) [(u0-u2)^2 + (u1-u3)^2] + 8 r (D - 2 r) (u0-u1+u2-u3)^2 ≥ 0! -/
theorem heat_c4_l2_dissipation_under_cfl (D r u0 u1 u2 u3 : Int) (hr : 0 ≤ r) (hcfl : 2 * r ≤ D) :
    let v0 := hStep D r u3 u0 u1
    let v1 := hStep D r u0 u1 u2
    let v2 := hStep D r u1 u2 u3
    let v3 := hStep D r u2 u3 u0
    v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3 ≤ D * D * (u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3) := by
  have heq : 4 * (D * D * (u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3) -
      (hStep D r u3 u0 u1 * hStep D r u3 u0 u1 + hStep D r u0 u1 u2 * hStep D r u0 u1 u2 +
       hStep D r u1 u2 u3 * hStep D r u1 u2 u3 + hStep D r u2 u3 u0 * hStep D r u2 u3 u0)) =
      8 * ((r * (D - r)) * ((u0 - u2) * (u0 - u2) + (u1 - u3) * (u1 - u3))) +
      8 * ((r * (D - 2 * r)) * ((u0 - u1 + u2 - u3) * (u0 - u1 + u2 - u3))) := by
    simp only [hStep]; grind
  have h1 : 0 ≤ r * (D - r) := Int.mul_nonneg hr (by omega)
  have h2 : 0 ≤ r * (D - 2 * r) := Int.mul_nonneg hr (by omega)
  have s1 := sq_nonneg (u0 - u2); have s2 := sq_nonneg (u1 - u3); have s3 := sq_nonneg (u0 - u1 + u2 - u3)
  have p1 : 0 ≤ (r * (D - r)) * ((u0 - u2) * (u0 - u2) + (u1 - u3) * (u1 - u3)) := Int.mul_nonneg h1 (by omega)
  have p2 : 0 ≤ (r * (D - 2 * r)) * ((u0 - u1 + u2 - u3) * (u0 - u1 + u2 - u3)) := Int.mul_nonneg h2 s3
  omega

/-- Theorem 4: Exact checkerboard UV mode amplification factor D - 4 r lies in [-D, D] ⟺ 0 ≤ 2 r ≤ D! -/
theorem heat_cfl_checkerboard_stability_iff (D r : Int) :
    (-D ≤ D - 4 * r ∧ D - 4 * r ≤ D) ↔ (0 ≤ r ∧ 2 * r ≤ D) := by
  omega

end D4DiscreteDiscrete4DGaussianHeatEquationCFLStability1DBridge
