/-
  D4DiscreteDiscrete4DEuclideanPolarizationParallelogramBridge.lean
  Constructive Flagship Bridge #558 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 4D Euclidean Inner-Product Polarization, Parallelogram & Squared-Norm Bounds (R^4 / D_4):
  For ANY two 4D integer vectors u, v ∈ Z^4:
  - Exact 4D polarization identity: 4 * ⟨u, v⟩ = ||u + v||^2 - ||u - v||^2,
  - Exact 4D parallelogram law:     ||u + v||^2 + ||u - v||^2 = 2 ||u||^2 + 2 ||v||^2,
  - Exact factor-2 triangle & reverse-triangle bounds:
      ||u + v||^2 ≤ 2 ||u||^2 + 2 ||v||^2   and   ||u - v||^2 ≤ 2 ||u||^2 + 2 ||v||^2!
-/

namespace D4DiscreteDiscrete4DEuclideanPolarizationParallelogramBridge

structure V4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int

def vAdd (u v : V4) : V4 := ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3⟩
def vSub (u v : V4) : V4 := ⟨u.x0 - v.x0, u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3⟩
def vDot (u v : V4) : Int := u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3
def vNorm2 (u : V4) : Int := vDot u u

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem vNorm2_nonneg (u : V4) : 0 ≤ vNorm2 u := by
  cases u with | mk a b c d =>
  simp only [vNorm2, vDot]
  have h0 := sq_nonneg a; have h1 := sq_nonneg b; have h2 := sq_nonneg c; have h3 := sq_nonneg d
  omega

/-- Theorem 1: Universal 4D Euclidean polarization identity 4 ⟨u, v⟩ = ||u+v||^2 - ||u-v||^2! -/
theorem four_d_polarization_identity (u v : V4) :
    4 * vDot u v = vNorm2 (vAdd u v) - vNorm2 (vSub u v) := by
  cases u; cases v; simp only [vDot, vNorm2, vAdd, vSub]; grind

/-- Theorem 2: Universal 4D Euclidean parallelogram identity ||u+v||^2 + ||u-v||^2 = 2||u||^2 + 2||v||^2! -/
theorem four_d_parallelogram_identity (u v : V4) :
    vNorm2 (vAdd u v) + vNorm2 (vSub u v) = 2 * vNorm2 u + 2 * vNorm2 v := by
  cases u; cases v; simp only [vNorm2, vDot, vAdd, vSub]; grind

/-- Theorem 3: Universal 4D factor-2 squared-norm triangle bounds ||u ± v||^2 ≤ 2||u||^2 + 2||v||^2! -/
theorem four_d_squared_norm_triangle_bounds (u v : V4) :
    vNorm2 (vAdd u v) ≤ 2 * vNorm2 u + 2 * vNorm2 v ∧
    vNorm2 (vSub u v) ≤ 2 * vNorm2 u + 2 * vNorm2 v := by
  have hp := four_d_parallelogram_identity u v
  have ha := vNorm2_nonneg (vAdd u v)
  have hs := vNorm2_nonneg (vSub u v)
  omega

end D4DiscreteDiscrete4DEuclideanPolarizationParallelogramBridge
