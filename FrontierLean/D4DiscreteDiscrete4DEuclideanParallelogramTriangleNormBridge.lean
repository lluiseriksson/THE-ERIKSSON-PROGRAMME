/-
  D4DiscreteDiscrete4DEuclideanParallelogramTriangleNormBridge.lean
  Constructive Flagship Bridge #466 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 4D Euclidean Inner-Product Space Identities on Z^4 (4D Momentum & Lattice Norm Geometry):
  - Exact 4D Parallelogram Law: ||u + v||^2 + ||u - v||^2 = 2 ||u||^2 + 2 ||v||^2,
  - Exact 4D Polarization Identity: ||u + v||^2 - ||u - v||^2 = 4 (u · v),
  - Exact 4D Cauchy-Schwarz & Squared Triangle Bounds:
      (u · v)^2 ≤ ||u||^2 ||v||^2 and ||u + v||^2 ≤ 2 ||u||^2 + 2 ||v||^2!
-/

namespace D4DiscreteDiscrete4DEuclideanParallelogramTriangleNormBridge

abbrev V4 := Int × Int × Int × Int

def dot4 (u v : V4) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2
def norm2 (u : V4) : Int := dot4 u u
def vAdd (u v : V4) : V4 := (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)
def vSub (u v : V4) : V4 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2.1 - v.2.2.1, u.2.2.2 - v.2.2.2)

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: Universal 4D Parallelogram & Polarization Identities ∀ u, v ∈ Z^4! -/
theorem euclidean_4d_parallelogram_and_polarization (u v : V4) :
    norm2 (vAdd u v) + norm2 (vSub u v) = 2 * norm2 u + 2 * norm2 v ∧
    norm2 (vAdd u v) - norm2 (vSub u v) = 4 * dot4 u v := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  simp only [norm2, dot4, vAdd, vSub]; grind

/-- Theorem 2: Universal 4D Cauchy-Schwarz (u · v)^2 ≤ ||u||^2 ||v||^2 via 6-plane Lagrange SOS! -/
theorem euclidean_4d_cauchy_schwarz (u v : V4) :
    dot4 u v * dot4 u v ≤ norm2 u * norm2 v := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  have hid :
      norm2 (u0, u1, u2, u3) * norm2 (v0, v1, v2, v3) - dot4 (u0, u1, u2, u3) (v0, v1, v2, v3) * dot4 (u0, u1, u2, u3) (v0, v1, v2, v3) =
      (u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0) + (u0 * v2 - u2 * v0) * (u0 * v2 - u2 * v0) +
      (u0 * v3 - u3 * v0) * (u0 * v3 - u3 * v0) + (u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) +
      (u1 * v3 - u3 * v1) * (u1 * v3 - u3 * v1) + (u2 * v3 - u3 * v2) * (u2 * v3 - u3 * v2) := by
    simp only [norm2, dot4]; grind
  have h1 := sq_nonneg (u0 * v1 - u1 * v0)
  have h2 := sq_nonneg (u0 * v2 - u2 * v0)
  have h3 := sq_nonneg (u0 * v3 - u3 * v0)
  have h4 := sq_nonneg (u1 * v2 - u2 * v1)
  have h5 := sq_nonneg (u1 * v3 - u3 * v1)
  have h6 := sq_nonneg (u2 * v3 - u3 * v2)
  omega

/-- Theorem 3: Universal 4D squared-triangle inequality ||u + v||^2 ≤ 2 ||u||^2 + 2 ||v||^2 ∀ u, v ∈ Z^4! -/
theorem euclidean_4d_squared_triangle_bound (u v : V4) :
    norm2 (vAdd u v) ≤ 2 * norm2 u + 2 * norm2 v := by
  have hp := (euclidean_4d_parallelogram_and_polarization u v).1
  have hsub : 0 ≤ norm2 (vSub u v) := by
    rcases u with ⟨u0, u1, u2, u3⟩
    rcases v with ⟨v0, v1, v2, v3⟩
    simp only [norm2, dot4, vSub]
    have h0 := sq_nonneg (u0 - v0)
    have h1 := sq_nonneg (u1 - v1)
    have h2 := sq_nonneg (u2 - v2)
    have h3 := sq_nonneg (u3 - v3)
    omega
  omega

end D4DiscreteDiscrete4DEuclideanParallelogramTriangleNormBridge
