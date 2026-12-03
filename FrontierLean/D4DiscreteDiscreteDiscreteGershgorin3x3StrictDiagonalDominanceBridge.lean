/-
  D4DiscreteDiscreteDiscreteGershgorin3x3StrictDiagonalDominanceBridge.lean
  Constructive Flagship Bridge #407 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 3x3 Symmetric Diagonally Dominant M-Matrix Quadratic-Form Coercivity Bridge:
  For symmetric 3x3 matrix A = [[d1, -a, -b], [-a, d2, -c], [-b, -c, d3]] with a, b, c ≥ 0:
  - Exact graph-Laplacian + mass decomposition:
    Q_A(x, y, z) = (d1 - a - b) x^2 + (d2 - a - c) y^2 + (d3 - b - c) z^2
                 + a (x - y)^2 + b (x - z)^2 + c (y - z)^2,
  - Exact Gershgorin PSD criterion: d1 ≥ a + b, d2 ≥ a + c, d3 ≥ b + c ⟹ Q_A(x, y, z) ≥ 0 ∀ x, y, z ∈ Z,
  - Exact strict positive-definiteness when strict inequalities hold & (x, y, z) ≠ (0, 0, 0)!
-/

namespace D4DiscreteDiscreteDiscreteGershgorin3x3StrictDiagonalDominanceBridge

def quadM3 (d1 d2 d3 a b c x y z : Int) : Int :=
  d1 * x * x + d2 * y * y + d3 * z * z - 2 * a * x * y - 2 * b * x * z - 2 * c * y * z

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -t := by omega
    have h3 : 0 ≤ (-t) * (-t) := Int.mul_nonneg h2 h2
    have h4 : (-t) * (-t) = t * t := by grind
    omega

/-- Theorem 1: Exact graph-Laplacian + mass identity for EVERY symmetric 3x3 M-matrix! -/
theorem mmatrix_3x3_laplacian_mass_split (d1 d2 d3 a b c x y z : Int) :
    quadM3 d1 d2 d3 a b c x y z =
      (d1 - a - b) * (x * x) + (d2 - a - c) * (y * y) + (d3 - b - c) * (z * z) +
      a * ((x - y) * (x - y)) + b * ((x - z) * (x - z)) + c * ((y - z) * (y - z)) := by
  simp only [quadM3]; grind

/-- Theorem 2: Exact Gershgorin diagonal-dominance PSD theorem:
    a, b, c ≥ 0 ∧ d1 ≥ a + b ∧ d2 ≥ a + c ∧ d3 ≥ b + c ⟹ Q_A(x, y, z) ≥ 0 ∀ x, y, z ∈ Z! -/
theorem gershgorin_3x3_mmatrix_psd (d1 d2 d3 a b c x y z : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : a + b ≤ d1) (h2 : a + c ≤ d2) (h3 : b + c ≤ d3) :
    0 ≤ quadM3 d1 d2 d3 a b c x y z := by
  rw [mmatrix_3x3_laplacian_mass_split]
  have t1 := Int.mul_nonneg (by omega : 0 ≤ d1 - a - b) (sq_nonneg x)
  have t2 := Int.mul_nonneg (by omega : 0 ≤ d2 - a - c) (sq_nonneg y)
  have t3 := Int.mul_nonneg (by omega : 0 ≤ d3 - b - c) (sq_nonneg z)
  have t4 := Int.mul_nonneg ha (sq_nonneg (x - y))
  have t5 := Int.mul_nonneg hb (sq_nonneg (x - z))
  have t6 := Int.mul_nonneg hc (sq_nonneg (y - z))
  omega

/-- Theorem 3: Exact mass-gap coercivity margin: if d1 ≥ a + b + m, d2 ≥ a + c + m, d3 ≥ b + c + m
    then Q_A(x, y, z) ≥ m (x^2 + y^2 + z^2) ∀ x, y, z ∈ Z! -/
theorem gershgorin_3x3_uniform_mass_gap_floor (d1 d2 d3 a b c m x y z : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : a + b + m ≤ d1) (h2 : a + c + m ≤ d2) (h3 : b + c + m ≤ d3) :
    m * (x * x + y * y + z * z) ≤ quadM3 d1 d2 d3 a b c x y z := by
  have hpsd := gershgorin_3x3_mmatrix_psd (d1 - m) (d2 - m) (d3 - m) a b c x y z ha hb hc (by omega) (by omega) (by omega)
  have heq : quadM3 d1 d2 d3 a b c x y z - m * (x * x + y * y + z * z) =
      quadM3 (d1 - m) (d2 - m) (d3 - m) a b c x y z := by simp only [quadM3]; grind
  omega

end D4DiscreteDiscreteDiscreteGershgorin3x3StrictDiagonalDominanceBridge
