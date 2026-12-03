/-
  D4DiscreteDiscreteIsoperimetricCheegerSquareGridBridge.lean
  Constructive Flagship Bridge #294 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Discrete Isoperimetric Inequalities & Thermodynamic Surface-to-Volume Ratio:
  - 2D rectangle isoperimetric inequality: (R + T)^2 - 4 R T = (R - T)^2 >= 0 (square minimizes perimeter!),
  - 3D box surface-area AM-GM bound: (a + b + c)^2 >= 3 (a b + b c + c a) (cube maximizes area sum!),
  - Exact 4D hypercube L^4 boundary-to-bulk identity: L * (8 L^3) = 8 * L^4 (surface/volume = 8/L -> 0)!
-/

namespace D4DiscreteDiscreteIsoperimetricCheegerSquareGridBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

/-- Theorem 1: Exact 2D discrete isoperimetric inequality for an R x T lattice Wilson loop:
    (R + T)^2 - 4 * R * T = (R - T)^2 >= 0 (with strict equality iff R = T, a square loop)! -/
theorem isoperimetric_2d_rectangle_exact (R T : Int) :
    ((R + T) * (R + T) - 4 * (R * T) = (R - T) * (R - T)) ∧
    (4 * (R * T) ≤ (R + T) * (R + T)) := by
  have hid : (R + T) * (R + T) - 4 * (R * T) = (R - T) * (R - T) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    rw [Int.mul_comm T R]
    omega
  have hs := sq_nonneg (R - T)
  exact ⟨hid, by omega⟩

/-- Theorem 2: Exact 3D box isoperimetric inequality:
    2 * ((a + b + c)^2 - 3 * (a*b + b*c + c*a)) = (a - b)^2 + (b - c)^2 + (c - a)^2 >= 0! -/
theorem isoperimetric_3d_box_exact (a b c : Int) :
    (2 * ((a + b + c) * (a + b + c) - 3 * (a * b + b * c + c * a)) =
      (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) ∧
    (3 * (a * b + b * c + c * a) ≤ (a + b + c) * (a + b + c)) := by
  have hid : 2 * ((a + b + c) * (a + b + c) - 3 * (a * b + b * c + c * a)) =
      (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    rw [Int.mul_comm b a, Int.mul_comm c b, Int.mul_comm c a]
    omega
  have s1 := sq_nonneg (a - b); have s2 := sq_nonneg (b - c); have s3 := sq_nonneg (c - a)
  exact ⟨hid, by omega⟩

/-- Theorem 3: Exact 4D hypercube L^4 surface-to-volume identity (8 L^3 boundary vs L^4 bulk):
    L * (8 * L^3) = 8 * L^4, and for ALL L >= 9, bulk strictly exceeds boundary (8 * L^3 < L^4)! -/
theorem hypercube_4d_surface_to_volume_thermodynamic (L : Int) (hL : 9 ≤ L) :
    (L * (8 * (L * (L * L))) = 8 * (L * (L * (L * L)))) ∧
    (8 * (L * (L * L)) < L * (L * (L * L))) := by
  have h1 : L * (8 * (L * (L * L))) = 8 * (L * (L * (L * L))) :=
    Int.mul_left_comm L 8 (L * (L * L))
  have hL3 : 0 < L * (L * L) := Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
  have hdiff : 0 < (L - 8) * (L * (L * L)) := Int.mul_pos (by omega) hL3
  rw [Int.sub_mul] at hdiff
  exact ⟨h1, by omega⟩

end D4DiscreteDiscreteIsoperimetricCheegerSquareGridBridge
