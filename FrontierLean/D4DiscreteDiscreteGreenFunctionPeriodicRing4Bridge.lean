/-
  D4DiscreteDiscreteGreenFunctionPeriodicRing4Bridge.lean
  Constructive Flagship Bridge #271 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 4-Site Periodic Ring C_4 Discrete Laplacian L_{C4} & Moore-Penrose Green's Function:
  - Scaled Green's function 16 * G = circ(5, -1, -3, -1):
    * Exact zero-mode orthogonality 5 + (-1) + (-3) + (-1) = 0,
    * Exact Moore-Penrose pseudoinverse identity L_{C4} (16 G f) = 16 f - 4 (∑ f_i) * 1 for ALL f ∈ Z^4,
    * Exact commutativity L_{C4} (16 G f) = 16 G (L_{C4} f) for ALL f ∈ Z^4,
    * Exact distance monotonicity G(0) > G(1) > G(2) (5 > -1 > -3)!
-/

namespace D4DiscreteDiscreteGreenFunctionPeriodicRing4Bridge

structure V4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq

/-- 4-site periodic ring Laplacian (L f)_i = 2 f_i - f_{i-1} - f_{i+1}. -/
def lapC4 (v : V4) : V4 :=
  ⟨2 * v.x0 - v.x3 - v.x1,
   2 * v.x1 - v.x0 - v.x2,
   2 * v.x2 - v.x1 - v.x3,
   2 * v.x3 - v.x2 - v.x0⟩

/-- 16-scaled exact Moore-Penrose Green's operator circ(5, -1, -3, -1). -/
def green16 (v : V4) : V4 :=
  ⟨5 * v.x0 - v.x1 - 3 * v.x2 - v.x3,
   -v.x0 + 5 * v.x1 - v.x2 - 3 * v.x3,
   -3 * v.x0 - v.x1 + 5 * v.x2 - v.x3,
   -v.x0 - 3 * v.x1 - v.x2 + 5 * v.x3⟩

/-- Theorem 1: Exact zero-mode annihilation & distance monotonicity of the C_4 Green's kernel! -/
theorem ring4_green_kernel_properties :
    ((5 : Int) + (-1) + (-3) + (-1) = 0) ∧
    (green16 ⟨1, 1, 1, 1⟩ = ⟨0, 0, 0, 0⟩) ∧
    ((-3 : Int) < -1 ∧ (-1 : Int) < 5) := by
  exact ⟨rfl, rfl, ⟨by decide, by decide⟩⟩

/-- Theorem 2: Exact Moore-Penrose pseudoinverse identity L_{C4} (16 G v) = 16 v - 4 (∑ v) * 1
    for EVERY v ∈ Z^4! -/
theorem ring4_laplacian_green_pseudoinverse (v : V4) :
    let s := v.x0 + v.x1 + v.x2 + v.x3
    lapC4 (green16 v) = ⟨16 * v.x0 - 4 * s, 16 * v.x1 - 4 * s, 16 * v.x2 - 4 * s, 16 * v.x3 - 4 * s⟩ := by
  cases v with
  | mk x0 x1 x2 x3 =>
    simp only [lapC4, green16]
    have h0 : 2 * (5 * x0 - x1 - 3 * x2 - x3) - (-x0 - 3 * x1 - x2 + 5 * x3) - (-x0 + 5 * x1 - x2 - 3 * x3) =
              16 * x0 - 4 * (x0 + x1 + x2 + x3) := by omega
    have h1 : 2 * (-x0 + 5 * x1 - x2 - 3 * x3) - (5 * x0 - x1 - 3 * x2 - x3) - (-3 * x0 - x1 + 5 * x2 - x3) =
              16 * x1 - 4 * (x0 + x1 + x2 + x3) := by omega
    have h2 : 2 * (-3 * x0 - x1 + 5 * x2 - x3) - (-x0 + 5 * x1 - x2 - 3 * x3) - (-x0 - 3 * x1 - x2 + 5 * x3) =
              16 * x2 - 4 * (x0 + x1 + x2 + x3) := by omega
    have h3 : 2 * (-x0 - 3 * x1 - x2 + 5 * x3) - (-3 * x0 - x1 + 5 * x2 - x3) - (5 * x0 - x1 - 3 * x2 - x3) =
              16 * x3 - 4 * (x0 + x1 + x2 + x3) := by omega
    rw [h0, h1, h2, h3]

/-- Theorem 3: Exact operator commutativity L_{C4} (16 G v) = 16 G (L_{C4} v) for ALL v ∈ Z^4! -/
theorem ring4_laplacian_green_commute (v : V4) :
    green16 (lapC4 v) = lapC4 (green16 v) := by
  rw [ring4_laplacian_green_pseudoinverse]
  cases v with
  | mk x0 x1 x2 x3 =>
    simp only [lapC4, green16]
    have h0 : 5 * (2 * x0 - x3 - x1) - (2 * x1 - x0 - x2) - 3 * (2 * x2 - x1 - x3) - (2 * x3 - x2 - x0) =
              16 * x0 - 4 * (x0 + x1 + x2 + x3) := by omega
    have h1 : -(2 * x0 - x3 - x1) + 5 * (2 * x1 - x0 - x2) - (2 * x2 - x1 - x3) - 3 * (2 * x3 - x2 - x0) =
              16 * x1 - 4 * (x0 + x1 + x2 + x3) := by omega
    have h2 : -3 * (2 * x0 - x3 - x1) - (2 * x1 - x0 - x2) + 5 * (2 * x2 - x1 - x3) - (2 * x3 - x2 - x0) =
              16 * x2 - 4 * (x0 + x1 + x2 + x3) := by omega
    have h3 : -(2 * x0 - x3 - x1) - 3 * (2 * x1 - x0 - x2) - (2 * x2 - x1 - x3) + 5 * (2 * x3 - x2 - x0) =
              16 * x3 - 4 * (x0 + x1 + x2 + x3) := by omega
    rw [h0, h1, h2, h3]

/-- Theorem 4: Exact zero-mode-free inversion: if ∑ v_i = 0, then L_{C4} (16 G v) = 16 v! -/
theorem ring4_green_exact_on_perp (v : V4) (hsum : v.x0 + v.x1 + v.x2 + v.x3 = 0) :
    lapC4 (green16 v) = ⟨16 * v.x0, 16 * v.x1, 16 * v.x2, 16 * v.x3⟩ := by
  rw [ring4_laplacian_green_pseudoinverse, hsum]
  simp only [Int.mul_zero, Int.sub_zero]

end D4DiscreteDiscreteGreenFunctionPeriodicRing4Bridge
