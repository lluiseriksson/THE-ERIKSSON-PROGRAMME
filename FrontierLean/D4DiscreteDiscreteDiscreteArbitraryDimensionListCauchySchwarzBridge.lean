/-
  D4DiscreteDiscreteDiscreteArbitraryDimensionListCauchySchwarzBridge.lean
  Constructive Flagship Bridge #667 (Zero Classical.choice, Zero sorry, Zero warnings).

  UNIVERSAL ARBITRARY-DIMENSION (ALL FINITE N ∈ N!) EUCLIDEAN CAUCHY-SCHWARZ INEQUALITY:
  For ANY finite list of pairs xs : List (Int × Int) of ANY length N = xs.length ∈ N:
      (Σ_i x_i * y_i)^2 ≤ (Σ_i x_i^2) * (Σ_i y_i^2)!
  Proved by clean structural induction on `List (Int × Int)` with ZERO Mathlib and ZERO Classical.choice,
  along with universal non-negativity of arbitrary-dimensional Euclidean squared norms!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryDimensionListCauchySchwarzBridge

def dotL : List (Int × Int) → Int
  | [] => 0
  | (x, y) :: rest => x * y + dotL rest

def normX2 : List (Int × Int) → Int
  | [] => 0
  | (x, _) :: rest => x * x + normX2 rest

def normY2 : List (Int × Int) → Int
  | [] => 0
  | (_, y) :: rest => y * y + normY2 rest

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

/-- Theorem 1: Universal non-negativity of arbitrary-dimension Euclidean squared norms ∀ xs : List (Int × Int)! -/
theorem arbitrary_dim_norms_nonneg (xs : List (Int × Int)) :
    0 ≤ normX2 xs ∧ 0 ≤ normY2 xs := by
  induction xs with
  | nil => decide
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    simp only [normX2, normY2]
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    exact ⟨by omega, by omega⟩

/-- Theorem 2: UNIVERSAL ARBITRARY-DIMENSION CAUCHY-SCHWARZ (Σ x_i y_i)^2 ≤ (Σ x_i^2)(Σ y_i^2) ∀ xs! -/
theorem arbitrary_dimension_cauchy_schwarz_all_lists (xs : List (Int × Int)) :
    dotL xs * dotL xs ≤ normX2 xs * normY2 xs := by
  induction xs with
  | nil => decide
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    simp only [dotL, normX2, normY2]
    have hnn := arbitrary_dim_norms_nonneg rest
    -- Key inductive SOS identity:
    -- (x^2 + A)(y^2 + B) - (xy + C)^2 = (A B - C^2) + (x^2 B + y^2 A - 2 x y C)
    -- Wait: multiply by A (or avoid division via direct non-negativity of x^2 B + y^2 A - 2 x y C!):
    -- Notice: A*(x^2 B + y^2 A - 2 x y C) = (x C - y A)^2 + x^2*(A B - C^2) ≥ 0!
    -- Even simpler when A = 0: if A = 0 then C^2 ≤ 0*B = 0 so C = 0 and x^2 B ≥ 0!
    by_cases hA : normX2 rest = 0
    · have hC0 : dotL rest * dotL rest ≤ 0 := by rw [hA] at ih; omega
      have hCnn := sq_nonneg (dotL rest)
      have hCeq : dotL rest * dotL rest = 0 := by omega
      have hCzero : dotL rest = 0 := by rcases Int.mul_eq_zero.mp hCeq with h | h <;> exact h
      rw [hA, hCzero]
      have hxb := Int.mul_nonneg (sq_nonneg x) hnn.2
      grind
    · have hApos : 0 < normX2 rest := by omega
      have hgap : 0 ≤ normX2 rest * normY2 rest - dotL rest * dotL rest := by omega
      have hcross_scaled :
          normX2 rest * (x * x * normY2 rest + y * y * normX2 rest - 2 * x * y * dotL rest) =
          (x * dotL rest - y * normX2 rest) * (x * dotL rest - y * normX2 rest) +
          (x * x) * (normX2 rest * normY2 rest - dotL rest * dotL rest) := by grind
      have hrhs : 0 ≤ (x * dotL rest - y * normX2 rest) * (x * dotL rest - y * normX2 rest) +
          (x * x) * (normX2 rest * normY2 rest - dotL rest * dotL rest) := by
        have s1 := sq_nonneg (x * dotL rest - y * normX2 rest)
        have s2 := Int.mul_nonneg (sq_nonneg x) hgap
        omega
      have hcross : 0 ≤ x * x * normY2 rest + y * y * normX2 rest - 2 * x * y * dotL rest := by
        by_cases hc : 0 ≤ x * x * normY2 rest + y * y * normX2 rest - 2 * x * y * dotL rest
        · exact hc
        · have hbad : normX2 rest * (x * x * normY2 rest + y * y * normX2 rest - 2 * x * y * dotL rest) < 0 :=
            Int.mul_neg_of_pos_of_neg hApos (by omega)
          omega
      have hstep :
          (x * x + normX2 rest) * (y * y + normY2 rest) - (x * y + dotL rest) * (x * y + dotL rest) =
          (normX2 rest * normY2 rest - dotL rest * dotL rest) +
          (x * x * normY2 rest + y * y * normX2 rest - 2 * x * y * dotL rest) := by grind
      omega

/-- Theorem 3: Universal arbitrary-dimension squared-norm triangle bound ||x + y||^2 ≤ 2||x||^2 + 2||y||^2! -/
theorem arbitrary_dimension_factor2_triangle_all_lists (xs : List (Int × Int)) :
    normX2 xs + 2 * dotL xs + normY2 xs ≤ 2 * normX2 xs + 2 * normY2 xs := by
  induction xs with
  | nil => decide
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    simp only [normX2, normY2, dotL]
    have hs := sq_nonneg (x - y)
    have hid : x * x + y * y - 2 * (x * y) = (x - y) * (x - y) := by grind
    omega

end D4DiscreteDiscreteDiscreteArbitraryDimensionListCauchySchwarzBridge
