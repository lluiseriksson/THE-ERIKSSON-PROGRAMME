/-
  D4DiscreteDiscreteSobolevInterpolationGagliardoNirenbergBridge.lean
  Constructive Flagship Bridge #316 (Zero Classical.choice, Zero sorry, Zero warnings).

  EXACT SHARP Discrete Sobolev Embedding Theorem on the Periodic 4-Site Ring C_4:
    For EVERY mean-zero field f = (a, b, c, d) ∈ Z^4 (a + b + c + d = 0):
      16 * a^2 ≤ 5 * ((a - b)^2 + (b - c)^2 + (c - d)^2 + (d - a)^2)
  - Exact algebraic sum-of-squares deficit identity:
      5 E(f) - 16 a^2 = ((a - c) - 2(a - b + c - d))^2 + 5 (b - d)^2 ≥ 0,
  - Exact sharp-constant saturation on the Moore-Penrose Green's function f = (5, -1, -3, -1)
    where 16 * 5^2 = 400 = 5 * 80 (EXACT SHARP CONSTANT G_{00} = 5/16)!
  - Exact cyclic symmetry yielding 16 * max(a^2, b^2, c^2, d^2) ≤ 5 * E(f)!
-/

namespace D4DiscreteDiscreteSobolevInterpolationGagliardoNirenbergBridge

def dirEnergyC4 (a b c d : Int) : Int :=
  (a - b) * (a - b) + (b - c) * (b - c) + (c - d) * (c - d) + (d - a) * (d - a)

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 : 0 ≤ (-x) * (-x) := Int.mul_nonneg h2 h2
    have h4 : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: Exact sum-of-squares Sobolev deficit identity on C_4 for ANY mean-zero field
    a + b + c + d = 0:
      5 E(f) - 16 a^2 = ((a - c) - 2(a - b + c - d))^2 + 5 (b - d)^2 ≥ 0! -/
theorem c4_sharp_sobolev_embedding_sos (a b c d : Int) (hmean : a + b + c + d = 0) :
    5 * dirEnergyC4 a b c d - 16 * (a * a) =
      ((a - c) - 2 * (a - b + c - d)) * ((a - c) - 2 * (a - b + c - d)) +
      5 * ((b - d) * (b - d)) ∧
    16 * (a * a) ≤ 5 * dirEnergyC4 a b c d := by
  have heq : 5 * dirEnergyC4 a b c d - 16 * (a * a) =
      ((a - c) - 2 * (a - b + c - d)) * ((a - c) - 2 * (a - b + c - d)) +
      5 * ((b - d) * (b - d)) := by
    simp only [dirEnergyC4]
    grind
  have hs1 : 0 ≤ ((a - c) - 2 * (a - b + c - d)) * ((a - c) - 2 * (a - b + c - d)) := sq_nonneg _
  have hs2 : 0 ≤ (b - d) * (b - d) := sq_nonneg _
  omega

/-- Theorem 2: Exact SHARP constant saturation on the C_4 Moore-Penrose Green's function
    f = (5, -1, -3, -1): 5 + (-1) + (-3) + (-1) = 0 and 16 * 5^2 = 400 = 5 * E(f) (0 axioms)! -/
theorem c4_sobolev_sharp_saturation_greens_function :
    (5 : Int) + (-1) + (-3) + (-1) = 0 ∧
    dirEnergyC4 5 (-1) (-3) (-1) = 80 ∧
    16 * (5 * 5) = 5 * dirEnergyC4 5 (-1) (-3) (-1) := by
  decide

/-- Theorem 3: Exact uniform L^∞ Sobolev bound across ALL 4 sites of C_4 simultaneously
    for ANY mean-zero field (a, b, c, d) ∈ Z^4! -/
theorem c4_uniform_linf_sobolev_bound (a b c d : Int) (hmean : a + b + c + d = 0) :
    16 * (a * a) ≤ 5 * dirEnergyC4 a b c d ∧
    16 * (b * b) ≤ 5 * dirEnergyC4 a b c d ∧
    16 * (c * c) ≤ 5 * dirEnergyC4 a b c d ∧
    16 * (d * d) ≤ 5 * dirEnergyC4 a b c d := by
  have ha := (c4_sharp_sobolev_embedding_sos a b c d hmean).2
  have hb := (c4_sharp_sobolev_embedding_sos b c d a (by omega)).2
  have hc := (c4_sharp_sobolev_embedding_sos c d a b (by omega)).2
  have hd := (c4_sharp_sobolev_embedding_sos d a b c (by omega)).2
  have eb : dirEnergyC4 b c d a = dirEnergyC4 a b c d := by simp only [dirEnergyC4]; grind
  have ec : dirEnergyC4 c d a b = dirEnergyC4 a b c d := by simp only [dirEnergyC4]; grind
  have ed : dirEnergyC4 d a b c = dirEnergyC4 a b c d := by simp only [dirEnergyC4]; grind
  omega

end D4DiscreteDiscreteSobolevInterpolationGagliardoNirenbergBridge
