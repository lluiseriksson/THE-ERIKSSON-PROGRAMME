/-
  D4DiscreteDiscreteDiscreteTituEngelRadonThreePointInequalityBridge.lean
  Constructive Flagship Bridge #648 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 3-Point Titu-Engel / Radon Inequality (Constructive Variational / Spectral Lower Bound):
  In cleared integer form (equivalent to a^2/u + b^2/v + c^2/w ≥ (a+b+c)^2 / (u+v+w) for u, v, w > 0):
      (u + v + w) * (v w a^2 + u w b^2 + u v c^2) - u v w * (a + b + c)^2
        = w * (v a - u b)^2 + v * (w a - u c)^2 + u * (w b - v c)^2 ≥ 0   ∀ u, v, w ≥ 0, ∀ a, b, c ∈ Z!
  Plus exact 2-point Titu-Engel (u + v)(v a^2 + u b^2) - u v (a + b)^2 = (v a - u b)^2 ≥ 0!
-/

namespace D4DiscreteDiscreteDiscreteTituEngelRadonThreePointInequalityBridge

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

/-- Theorem 1: Universal 2-point Titu-Engel identity (u+v)(v a^2 + u b^2) - u v (a+b)^2 = (v a - u b)^2 ≥ 0! -/
theorem titu_engel_two_point_exact (a b u v : Int) :
    (u + v) * (v * (a * a) + u * (b * b)) - u * v * ((a + b) * (a + b)) =
      (v * a - u * b) * (v * a - u * b) ∧
    u * v * ((a + b) * (a + b)) ≤ (u + v) * (v * (a * a) + u * (b * b)) := by
  have hid : (u + v) * (v * (a * a) + u * (b * b)) - u * v * ((a + b) * (a + b)) =
      (v * a - u * b) * (v * a - u * b) := by grind
  have s := sq_nonneg (v * a - u * b)
  exact ⟨hid, by omega⟩

/-- Theorem 2: Universal 3-point Titu-Engel / Radon exact weighted SOS identity! -/
theorem titu_engel_three_point_exact_sos (a b c u v w : Int) :
    (u + v + w) * (v * w * (a * a) + u * w * (b * b) + u * v * (c * c)) -
      u * v * w * ((a + b + c) * (a + b + c)) =
    w * ((v * a - u * b) * (v * a - u * b)) +
    v * ((w * a - u * c) * (w * a - u * c)) +
    u * ((w * b - v * c) * (w * b - v * c)) := by
  grind

/-- Theorem 3: Universal 3-point Titu-Engel / Radon inequality for ALL u, v, w ≥ 0 and ALL a, b, c ∈ Z! -/
theorem titu_engel_three_point_inequality (a b c u v w : Int)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    u * v * w * ((a + b + c) * (a + b + c)) ≤
    (u + v + w) * (v * w * (a * a) + u * w * (b * b) + u * v * (c * c)) := by
  have hid := titu_engel_three_point_exact_sos a b c u v w
  have t1 := Int.mul_nonneg hw (sq_nonneg (v * a - u * b))
  have t2 := Int.mul_nonneg hv (sq_nonneg (w * a - u * c))
  have t3 := Int.mul_nonneg hu (sq_nonneg (w * b - v * c))
  omega

end D4DiscreteDiscreteDiscreteTituEngelRadonThreePointInequalityBridge
