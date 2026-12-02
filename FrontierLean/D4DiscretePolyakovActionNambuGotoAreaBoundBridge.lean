/-
  D4DiscretePolyakovActionNambuGotoAreaBoundBridge.lean
  Constructive Flagship Bridge #197 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Polyakov vs. Nambu-Goto bosonic string action inequality:
  - For a 2x2 symmetric worldsheet induced metric h = [[a, b], [b, d]],
    the Polyakov action density is proportional to Tr(h) = a + d while the
    Nambu-Goto area density is √det(h) = √(a d - b^2),
  - Exact algebraic identity:
      (a + d)^2 - 4 * (a * d - b^2) = (a - d)^2 + 4 * b^2 >= 0,
  - Therefore 4 * det(h) <= (Tr(h))^2 ALWAYS (Polyakov >= Nambu-Goto!),
  - Exact conformal-gauge saturation biconditional:
      (Tr(h))^2 = 4 * det(h)  <==>  a = d ∧ b = 0  (conformal metric h = λ I_2!).
-/

namespace D4DiscretePolyakovActionNambuGotoAreaBoundBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

private theorem sq_zero_iff (x : Int) (h : x * x = 0) : x = 0 := by
  if hx : x = 0 then
    exact hx
  else if hp : 0 < x then
    have := Int.mul_pos hp hp
    omega
  else
    have hn : 0 < -x := by omega
    have h2 : 0 < (-x) * (-x) := Int.mul_pos hn hn
    rw [Int.neg_mul_neg] at h2
    omega

/-- Theorem 1: Exact Polyakov-Nambu-Goto discriminant identity:
    (a + d)^2 - 4 * (a * d - b^2) = (a - d)^2 + 4 * b^2 for ALL a, b, d : Int. -/
theorem polyakov_nambu_goto_gap_exact (a b d : Int) :
    (a + d) * (a + d) - 4 * (a * d - b * b) = (a - d) * (a - d) + 4 * (b * b) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  rw [Int.mul_comm d a]
  omega

/-- Theorem 2: Universal Polyakov dominance over Nambu-Goto area:
    4 * (a * d - b^2) <= (a + d)^2 for ALL worldsheet metric entries a, b, d : Int! -/
theorem polyakov_dominates_nambu_goto (a b d : Int) :
    4 * (a * d - b * b) ≤ (a + d) * (a + d) := by
  have hid := polyakov_nambu_goto_gap_exact a b d
  have s1 := sq_nonneg (a - d)
  have s2 := sq_nonneg b
  omega

/-- Theorem 3: Exact conformal-gauge saturation theorem:
    Polyakov equals Nambu-Goto ((a + d)^2 = 4 * (a * d - b^2))
    if and only if the worldsheet metric is conformal (a = d ∧ b = 0)! -/
theorem polyakov_equals_nambu_goto_iff_conformal (a b d : Int) :
    (a + d) * (a + d) = 4 * (a * d - b * b) ↔ (a = d ∧ b = 0) := by
  constructor
  · intro heq
    have hid := polyakov_nambu_goto_gap_exact a b d
    have s1 := sq_nonneg (a - d)
    have s2 := sq_nonneg b
    have hz1 : (a - d) * (a - d) = 0 := by omega
    have hz2 : b * b = 0 := by omega
    have had := sq_zero_iff (a - d) hz1
    have hb := sq_zero_iff b hz2
    exact ⟨by omega, hb⟩
  · intro h
    rcases h with ⟨rfl, rfl⟩
    simp only [Int.mul_zero, Int.sub_zero]
    simp only [Int.mul_add, Int.add_mul]
    omega

/-- Theorem 4: Exact positive-definite worldsheet metric implies positive Polyakov trace:
    if a > 0 and det(h) = a * d - b^2 > 0, then d > 0 and Tr(h) = a + d >= 2! -/
theorem positive_worldsheet_metric_trace_pos (a b d : Int)
    (ha : 0 < a) (hdet : 0 < a * d - b * b) :
    0 < d ∧ 2 ≤ a + d := by
  have hb := sq_nonneg b
  have had : 0 < a * d := by omega
  have hd : 0 < d := by
    if hle : d ≤ 0 then
      have hneg : 0 ≤ a * (-d) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_neg] at hneg
      omega
    else
      omega
  exact ⟨hd, by omega⟩

end D4DiscretePolyakovActionNambuGotoAreaBoundBridge
