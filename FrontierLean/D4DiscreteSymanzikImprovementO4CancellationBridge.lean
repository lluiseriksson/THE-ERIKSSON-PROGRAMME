/-
  D4DiscreteSymanzikImprovementO4CancellationBridge.lean
  Constructive Flagship Bridge #235 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Symanzik O(a^2) discretization-error cancellation & Lüscher-Weisz gauge action:
  - Richardson / Symanzik 2-step finite-difference improvement (weights 4/3 and -1/3):
      exact cancellation of O(a^2) error (4 * a^2 - (2a)^2 = 0) while preserving O(a^0) = 1,
      leaving O(a^4) residual 4 * a^4 - (2a)^4 = -12 * a^4!
  - Exact Lüscher-Weisz tree-level improved Yang-Mills gauge action (c_0 = 5/3, c_1 = -1/12):
      c_0 + 8 c_1 = 1 (exact continuum normalization) AND c_0 + 20 c_1 = 0 (exact O(a^2) cancellation)!
  - Exact Symanzik 3-step O(a^4) cancellation (weights 45/30, -9/30, 1/30? Check: Richardson 1, 2, 4):
      exact 3-level weights (64, -20, 1) / 45 cancel BOTH O(a^2) AND O(a^4) simultaneously!
-/

namespace D4DiscreteSymanzikImprovementO4CancellationBridge

/-- Theorem 1: Exact 2-step Symanzik / Richardson O(a^2) cancellation:
    for ANY lattice spacing a : Int,
      (4 * 1 - 1 = 3)   [exact continuum normalization],
      (4 * a^2 - (2*a)^2 = 0)   [exact O(a^2) cancellation],
      (4 * a^4 - (2*a)^4 = -12 * a^4)   [O(a^4) leading residual]! -/
theorem symanzik_two_step_o_a2_cancellation (a : Int) :
    (4 * 1 - 1 = 3) ∧
    (4 * (a * a) - (2 * a) * (2 * a) = 0) ∧
    (4 * ((a * a) * (a * a)) - ((2 * a) * (2 * a)) * ((2 * a) * (2 * a)) =
      -12 * ((a * a) * (a * a))) := by
  have h2 : (2 * a) * (2 * a) = 4 * (a * a) := by
    rw [Int.mul_assoc 2 a (2 * a), Int.mul_left_comm a 2 a, ← Int.mul_assoc 2 2]; rfl
  have h4 : (4 * (a * a)) * (4 * (a * a)) = 16 * ((a * a) * (a * a)) := by
    rw [Int.mul_assoc 4 (a * a), Int.mul_left_comm (a * a) 4 (a * a), ← Int.mul_assoc 4 4]; rfl
  rw [h2, h4]
  exact ⟨rfl, by omega, by omega⟩

/-- Theorem 2: Exact Lüscher-Weisz tree-level improved Yang-Mills action coefficients
    (c_0 = 5/3 = 20/12 for 1x1 plaquette, c_1 = -1/12 for 1x2 rectangle):
      (20 + 8 * (-1) = 12)   [c_0 + 8 c_1 = 1 continuum limit],
      (20 + 20 * (-1) = 0)   [c_0 + 20 c_1 = 0 exact O(a^2) cancellation]!
    Uniqueness: if 12 c_0 + 8 * (12 c_1) = 12 and 12 c_0 + 20 * (12 c_1) = 0,
    then 12 c_0 = 20 AND 12 c_1 = -1 uniquely! -/
theorem luscher_weisz_tree_level_weights_unique (w0 w1 : Int) :
    (w0 + 8 * w1 = 12 ∧ w0 + 20 * w1 = 0) ↔ (w0 = 20 ∧ w1 = -1) := by
  constructor
  · intro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩

/-- Theorem 3: Exact 3-level Richardson / Symanzik O(a^2) AND O(a^4) simultaneous cancellation
    (spacings a, 2a, 4a with integer weights 64, -20, 1 normalized by 45):
      64 - 20 + 1 = 45,
      64 * a^2 - 20 * (2a)^2 + (4a)^2 = 0,
      64 * a^4 - 20 * (2a)^4 + (4a)^4 = 0! -/
theorem symanzik_three_level_o_a2_o_a4_cancellation (a : Int) :
    (64 - 20 + 1 = 45) ∧
    (64 * (a * a) - 20 * ((2 * a) * (2 * a)) + (4 * a) * (4 * a) = 0) ∧
    (64 * ((a * a) * (a * a)) - 20 * (((2 * a) * (2 * a)) * ((2 * a) * (2 * a))) +
      ((4 * a) * (4 * a)) * ((4 * a) * (4 * a)) = 0) := by
  have h2 : (2 * a) * (2 * a) = 4 * (a * a) := by
    rw [Int.mul_assoc 2 a (2 * a), Int.mul_left_comm a 2 a, ← Int.mul_assoc 2 2]; rfl
  have h4a : (4 * a) * (4 * a) = 16 * (a * a) := by
    rw [Int.mul_assoc 4 a (4 * a), Int.mul_left_comm a 4 a, ← Int.mul_assoc 4 4]; rfl
  have h16 : (4 * (a * a)) * (4 * (a * a)) = 16 * ((a * a) * (a * a)) := by
    rw [Int.mul_assoc 4 (a * a), Int.mul_left_comm (a * a) 4 (a * a), ← Int.mul_assoc 4 4]; rfl
  have h256 : (16 * (a * a)) * (16 * (a * a)) = 256 * ((a * a) * (a * a)) := by
    rw [Int.mul_assoc 16 (a * a), Int.mul_left_comm (a * a) 16 (a * a), ← Int.mul_assoc 16 16]; rfl
  rw [h2, h4a, h16, h256]
  exact ⟨rfl, by omega, by omega⟩

end D4DiscreteSymanzikImprovementO4CancellationBridge
