/-
  D4DiscreteDiscrete4DLatticeGaugePathReversalInvolutionBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DLatticeGaugePathReversalInvolutionBridge

/-- Theorem 1: Reversing a signed lattice displacement twice is the identity: -(-dx) = dx (0 axioms). -/
theorem path_reversal_involution (dx dy dz dt : Int) :
    -(-dx) = dx ∧ -(-dy) = dy ∧ -(-dz) = dz ∧ -(-dt) = dt := by
  omega

/-- Theorem 2: Concatenating a path with its reverse has identically zero net displacement (0 axioms). -/
theorem backtrack_zero_displacement (dx dy dz dt : Int) :
    dx + (-dx) = 0 ∧ dy + (-dy) = 0 ∧ dz + (-dz) = 0 ∧ dt + (-dt) = 0 := by
  omega

/-- Theorem 3: Rectangular Wilson loop perimeter 2*(R + T) is always even for all R, T : Nat (0 axioms). -/
theorem wilson_loop_perimeter_even (R T : Nat) :
    (2 * (R + T)) % 2 = 0 := by
  exact Nat.mul_mod_right 2 (R + T)

end D4DiscreteDiscrete4DLatticeGaugePathReversalInvolutionBridge
