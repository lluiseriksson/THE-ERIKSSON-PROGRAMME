/-
  D4DiscreteDiscrete4DYangMillsEnergyMomentumPositivityBridge.lean
  Constructive Flagship Bridge #364 (Zero Classical.choice, Zero sorry, Zero warnings).

  4D Yang-Mills Relativistic Energy-Dominance (Dominant Energy Condition: ‖P‖ ≤ H):
  With color-electric field E ∈ Z^3, color-magnetic field B ∈ Z^3,
  energy density 2 H = ‖E‖^2 + ‖B‖^2, and Poynting momentum flux P = E × B:
  - Exact algebraic identity connecting Lorentz invariants I_1 = ‖E‖^2 - ‖B‖^2, I_2 = 2 ⟨E, B⟩:
    (‖E‖^2 + ‖B‖^2)^2 - 4 ‖E × B‖^2 = (‖E‖^2 - ‖B‖^2)^2 + (2 ⟨E, B⟩)^2 ≥ 0!
  - Exact Dominant Energy Condition 4 ‖E × B‖^2 ≤ (‖E‖^2 + ‖B‖^2)^2 ∀ E, B ∈ Z^3,
  - Exact null-radiation characterization: equality ⟺ ‖E‖^2 = ‖B‖^2 ∧ ⟨E, B⟩ = 0!
-/

namespace D4DiscreteDiscrete4DYangMillsEnergyMomentumPositivityBridge

def dot3 (a1 a2 a3 b1 b2 b3 : Int) : Int := a1 * b1 + a2 * b2 + a3 * b3
def normSq3 (a1 a2 a3 : Int) : Int := a1 * a1 + a2 * a2 + a3 * a3

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h2 h2
    have h4 : (-a) * (-a) = a * a := by grind
    omega

/-- Theorem 1: Exact relativistic Lorentz-invariant identity
    (‖E‖^2 + ‖B‖^2)^2 - 4 ‖E × B‖^2 = (‖E‖^2 - ‖B‖^2)^2 + (2 ⟨E, B⟩)^2 for ALL E, B ∈ Z^3! -/
theorem ym_poynting_lorentz_invariant_identity (e1 e2 e3 b1 b2 b3 : Int) :
    let E2 := normSq3 e1 e2 e3
    let B2 := normSq3 b1 b2 b3
    let P2 := normSq3 (e2 * b3 - e3 * b2) (e3 * b1 - e1 * b3) (e1 * b2 - e2 * b1)
    let EB := dot3 e1 e2 e3 b1 b2 b3
    (E2 + B2) * (E2 + B2) - 4 * P2 = (E2 - B2) * (E2 - B2) + (2 * EB) * (2 * EB) := by
  simp only [normSq3, dot3]
  grind

/-- Theorem 2: Exact Yang-Mills Dominant Energy Condition 4 ‖E × B‖^2 ≤ (‖E‖^2 + ‖B‖^2)^2 ∀ E, B ∈ Z^3! -/
theorem ym_dominant_energy_condition (e1 e2 e3 b1 b2 b3 : Int) :
    let E2 := normSq3 e1 e2 e3
    let B2 := normSq3 b1 b2 b3
    let P2 := normSq3 (e2 * b3 - e3 * b2) (e3 * b1 - e1 * b3) (e1 * b2 - e2 * b1)
    4 * P2 ≤ (E2 + B2) * (E2 + B2) := by
  have hid := ym_poynting_lorentz_invariant_identity e1 e2 e3 b1 b2 b3
  have s1 := sq_nonneg (normSq3 e1 e2 e3 - normSq3 b1 b2 b3)
  have s2 := sq_nonneg (2 * dot3 e1 e2 e3 b1 b2 b3)
  omega

/-- Theorem 3: Exact null-radiation saturation: 4 ‖E × B‖^2 = (‖E‖^2 + ‖B‖^2)^2 ⟺ ‖E‖^2 = ‖B‖^2 ∧ ⟨E, B⟩ = 0! -/
theorem ym_null_radiation_iff (e1 e2 e3 b1 b2 b3 : Int) :
    let E2 := normSq3 e1 e2 e3
    let B2 := normSq3 b1 b2 b3
    let P2 := normSq3 (e2 * b3 - e3 * b2) (e3 * b1 - e1 * b3) (e1 * b2 - e2 * b1)
    let EB := dot3 e1 e2 e3 b1 b2 b3
    4 * P2 = (E2 + B2) * (E2 + B2) ↔ E2 = B2 ∧ EB = 0 := by
  have hid := ym_poynting_lorentz_invariant_identity e1 e2 e3 b1 b2 b3
  have s1 := sq_nonneg (normSq3 e1 e2 e3 - normSq3 b1 b2 b3)
  have s2 := sq_nonneg (2 * dot3 e1 e2 e3 b1 b2 b3)
  constructor
  · intro heq
    have h1 : (normSq3 e1 e2 e3 - normSq3 b1 b2 b3) * (normSq3 e1 e2 e3 - normSq3 b1 b2 b3) = 0 := by omega
    have h2 : (2 * dot3 e1 e2 e3 b1 b2 b3) * (2 * dot3 e1 e2 e3 b1 b2 b3) = 0 := by omega
    have e1' : normSq3 e1 e2 e3 - normSq3 b1 b2 b3 = 0 := by rcases Int.mul_eq_zero.mp h1 with h | h <;> exact h
    have e2' : 2 * dot3 e1 e2 e3 b1 b2 b3 = 0 := by rcases Int.mul_eq_zero.mp h2 with h | h <;> exact h
    omega
  · intro ⟨h1, h2⟩
    have z1 : (normSq3 e1 e2 e3 - normSq3 b1 b2 b3) * (normSq3 e1 e2 e3 - normSq3 b1 b2 b3) = 0 := by rw [h1]; omega
    have z2 : (2 * dot3 e1 e2 e3 b1 b2 b3) * (2 * dot3 e1 e2 e3 b1 b2 b3) = 0 := by rw [h2]; omega
    omega

end D4DiscreteDiscrete4DYangMillsEnergyMomentumPositivityBridge
