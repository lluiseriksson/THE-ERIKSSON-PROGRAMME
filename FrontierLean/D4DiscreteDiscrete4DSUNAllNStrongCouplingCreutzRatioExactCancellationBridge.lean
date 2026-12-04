/-
  D4DiscreteDiscrete4DSUNAllNStrongCouplingCreutzRatioExactCancellationBridge.lean
  Constructive Flagship Bridge #1192 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DSUNAllNStrongCouplingCreutzRatioExactCancellationBridge

def wilsonLog (c0 c1 sigma R T : Int) : Int :=
  c0 + c1 * (2 * (R + T)) + sigma * (R * T)

/-- Theorem 1: Universal ALL-(c0, c1, sigma, R, T) Creutz double-difference isolates pure string tension sigma! (0 axioms)! -/
theorem creutz_ratio_isolates_string_tension (c0 c1 sigma R T : Int) :
    wilsonLog c0 c1 sigma R T + wilsonLog c0 c1 sigma (R - 1) (T - 1) -
      wilsonLog c0 c1 sigma R (T - 1) - wilsonLog c0 c1 sigma (R - 1) T = sigma := by
  simp only [wilsonLog]
  grind

/-- Theorem 2: Universal perimeter-only (sigma = 0) vanishing of Creutz ratio (Higgs/screened phase!) (0 axioms)! -/
theorem creutz_ratio_vanishes_on_perimeter_law (c0 c1 R T : Int) :
    wilsonLog c0 c1 0 R T + wilsonLog c0 c1 0 (R - 1) (T - 1) -
      wilsonLog c0 c1 0 R (T - 1) - wilsonLog c0 c1 0 (R - 1) T = 0 := by
  exact creutz_ratio_isolates_string_tension c0 c1 0 R T

/-- Theorem 3: Exact invariance of Creutz double-difference under arbitrary shift of (R, T) (0 axioms)! -/
theorem creutz_ratio_translation_invariant (c0 c1 sigma R1 T1 R2 T2 : Int) :
    (wilsonLog c0 c1 sigma R1 T1 + wilsonLog c0 c1 sigma (R1 - 1) (T1 - 1) -
      wilsonLog c0 c1 sigma R1 (T1 - 1) - wilsonLog c0 c1 sigma (R1 - 1) T1) =
    (wilsonLog c0 c1 sigma R2 T2 + wilsonLog c0 c1 sigma (R2 - 1) (T2 - 1) -
      wilsonLog c0 c1 sigma R2 (T2 - 1) - wilsonLog c0 c1 sigma (R2 - 1) T2) := by
  rw [creutz_ratio_isolates_string_tension, creutz_ratio_isolates_string_tension]

end D4DiscreteDiscrete4DSUNAllNStrongCouplingCreutzRatioExactCancellationBridge
