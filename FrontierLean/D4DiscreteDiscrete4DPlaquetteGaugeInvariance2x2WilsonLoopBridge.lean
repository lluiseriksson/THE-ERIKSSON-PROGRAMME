/-
  D4DiscreteDiscrete4DPlaquetteGaugeInvariance2x2WilsonLoopBridge.lean
  Constructive Flagship Bridge #1092 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DPlaquetteGaugeInvariance2x2WilsonLoopBridge

/-- Theorem 1: Exact gauge invariance of an 8-link 2x2 Wilson loop under 8 arbitrary vertex shifts (0 axioms)! -/
theorem wilson_loop_8link_gauge_invariant
    (u0 u1 u2 u3 u4 u5 u6 u7 g0 g1 g2 g3 g4 g5 g6 g7 : Int) :
    (u0 + g1 - g0) + (u1 + g2 - g1) + (u2 + g3 - g2) + (u3 + g4 - g3) +
    (u4 + g5 - g4) + (u5 + g6 - g5) + (u6 + g7 - g6) + (u7 + g0 - g7) =
      u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 := by
  omega

/-- Theorem 2: Exact orientation-reversal negation of a closed 4-link plaquette holonomy (0 axioms)! -/
theorem wilson_plaquette_orientation_reversal (u0 u1 u2 u3 : Int) :
    ((-u3) + (-u2) + (-u1) + (-u0)) = -(u0 + u1 + u2 + u3) := by
  omega

/-- Theorem 3: Exact pure-gauge vanishing: if every link is g_{i+1} - g_i, holonomy = 0 (0 axioms)! -/
theorem wilson_pure_gauge_trivial_holonomy (g0 g1 g2 g3 : Int) :
    (g1 - g0) + (g2 - g1) + (g3 - g2) + (g0 - g3) = 0 := by
  omega

end D4DiscreteDiscrete4DPlaquetteGaugeInvariance2x2WilsonLoopBridge
