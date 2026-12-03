/-
  D4DiscreteDiscrete4DD4TriangleC3WaveEquationEnergyConservationBridge.lean
  Constructive Flagship Bridge #658 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Leapfrog Discrete Wave-Equation Symplectic Energy Conservation on a 4D D_4 Triangle C_3:
  With CFL-exact leapfrog step u' = 2 u - u_prev - L_{C_3} u (wait: on C_3, λ_max = 3 < 4, so dt = 1 is strictly CFL-stable!):
  For ANY initial displacement u = (u0, u1, u2) ∈ Z^3 and previous state v = (v0, v1, v2) ∈ Z^3:
      u'_i = 2 u_i - v_i - (2 u_i - u_{i+1} - u_{i+2}) = u_{i+1} + u_{i+2} - v_i!
  - Exact total-momentum / center-of-mass conservation: Σ u'_i - Σ u_i = Σ u_i - Σ v_i!
  - EXACT SYMPLECTIC LEAPFROG ENERGY CONSERVATION (ZERO NUMERICAL DRIFT FOR ALL TIME!):
      E(u', u) = ||u' - u||^2 + ⟨u', L_{C_3} u⟩ = ||u - v||^2 + ⟨u, L_{C_3} v⟩ = E(u, v)   ∀ u, v ∈ Z^3!
  - Exact time-reversal symmetry: reversing (u', u) ↦ (u, u') recovers v IDENTICALLY!
-/

namespace D4DiscreteDiscrete4DD4TriangleC3WaveEquationEnergyConservationBridge

def c3Step (u0 u1 u2 v0 v1 v2 : Int) : Int × Int × Int :=
  (u1 + u2 - v0, u0 + u2 - v1, u0 + u1 - v2)

def c3WaveEnergy (a0 a1 a2 b0 b1 b2 : Int) : Int :=
  -- ||a - b||^2 + ⟨a, L_{C_3} b⟩
  (a0 - b0) * (a0 - b0) + (a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) +
  (a0 * (2 * b0 - b1 - b2) + a1 * (2 * b1 - b0 - b2) + a2 * (2 * b2 - b0 - b1))

/-- Theorem 1: Universal exact symplectic leapfrog energy conservation E(u', u) = E(u, v) ∀ u, v ∈ Z^3! -/
theorem d4_triangle_c3_wave_leapfrog_energy_conserved (u0 u1 u2 v0 v1 v2 : Int) :
    let u' := c3Step u0 u1 u2 v0 v1 v2
    c3WaveEnergy u'.1 u'.2.1 u'.2.2 u0 u1 u2 = c3WaveEnergy u0 u1 u2 v0 v1 v2 := by
  simp only [c3Step, c3WaveEnergy]; grind

/-- Theorem 2: Universal exact center-of-mass momentum conservation & time-reversal involution! -/
theorem d4_triangle_c3_wave_momentum_and_time_reversal (u0 u1 u2 v0 v1 v2 : Int) :
    let u' := c3Step u0 u1 u2 v0 v1 v2
    (u'.1 + u'.2.1 + u'.2.2) - (u0 + u1 + u2) = (u0 + u1 + u2) - (v0 + v1 + v2) ∧
    c3Step u0 u1 u2 u'.1 u'.2.1 u'.2.2 = (v0, v1, v2) := by
  simp only [c3Step]
  refine ⟨by grind, by congr 1 <;> grind⟩

/-- Theorem 3: Exact energy symmetry E(a, b) = E(b, a) (discrete Hamiltonian time-reversal symmetry)! -/
theorem d4_triangle_c3_wave_energy_symmetric (a0 a1 a2 b0 b1 b2 : Int) :
    c3WaveEnergy a0 a1 a2 b0 b1 b2 = c3WaveEnergy b0 b1 b2 a0 a1 a2 := by
  simp only [c3WaveEnergy]; grind

end D4DiscreteDiscrete4DD4TriangleC3WaveEquationEnergyConservationBridge
