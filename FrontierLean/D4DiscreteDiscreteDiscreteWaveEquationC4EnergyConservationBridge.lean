/-
  D4DiscreteDiscreteDiscreteWaveEquationC4EnergyConservationBridge.lean
  Constructive Flagship Bridge #458 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Symplectic Energy Conservation of the Discrete 1D Wave Equation on Periodic C_4:
  For the CFL=1 discrete wave update u^{n+1}_j = u^n_{j+1} + u^n_{j-1} - u^{n-1}_j on Z/4Z:
  - Defining kinetic+potential energy
      E(u, v) = Σ_{j=0}^3 (u_j - v_j)^2 + Σ_{j=0}^3 (u_{j+1} - u_j)(v_{j+1} - v_j)
    proves the EXACT discrete conservation law E(u^{n+1}, u^n) = E(u^n, u^{n-1}) for EVERY state (u, v) ∈ Z^4 × Z^4!
  - Plus exact time-reversibility (applying the wave step to (v, u) recovers u^{n-1}) and total-momentum conservation!
-/

namespace D4DiscreteDiscreteDiscreteWaveEquationC4EnergyConservationBridge

abbrev Vec4 := Int × Int × Int × Int

def waveStep (u v : Vec4) : Vec4 :=
  (u.2.1 + u.2.2.2 - v.1,
   u.2.2.1 + u.1 - v.2.1,
   u.2.2.2 + u.2.1 - v.2.2.1,
   u.1 + u.2.2.1 - v.2.2.2)

def waveEnergy (u v : Vec4) : Int :=
  (u.1 - v.1) * (u.1 - v.1) + (u.2.1 - v.2.1) * (u.2.1 - v.2.1) +
  (u.2.2.1 - v.2.2.1) * (u.2.2.1 - v.2.2.1) + (u.2.2.2 - v.2.2.2) * (u.2.2.2 - v.2.2.2) +
  (u.2.1 - u.1) * (v.2.1 - v.1) + (u.2.2.1 - u.2.1) * (v.2.2.1 - v.2.1) +
  (u.2.2.2 - u.2.2.1) * (v.2.2.2 - v.2.2.1) + (u.1 - u.2.2.2) * (v.1 - v.2.2.2)

def sum4 (u : Vec4) : Int := u.1 + u.2.1 + u.2.2.1 + u.2.2.2

/-- Theorem 1: EXACT universal symplectic wave-energy conservation E(u^{n+1}, u^n) = E(u^n, u^{n-1}) ∀ u, v ∈ Z^4! -/
theorem c4_wave_equation_exact_energy_conservation (u v : Vec4) :
    waveEnergy (waveStep u v) u = waveEnergy u v := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  simp only [waveEnergy, waveStep]
  grind

/-- Theorem 2: Exact discrete time-reversibility: stepping backward from (u, u^{n+1}) recovers v identically! -/
theorem c4_wave_equation_exact_time_reversibility (u v : Vec4) :
    waveStep u (waveStep u v) = v := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  simp only [waveStep]
  refine Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind)))

/-- Theorem 3: Exact total-momentum conservation Σ (u^{n+1} - u^n) = Σ (u^n - u^{n-1}) ∀ u, v ∈ Z^4! -/
theorem c4_wave_equation_momentum_conservation (u v : Vec4) :
    sum4 (waveStep u v) - sum4 u = sum4 u - sum4 v := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  simp only [sum4, waveStep]; grind

end D4DiscreteDiscreteDiscreteWaveEquationC4EnergyConservationBridge
