/-
  D4DiscreteGaussLawConstraintCommutativityBridge.lean
  Constructive Flagship Bridge #257 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Lattice Gauss-Law Constraint & Periodic Torus Charge Neutrality:
  - Vertex Gauss-law divergence G_E(v) = E(v + 1) - E(v),
  - Exact periodic-torus net-charge neutrality ∑_{v=0}^{N-1} G_E(v) = 0 whenever E(N) = E(0)
    (exact topological obstruction to a single isolated charge on a closed torus!),
  - Exact Gauss-law commutation with Wilson/Polyakov flux-loop excitations:
      shifting E(v) ↦ E(v) + c leaves EVERY vertex Gauss constraint G(v) identically unchanged!
  - Exact electric-field energy shift identity under flux-loop insertion E ↦ E + c!
-/

namespace D4DiscreteGaussLawConstraintCommutativityBridge

def sumN (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- Theorem 1: Exact Periodic Torus Gauss-Law Charge Neutrality:
    if E(N) = E(0), then total color charge ∑_{v=0}^{N-1} (E(v + 1) - E(v)) = 0 identically! -/
theorem periodic_torus_gauss_law_neutrality (E : Nat → Int) (N : Nat) (hper : E N = E 0) :
    sumN (fun v => E (v + 1) - E v) N = 0 := by
  have htel : sumN (fun v => E (v + 1) - E v) N = E N - E 0 := by
    clear hper
    induction N with
    | zero => simp only [sumN]; omega
    | succ k ih => simp only [sumN, ih]; omega
  omega

/-- Theorem 2: Exact Gauss-law invariance under closed electric-flux loop excitations
    E(v) ↦ E(v) + c: every vertex Gauss divergence is identically preserved! -/
theorem gauss_law_invariant_under_flux_loop (E : Nat → Int) (c : Int) (v : Nat) :
    (E (v + 1) + c) - (E v + c) = E (v + 1) - E v := by
  omega

/-- Theorem 3: Exact electric-field Casimir energy shift under closed flux-loop excitation:
    ∑_{v=0}^{N-1} (E(v) + c)^2 = ∑_{v=0}^{N-1} E(v)^2 + 2 c ∑_{v=0}^{N-1} E(v) + N c^2! -/
theorem electric_energy_flux_loop_shift (E : Nat → Int) (c : Int) (N : Nat) :
    sumN (fun v => (E v + c) * (E v + c)) N =
    sumN (fun v => E v * E v) N + 2 * c * sumN E N + (N : Int) * (c * c) := by
  induction N with
  | zero =>
    simp only [sumN, Int.ofNat_zero, Int.mul_zero, Int.zero_mul, Int.add_zero]
  | succ k ih =>
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    simp only [sumN, ih]
    rw [hcast]
    simp only [Int.mul_add, Int.add_mul, Int.one_mul]
    rw [Int.mul_comm (E k) c, Int.mul_assoc 2 c (E k)]
    omega

end D4DiscreteGaussLawConstraintCommutativityBridge
