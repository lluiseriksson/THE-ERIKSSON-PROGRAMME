/-
  D4DiscreteNoetherConservationAndDiscreteFluxBridge.lean
  Constructive Flagship Bridge #237 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Discrete Continuity Equation & Noether Charge Conservation on a Periodic Ring:
  - Sum operator sumN(f, N) = ∑_{i=0}^{N-1} f(i),
  - Exact telescoping flux divergence identity ∑_{i=0}^{N-1} (J(i) - J(i+1)) = J(0) - J(N) ∀ N : Nat,
  - Exact global Noether charge conservation Q(t + 1) = Q(t) under local continuity
      ρ_{t+1}(i) - ρ_t(i) = J_t(i) - J_t(i + 1)  with periodic boundary flux J_t(N) = J_t(0),
  - Exact all-time conservation Q(t) = Q(0) for ALL t : Nat!
-/

namespace D4DiscreteNoetherConservationAndDiscreteFluxBridge

/-- Finite sum ∑_{i=0}^{N-1} f(i). -/
def sumN (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumN f n + f n

private theorem sumN_add (f g : Nat → Int) (N : Nat) :
    sumN (fun i => f i + g i) N = sumN f N + sumN g N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumN, ih]
    omega

/-- Theorem 1: Exact discrete Gauss / divergence telescoping identity:
    ∑_{i=0}^{N-1} (J(i) - J(i + 1)) = J(0) - J(N) for ALL J : Nat → Int and ALL N : Nat! -/
theorem discrete_flux_divergence_telescoping (J : Nat → Int) (N : Nat) :
    sumN (fun i => J i - J (i + 1)) N = J 0 - J N := by
  induction N with
  | zero =>
    simp only [sumN]
    omega
  | succ k ih =>
    simp only [sumN, ih]
    omega

private theorem sumN_congr (f g : Nat → Int) (h : ∀ i, f i = g i) (N : Nat) :
    sumN f N = sumN g N := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumN, ih, h k]

/-- Theorem 2: Exact one-step Noether charge conservation Q(t + 1) = Q(t)
    from local discrete continuity ρ'(i) = ρ(i) + (J(i) - J(i + 1)) and periodic flux J(N) = J(0)! -/
theorem discrete_noether_one_step_conservation (N : Nat) (rho rhoNext J : Nat → Int)
    (hcont : ∀ i, rhoNext i = rho i + (J i - J (i + 1)))
    (hper : J N = J 0) :
    sumN rhoNext N = sumN rho N := by
  have heq : sumN rhoNext N = sumN (fun i => rho i + (J i - J (i + 1))) N :=
    sumN_congr rhoNext (fun i => rho i + (J i - J (i + 1))) hcont N
  rw [heq, sumN_add, discrete_flux_divergence_telescoping, hper]
  omega

/-- Theorem 3: Exact all-time Noether charge conservation Q(t) = Q(0) for ALL t : Nat! -/
theorem discrete_noether_all_time_conservation (N : Nat) (rho J : Nat → Nat → Int)
    (hcont : ∀ t i, rho (t + 1) i = rho t i + (J t i - J t (i + 1)))
    (hper : ∀ t, J t N = J t 0) (t : Nat) :
    sumN (rho t) N = sumN (rho 0) N := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [discrete_noether_one_step_conservation N (rho k) (rho (k + 1)) (J k) (hcont k) (hper k), ih]

end D4DiscreteNoetherConservationAndDiscreteFluxBridge
