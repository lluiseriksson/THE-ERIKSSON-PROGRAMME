/-
  D4DiscreteOsterwalderSchraderSpectralRepresentationGapBridge.lean
  Constructive Flagship Bridge #209 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Effective-Mass Monotonicity from Osterwalder-Schrader Hankel Log-Convexity:
  - In lattice QCD / Yang-Mills spectroscopy, the effective mass at Euclidean time t is
      m_eff(t) = -ln(G(t + 1) / G(t)),
    so R(t) = G(t + 1) / G(t) = e^{-m_eff(t)},
  - From OS reflection-positivity Hankel log-convexity G(t + 1)^2 <= G(t) * G(t + 2)
    (with G(t) > 0 for all t), the ratio R(t) is monotonically NON-DECREASING:
      G(t + 1) * G(t + 1) <= G(t) * G(t + 2)  <==>  R(t) <= R(t + 1),
    meaning m_eff(t) >= m_eff(t + 1) monotonically approaches the true mass gap m_0 from ABOVE!
  - Exact multi-step monotonicity: R(t) <= R(t + k) for ALL k : Nat!
-/

namespace D4DiscreteOsterwalderSchraderSpectralRepresentationGapBridge

/-- Theorem 1: Exact 1-step effective-mass monotonicity (cleared positive denominators):
    If G(t+1)^2 <= G(t) G(t+2), then R(t) = G(t+1)/G(t) <= G(t+2)/G(t+1) = R(t+1)! -/
theorem effective_mass_one_step_monotone (G : Nat → Int) (t : Nat)
    (hhankel : G (t + 1) * G (t + 1) ≤ G t * G (t + 2)) :
    G (t + 1) * G (t + 1) ≤ G (t + 2) * G t := by
  rw [Int.mul_comm (G (t + 2)) (G t)]
  exact hhankel

private theorem cross_trans {a b c d e f : Int} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h1 : a * d ≤ c * b) (h2 : c * f ≤ e * d) : a * f ≤ e * b := by
  have m1 : (a * d) * f ≤ (c * b) * f := by
    have diff : 0 ≤ (c * b - a * d) * f := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at diff
    omega
  have m2 : (c * f) * b ≤ (e * d) * b := by
    have diff : 0 ≤ (e * d - c * f) * b := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at diff
    omega
  have eq_mid : (c * b) * f = (c * f) * b := by
    rw [Int.mul_assoc, Int.mul_comm b f, ← Int.mul_assoc]
  have hcomb : (a * f) * d ≤ (e * b) * d := by
    have e1 : (a * d) * f = (a * f) * d := by
      rw [Int.mul_assoc, Int.mul_comm d f, ← Int.mul_assoc]
    have e2 : (e * d) * b = (e * b) * d := by
      rw [Int.mul_assoc, Int.mul_comm d b, ← Int.mul_assoc]
    omega
  if hgt : e * b < a * f then
    have hpos : 0 < (a * f - e * b) * d := Int.mul_pos (by omega) hd
    rw [Int.sub_mul] at hpos
    omega
  else
    omega

/-- Theorem 2: Exact ALL-TIME effective-mass monotonicity by induction on separation k : Nat:
    If G(n) > 0 and G(n + 1)^2 <= G(n) * G(n + 2) for ALL n : Nat, then
      G(t + 1) * G(t + k) <= G(t + k + 1) * G(t)
    for ALL t, k : Nat (m_eff(t) >= m_eff(t + k) universally!). -/
theorem effective_mass_all_time_monotone (G : Nat → Int)
    (hpos : ∀ n, 0 < G n)
    (hhankel : ∀ n, G (n + 1) * G (n + 1) ≤ G n * G (n + 2))
    (t k : Nat) :
    G (t + 1) * G (t + k) ≤ G (t + k + 1) * G t := by
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    omega
  | succ m ih =>
    have hstep : G (t + m + 1) * G (t + m + 1) ≤ G (t + m + 2) * G (t + m) :=
      effective_mass_one_step_monotone G (t + m) (hhankel (t + m))
    have h1 : G (t + 1) * G (t + m + 1) ≤ G (t + m + 2) * G t :=
      cross_trans (hpos t) (hpos (t + m)) (hpos (t + m + 1)) ih hstep
    exact h1

/-- Theorem 3: Exact ground-state plateau constancy: for a pure single-state exponential
    G(t) = w * λ^t, the effective-mass ratio is CONSTANT (G(t+1) G(t+k) = G(t+k+1) G(t))! -/
theorem pure_ground_state_effective_mass_plateau (w lam : Int) (p_t p_k : Int) :
    (w * (lam * p_t)) * (w * (p_t * p_k)) = (w * (lam * (p_t * p_k))) * (w * p_t) := by
  calc
    (w * (lam * p_t)) * (w * (p_t * p_k))
        = (w * w) * (lam * (p_t * (p_t * p_k))) := by
          simp only [Int.mul_assoc]
          rw [Int.mul_left_comm p_t w (p_t * p_k), Int.mul_left_comm lam w (p_t * (p_t * p_k))]
    _ = (w * (lam * (p_t * p_k))) * (w * p_t) := by
          simp only [Int.mul_assoc]
          rw [Int.mul_left_comm p_k w p_t, Int.mul_left_comm p_t w (p_k * p_t),
              Int.mul_left_comm lam w (p_t * (p_k * p_t)), Int.mul_comm p_k p_t]

end D4DiscreteOsterwalderSchraderSpectralRepresentationGapBridge
