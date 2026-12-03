/-
  D4DiscreteDiscreteWaveEquationEnergyConservationBridge.lean
  Constructive Flagship Bridge #256 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Hybrid Monte Carlo (HMC) Symplectic Leapfrog Shadow-Hamiltonian Conservation:
  - Symplectic leapfrog step (q', p') = (q + p, p - k * (q + p)) (stiffness k = (ω Δt)^2),
  - Exact modified / shadow Hamiltonian H_mod(q, p) = k q^2 + k q p + p^2:
    * EXACT 1-step conservation H_mod(q', p') = H_mod(q, p) for ALL k, q, p ∈ Z
      (zero secular energy drift in HMC trajectories!),
    * Exact all-time conservation H_mod(step^t(q, p)) = H_mod(q, p) for ALL t : Nat,
    * Exact CFL positive-definiteness 4 H_mod(q, p) = k (2 q + p)^2 + (4 - k) p^2 >= 0
      for ALL 0 < k < 4 (exact leapfrog stability boundary ω Δt < 2!).
-/

namespace D4DiscreteDiscreteWaveEquationEnergyConservationBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

structure Phase where
  q : Int
  p : Int
  deriving DecidableEq

/-- Exact symplectic leapfrog step with stiffness k = (ω Δt)^2. -/
def leapfrog (k : Int) (s : Phase) : Phase :=
  ⟨s.q + s.p, s.p - k * (s.q + s.p)⟩

def leapfrogIter (k : Int) : Nat → Phase → Phase
  | 0, s => s
  | t + 1, s => leapfrog k (leapfrogIter k t s)

/-- Exact leapfrog shadow Hamiltonian H_mod(q, p) = k q^2 + k q p + p^2. -/
def shadowH (k : Int) (s : Phase) : Int :=
  k * (s.q * s.q) + k * (s.q * s.p) + s.p * s.p

/-- Theorem 1: Exact 1-step shadow-Hamiltonian invariance H_mod(leapfrog(k, s)) = H_mod(s)
    for ALL k, q, p ∈ Z (explaining zero secular energy drift in HMC!). -/
theorem leapfrog_shadow_hamiltonian_exact_invariant (k : Int) (s : Phase) :
    shadowH k (leapfrog k s) = shadowH k s := by
  cases s with
  | mk q p =>
    simp only [shadowH, leapfrog, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    have sqk : ∀ a b : Int, k * a * (k * b) = k * (k * (a * b)) := by
      intro a b; rw [Int.mul_assoc k a (k * b), Int.mul_left_comm a k b]
    have lk : ∀ a b : Int, a * (k * b) = k * (a * b) := fun a b => Int.mul_left_comm a k b
    have rk : ∀ a b : Int, k * a * b = k * (a * b) := fun a b => Int.mul_assoc k a b
    rw [sqk q q, sqk q p, sqk p q, sqk p p,
        lk q q, lk q p, lk p q, lk p p,
        rk q p, rk p p]
    rw [Int.mul_comm p q]
    omega

/-- Theorem 2: Exact all-time shadow-Hamiltonian conservation along arbitrary-length HMC
    trajectories: H_mod(leapfrog^t(s)) = H_mod(s) for ALL t : Nat! -/
theorem leapfrog_shadow_hamiltonian_all_time (k : Int) (s : Phase) (t : Nat) :
    shadowH k (leapfrogIter k t s) = shadowH k s := by
  induction t with
  | zero => rfl
  | succ m ih =>
    simp only [leapfrogIter]
    rw [leapfrog_shadow_hamiltonian_exact_invariant, ih]

/-- Theorem 3: Exact CFL stability positive-definiteness (0 <= k <= 4):
    4 * H_mod(q, p) = k * (2 q + p)^2 + (4 - k) * p^2 >= 0! -/
theorem leapfrog_cfl_stability_positivity (k : Int) (s : Phase) (hk0 : 0 ≤ k) (hk4 : k ≤ 4) :
    (4 * shadowH k s = k * ((2 * s.q + s.p) * (2 * s.q + s.p)) + (4 - k) * (s.p * s.p)) ∧
    (0 ≤ shadowH k s) := by
  cases s with
  | mk q p =>
    have hid : 4 * (k * (q * q) + k * (q * p) + p * p) =
        k * ((2 * q + p) * (2 * q + p)) + (4 - k) * (p * p) := by
      simp only [Int.mul_add, Int.add_mul, Int.sub_mul]
      have e1 : 2 * q * (2 * q) = 4 * (q * q) := by
        rw [Int.mul_assoc 2 q (2 * q), Int.mul_left_comm q 2 q, ← Int.mul_assoc 2 2]; rfl
      have e2 : 2 * q * p = 2 * (q * p) := Int.mul_assoc 2 q p
      have e3 : p * (2 * q) = 2 * (q * p) := by rw [Int.mul_left_comm p 2 q, Int.mul_comm p q]
      have e4 : k * (4 * (q * q)) = 4 * (k * (q * q)) := Int.mul_left_comm k 4 (q * q)
      have e5 : k * (2 * (q * p)) = 2 * (k * (q * p)) := Int.mul_left_comm k 2 (q * p)
      rw [e1, e2, e3, e4, e5]
      omega
    have s1 : 0 ≤ k * ((2 * q + p) * (2 * q + p)) := Int.mul_nonneg hk0 (sq_nonneg _)
    have s2 : 0 ≤ (4 - k) * (p * p) := Int.mul_nonneg (by omega) (sq_nonneg _)
    exact ⟨hid, by simp only [shadowH]; omega⟩

end D4DiscreteDiscreteWaveEquationEnergyConservationBridge
