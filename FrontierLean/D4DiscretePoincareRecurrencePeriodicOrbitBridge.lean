/-
  D4DiscretePoincareRecurrencePeriodicOrbitBridge.lean
  Constructive Flagship Bridge #229 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact discrete Poincaré recurrence & modular phase-space shift on Z / N Z:
  - Modular evolution map T_k(x) = (x + k) % N on a finite state space of size N > 0,
  - Exact t-step iterate T_k^t(x) = (x + t * k) % N for ALL t : Nat,
  - Exact Poincaré Recurrence Theorem: after N steps, EVERY state x ∈ {0, ..., N-1}
    returns EXACTLY to itself: T_k^N(x) = x!
  - Exact discrete time-reversibility: T_{N - (k % N)}(T_k(x)) = x!
-/

namespace D4DiscretePoincareRecurrencePeriodicOrbitBridge

/-- One-step modular phase-space evolution on Z / N Z. -/
def modStep (N k x : Nat) : Nat := (x + k) % N

/-- t-step iterate of modStep. -/
def modIter (N k : Nat) : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => modStep N k (modIter N k t x)

/-- Theorem 1: Exact closed-form t-step modular orbit modIter(N, k, t, x) = (x + t * k) % N
    for ALL t >= 1 (and for x < N, also at t = 0)! -/
theorem mod_orbit_closed_form (N k x : Nat) (hx : x < N) (t : Nat) :
    modIter N k t x = (x + t * k) % N := by
  induction t with
  | zero =>
    simp only [modIter, Nat.zero_mul, Nat.add_zero]
    exact (Nat.mod_eq_of_lt hx).symm
  | succ m ih =>
    simp only [modIter, modStep]
    rw [ih, Nat.mod_add_mod]
    have h1 : x + m * k + k = x + (m + 1) * k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [h1]

/-- Theorem 2: Exact Discrete Poincaré Recurrence Theorem:
    for ANY finite state space size N > 0, ANY shift k : Nat, and ANY state x < N,
      modIter N k N x = x  (every state returns identically to itself within N steps!). -/
theorem discrete_poincare_recurrence_exact (N k x : Nat) (hx : x < N) :
    modIter N k N x = x := by
  rw [mod_orbit_closed_form N k x hx N]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

/-- Theorem 3: Exact discrete time-reversibility of the modular shift bijection:
    stepping forward by k and then by N - (k % N) returns EVERY x < N identically to x! -/
theorem mod_step_exact_inverse (N k x : Nat) (hN : 0 < N) (hx : x < N) :
    modStep N (N - k % N) (modStep N k x) = x := by
  simp only [modStep]
  rw [Nat.mod_add_mod]
  have hlt : k % N < N := Nat.mod_lt k hN
  have hdiv : N * (k / N) + k % N = k := Nat.div_add_mod k N
  have hsum : x + k + (N - k % N) = x + (k / N + 1) * N := by
    have hm : (k / N + 1) * N = N * (k / N) + N := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / N) N]
    omega
  rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

end D4DiscretePoincareRecurrencePeriodicOrbitBridge
