/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-10EGR8M6MQ8F48JQ/
  Paper: Exact Classical Vacuum Positivity, Site-Reflection Positivity Classification, Link-Reflection Rigidity, and the d_c = 4 No-Go Transition for Six-Link Improved Lattice Gauge Actions
  Source: papers/2026/12/10/ARR-2026-10EGR8M6MQ8F48JQ/lean/ImprovedRP/FactorialBreakdown.lean (2026-12-17)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  ImprovedRP/FactorialBreakdown.lean
  Exact combinatorial, algebraic, and super-exponential factorial-dominance theorems underlying
  the full-torus Gauss-law-invariant U(1) link-RP breakdown at EVERY finite beta > 0,
  the exact 3-index 1-square Gauss-law triangle inequality, the mixed-chair O(beta^6)
  bounds for SO(N) and Sp(n), the general-d crossing-loop count, the odd-N baryon parity
  lemma, and the nonlinear staggered zero-action cancellation at x = 5/48.

  Pure Init (Lean 4.36.0): 0 Mathlib, 0 sorry, 0 Classical.choice, 0 native_decide, 0 grind.
-/

namespace ImprovedRP.FactorialBreakdown

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

private theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_add_ge_pow (k : Nat) : ∀ m : Nat, (k + 1) ^ m * fact k ≤ fact (k + m)
  | 0 => by simp
  | m + 1 => by
    have ih := fact_add_ge_pow k m
    rw [show k + (m + 1) = (k + m) + 1 by omega, fact_succ]
    rw [Nat.pow_succ]
    have h1 : (k + 1) * ((k + 1) ^ m * fact k) ≤ (k + 1) * fact (k + m) :=
      Nat.mul_le_mul_left (k + 1) ih
    have h2 : (k + 1) * fact (k + m) ≤ (k + m + 1) * fact (k + m) :=
      Nat.mul_le_mul_right (fact (k + m)) (by omega)
    have h3 : (k + 1) ^ m * (k + 1) * fact k = (k + 1) * ((k + 1) ^ m * fact k) := by
      rw [Nat.mul_comm ((k + 1) ^ m) (k + 1), Nat.mul_assoc]
    rw [h3]
    exact Nat.le_trans h1 h2

theorem fact_mul_le_fact_add (a : Nat) : ∀ b : Nat, fact a * fact b ≤ fact (a + b)
  | 0 => by simp [fact]
  | b + 1 => by
    have ih := fact_mul_le_fact_add a b
    rw [show a + (b + 1) = (a + b) + 1 by omega, fact_succ, fact_succ]
    have h1 : (b + 1) * (fact a * fact b) ≤ (b + 1) * fact (a + b) :=
      Nat.mul_le_mul_left (b + 1) ih
    have h2 : (b + 1) * fact (a + b) ≤ (a + b + 1) * fact (a + b) :=
      Nat.mul_le_mul_right (fact (a + b)) (by omega)
    have h3 : fact a * ((b + 1) * fact b) = (b + 1) * (fact a * fact b) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (fact a) (b + 1), Nat.mul_assoc]
    rw [h3]
    exact Nat.le_trans h1 h2

/-! Super-exponential full-torus Gauss-law factorial dominance:
    (4k)! > C^k * (k!)^2 for all k >= 1 and C <= 2k. -/
theorem torus_u1_factorial_dominance (C k : Nat) (hC : C ≤ 2 * k) (hk : 1 ≤ k) :
    C ^ k * (fact k * fact k) < fact (4 * k) := by
  have hkk : fact k * fact k ≤ fact (2 * k) := by
    have h := fact_mul_le_fact_add k k
    rw [show k + k = 2 * k by omega] at h
    exact h
  have h24 : (2 * k + 1) ^ (2 * k) * fact (2 * k) ≤ fact (4 * k) := by
    have h := fact_add_ge_pow (2 * k) (2 * k)
    rw [show 2 * k + 2 * k = 4 * k by omega] at h
    exact h
  have hpow1 : C ^ k < (2 * k + 1) ^ k := by
    have hlt : C < 2 * k + 1 := by omega
    have aux : ∀ n : Nat, 1 ≤ n → C ^ n < (2 * k + 1) ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simpa using hlt
        | succ r =>
          have hih := ih (by omega)
          rw [Nat.pow_succ, Nat.pow_succ]
          have s1 : C ^ (r + 1) * C ≤ C ^ (r + 1) * (2 * k + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have s2 : C ^ (r + 1) * (2 * k + 1) < (2 * k + 1) ^ (r + 1) * (2 * k + 1) :=
            Nat.mul_lt_mul_of_pos_right hih (by omega)
          exact Nat.lt_of_le_of_lt s1 s2
    exact aux k hk
  have hpow2 : (2 * k + 1) ^ k ≤ (2 * k + 1) ^ (2 * k) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : C ^ k < (2 * k + 1) ^ (2 * k) := Nat.lt_of_lt_of_le hpow1 hpow2
  have hpos_kk : 0 < fact k * fact k := Nat.mul_pos (fact_pos k) (fact_pos k)
  have s1 : C ^ k * (fact k * fact k) < (2 * k + 1) ^ (2 * k) * (fact k * fact k) :=
    Nat.mul_lt_mul_of_pos_right hpow hpos_kk
  have s2 : (2 * k + 1) ^ (2 * k) * (fact k * fact k) ≤ (2 * k + 1) ^ (2 * k) * fact (2 * k) :=
    Nat.mul_le_mul_left _ hkk
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le s1 s2) h24

/-! Exact 3-index triangle inequality for the 1-square Gauss-law Target-minus sum T_-(k):
    whenever p1 + p2 + p3 + p4 = 0, the four plaquette Fourier indices
    m_a = k - p1 - p4, m_b = k - p1 - p3, m_c = k - p2 - p3, m_d = k - p2 - p4
    satisfy m_a + m_b + m_c + m_d = 4k and hence |m_a| + |m_b| + |m_c| + |m_d| >= 4k. -/
theorem target_minus_3index_triangle_bound (k : Nat) (p1 p2 p3 p4 : Int)
    (hsum : p1 + p2 + p3 + p4 = 0) :
    4 * k ≤ ((k : Int) - p1 - p4).natAbs + ((k : Int) - p1 - p3).natAbs +
            ((k : Int) - p2 - p3).natAbs + ((k : Int) - p2 - p4).natAbs := by
  omega

/-! Exact full-torus Target-minus Bessel order lower bound:
    every crossing plaquette and parallelogram has |v . w_-| <= 2, so 2*M >= 8*k -> M >= 4*k. -/
theorem target_minus_order_lower_bound (k M : Nat) (h : 8 * k ≤ 2 * M) :
    4 * k ≤ M := by
  omega

/-! Exact general-d crossing-loop count on a spatial plaquette Q_0:
    4 crossing plaquettes + (4 central + 4*(4*(2*(d-2)-1)) neighboring) crossing parallelograms
    = 4 + (32*d - 76) = 32*d - 72 for every d >= 3. -/
theorem crossing_loop_count_general_d (d : Nat) (hd : 3 ≤ d) :
    4 + (4 + 4 * (4 * (2 * (d - 2) - 1))) = 32 * d - 72 := by
  omega

/-! Exact mixed-chair O(beta^6) dominance bounds for the triple-plaquette witness:
    (a) SO(N) (N >= 3): gamma_SO(N) = (N-1)(N-2)/(2*N^2) < 1/2 < 1, i.e. (N-1)*(N-2) < N^2;
    (b) Sp(n) (n >= 2): gamma_Sp(n) = (2n+1)(n+1)/(4*n^2) < 1, i.e. (2n+1)*(n+1) < 4*n^2;
    (c) SU(2) = Sp(1) (n = 1): gamma_SU(2) = 3/2 > 1 (6 > 4), giving sign flip at pure c3. -/
theorem mixed_chair_bound_SO (N : Nat) (hN : 3 ≤ N) :
    (N - 1) * (N - 2) < N * N ∧ (N - 1) * (N - 2) < 2 * (N * N) := by
  have h1 : (N - 1) * (N - 2) + (3 * N - 2) = N * N := by
    have : N = (N - 2) + 2 := by omega
    have hsub : N - 1 = (N - 2) + 1 := by omega
    rw [hsub]
    generalize N - 2 = m at *
    have hN2 : N = m + 2 := this
    rw [hN2]
    have : (m + 1) * m + (3 * (m + 2) - 2) = (m + 2) * (m + 2) := by
      have : 3 * (m + 2) - 2 = 3 * m + 4 := by omega
      rw [this]
      rw [Nat.add_mul, Nat.mul_add, Nat.add_mul]
      omega
    exact this
  constructor <;> omega

theorem mixed_chair_bound_Sp (n : Nat) (hn : 2 ≤ n) :
    (2 * n + 1) * (n + 1) < 4 * (n * n) ∧
    16 * ((2 * n + 1) * (n + 1)) ≤ 15 * (4 * (n * n)) := by
  have h1 : (2 * n + 1) * (n + 1) = 2 * (n * n) + 3 * n + 1 := by
    rw [Nat.add_mul, Nat.mul_add]
    have : 2 * n * n = 2 * (n * n) := Nat.mul_assoc 2 n n
    omega
  have hm : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
  constructor
  · omega
  · have h16 : 16 * (2 * (n * n) + 3 * n + 1) = 32 * (n * n) + 48 * n + 16 := by omega
    have h60 : 15 * (4 * (n * n)) = 60 * (n * n) := by omega
    have h4 : 4 ≤ n * n := by
      have : 2 * 2 ≤ n * n := Nat.mul_le_mul hn hn
      omega
    omega

theorem mixed_chair_SU2_sign_flip :
    (2 * 1 + 1) * (1 + 1) = 6 ∧ 4 * (1 * 1) = 4 := by
  decide

/-! Exact algebraic cancellation of the 4D staggered nonlinear zero-action family at x = 5/48:
    S_1 = 0 and S_3 = 8*S_0 imply 48 * S_LW(x = 5/48) = -40*S_0 + 0 + 5*(8*S_0) = 0. -/
theorem staggered_zero_action_4d_endpoint (S0 : Int) :
    (-40 : Int) * S0 + 5 * (8 * S0) = 0 := by
  omega

/-! Exact parity lemma for the SU(N) and SO(N) (odd N) baryon witness at c0 < 0:
    a sum of N odd natural numbers (lengths of N paths from x_* to x_* + e_1) is odd. -/
theorem odd_baryon_total_length : ∀ (ls : List Nat),
    ls.length % 2 = 1 → (∀ x ∈ ls, x % 2 = 1) → ls.sum % 2 = 1
  | [], hlen, _ => by simp at hlen
  | [x], _, hall => by
    have hx := hall x (by simp)
    simp [hx]
  | x :: y :: rest, hlen, hall => by
    have hx := hall x (by simp)
    have hy := hall y (by simp)
    have hrest : ∀ z ∈ rest, z % 2 = 1 := fun z hz => hall z (by simp [hz])
    have hlen_r : rest.length % 2 = 1 := by simp at hlen; omega
    have ih := odd_baryon_total_length rest hlen_r hrest
    simp only [List.sum_cons]
    omega

end ImprovedRP.FactorialBreakdown
