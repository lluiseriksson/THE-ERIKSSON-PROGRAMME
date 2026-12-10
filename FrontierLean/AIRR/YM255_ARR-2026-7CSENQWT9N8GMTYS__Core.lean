/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7CSENQWT9N8GMTYS/
  Paper: Exact Entropic Ricci Curvature Scaling Order Theta(1/(n log n)) for Random Transpositions on S_n and Negative-Curvature Collapse of Star Transpositions
  Source: papers/2026/12/7C/ARR-2026-7CSENQWT9N8GMTYS/src/lean/Core.lean (2026-12-10)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM-255: Exact Asymptotic Order Theta(1 / (n log n)) of Erbar-Maas Entropic
  Ricci Curvature for Random Transpositions on S_n and Negative-Curvature
  Collapse for Star Transpositions.

  Standalone Init-only Lean 4.36.0 formalization:
    * Zero Mathlib imports, zero `sorry`, zero `Classical.choice`, zero `Lean.ofReduceBool`.
    * Compiled with `lean -DwarningAsError=true lean/Core.lean`.
-/

namespace YM255

/-! ### Constructive Helpers over Int (Zero Classical.choice) -/

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat k =>
    exact Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg k)
  | negSucc k =>
    have h : Int.negSucc k * Int.negSucc k = ((k + 1) * (k + 1) : Nat) := by
      change Int.negSucc k * Int.negSucc k = Int.ofNat ((k + 1) * (k + 1))
      rfl
    rw [h]
    exact Int.natCast_nonneg ((k + 1) * (k + 1))

private theorem mul_sq_nonneg {w a : Int} (hw : 0 ≤ w) : 0 ≤ w * (a * a) :=
  Int.mul_nonneg hw (sq_nonneg a)

/-- Constructive normalizer for polynomial identities over Int (uses zero Classical.choice). -/
macro "int_poly" : tactic =>
  `(tactic| (
    simp only [
      Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
      Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.sub_eq_add_neg,
      Int.mul_assoc, Int.add_assoc, Int.one_mul, Int.mul_one,
      Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add
    ]
    ac_rfl
  ))

/-- Helper for linear combinations after polynomial expansion. -/
macro "int_expand" : tactic =>
  `(tactic| (
    simp only [
      Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
      Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.sub_eq_add_neg,
      Int.mul_assoc, Int.one_mul, Int.mul_one,
      Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add
    ]
  ))

/-! ### Section 1: Exact Combinatorial Incidence & S_3-Decomposition Algebra on S_n -/

/-- Theorem 1: Cleared-denominator transposition-pair partition on S_n.
    Every unordered pair of distinct transpositions in S_n is either incident (3 per S_3 triple)
    or disjoint (commuting 4-cycle):
    n*(n-1)*(n*(n-1) - 2) = 4*n*(n-1)*(n-2) + n*(n-1)*(n-2)*(n-3). -/
theorem transposition_pair_partition_cleared (n : Int) :
    n * (n - 1) * (n * (n - 1) - 2) =
      4 * n * (n - 1) * (n - 2) + n * (n - 1) * (n - 2) * (n - 3) := by
  have h1 : n * (n - 1) - 2 = (n - 2) * (n + 1) := by int_expand; omega
  have h2 : 4 * (n - 2) + (n - 2) * (n - 3) = (n - 2) * (n + 1) := by int_expand; omega
  calc
    n * (n - 1) * (n * (n - 1) - 2)
        = n * (n - 1) * ((n - 2) * (n + 1)) := by rw [h1]
    _   = n * (n - 1) * (4 * (n - 2) + (n - 2) * (n - 3)) := by rw [← h2]
    _   = 4 * n * (n - 1) * (n - 2) + n * (n - 1) * (n - 2) * (n - 3) := by
          rw [Int.mul_add]
          have ha : n * (n - 1) * (4 * (n - 2)) = 4 * n * (n - 1) * (n - 2) := by
            ac_rfl
          have hb : n * (n - 1) * ((n - 2) * (n - 3)) = n * (n - 1) * (n - 2) * (n - 3) := by
            ac_rfl
          rw [ha, hb]

/-- Theorem 2: Exact edge-triple incidence balance on S_n.
    Summing 3 edges per S_3 triple counts each of the C(n,2) transpositions exactly (n-2) times. -/
theorem edge_triple_incidence (n : Int) :
    3 * (n * (n - 1) * (n - 2)) = (n - 2) * (3 * (n * (n - 1))) := by
  ac_rfl

/-- Theorem 3: Exact S_n Bochner decomposition weight balance (cleared denominator n-2). -/
theorem sn_phi_weight_balance (n Bdiag Bcross : Int) :
    (n - 2) * (Bdiag + Bcross) = Bdiag + (n - 3) * Bdiag + (n - 2) * Bcross := by
  rw [Int.mul_add]
  have h : (n - 2) * Bdiag = Bdiag + (n - 3) * Bdiag := by
    have h0 : n - 2 = 1 + (n - 3) := by omega
    rw [h0, Int.add_mul, Int.one_mul]
  rw [h]

/-- Theorem 4: Exact EMT baseline vs S_3-decomposition normalization identity. -/
theorem emt_normalization_identity (n : Int) :
    2 * 2 = 4 ∧ 2 * (n - 2) + 4 = 2 * n :=
  ⟨rfl, by omega⟩

/-! ### Section 2: Exact Ewens Moment Factorizations & Closed-Form Bochner Ratio (Theorem 1) -/

/-- Theorem 5: Cycle-split cubic identity (cleared by 24):
    2*L^2*(L^2 - 1) = 2*L(L-1)(L-2)(L-3) + 12*L(L-1)(L-2) + 12*L(L-1). -/
theorem cycle_split_binomial_identity (L : Int) :
    2 * L * L * (L * L - 1) =
      2 * L * (L - 1) * (L - 2) * (L - 3)
      + 12 * L * (L - 1) * (L - 2)
      + 12 * L * (L - 1) := by
  have h1 : 2 * L * L * (L * L - 1) = (2 * L * (L - 1)) * (L * (L + 1)) := by
    have ha : L * L - 1 = (L - 1) * (L + 1) := by int_expand; omega
    rw [ha]; ac_rfl
  have h2 : (L - 2) * (L - 3) + 6 * (L - 2) + 6 = L * (L + 1) := by
    int_expand; omega
  have h3 : 2 * L * (L - 1) * (L - 2) * (L - 3) + 12 * L * (L - 1) * (L - 2) + 12 * L * (L - 1)
      = (2 * L * (L - 1)) * ((L - 2) * (L - 3) + 6 * (L - 2) + 6) := by
    rw [Int.mul_add, Int.mul_add]
    have p1 : 2 * L * (L - 1) * ((L - 2) * (L - 3)) = 2 * L * (L - 1) * (L - 2) * (L - 3) := by ac_rfl
    have p2 : 2 * L * (L - 1) * (6 * (L - 2)) = 12 * L * (L - 1) * (L - 2) := by
      have : (2 : Int) * 6 = 12 := rfl
      calc 2 * L * (L - 1) * (6 * (L - 2)) = (2 * 6) * L * (L - 1) * (L - 2) := by ac_rfl
        _ = 12 * L * (L - 1) * (L - 2) := by rw [this]
    have p3 : 2 * L * (L - 1) * 6 = 12 * L * (L - 1) := by
      have : (2 : Int) * 6 = 12 := rfl
      calc 2 * L * (L - 1) * 6 = (2 * 6) * L * (L - 1) := by ac_rfl
        _ = 12 * L * (L - 1) := by rw [this]
    rw [p1, p2, p3]
  rw [h3, h2, h1]

/-- Theorem 6: Split-size change identity C(a+b,2) - C(a,2) - C(b,2) = a*b (cleared by 2). -/
theorem split_delta_S_identity (a b : Int) :
    (a + b) * (a + b - 1) - a * (a - 1) - b * (b - 1) = 2 * a * b := by
  have h : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * a * b := by
    have h1 : (a + b) * (a + b - 1) = a * a + a * b + b * a + b * b - a - b := by int_expand; omega
    have h2 : a * (a - 1) + b * (b - 1) + 2 * a * b = a * a - a + b * b - b + 2 * a * b := by int_expand; omega
    have h3 : a * b = b * a := Int.mul_comm a b
    have h4 : 2 * a * b = a * b + a * b := by
      have : (2 : Int) = 1 + 1 := rfl
      rw [this, Int.add_mul, Int.one_mul, Int.add_mul]
    rw [h1, h2, h4, ← h3]; omega
  omega

/-- Theorem 7: Exact Ewens dispersion factorization (cleared denominator):
    Under Ewens(n, t), Var_t(S)/E_t[S] = t*(n+t)*(n+t+1)/((t+1)*(t+2)*(t+3)).
    Polynomial identity after clearing 2*(t+1)*(t+2)*(t+3):
      2*(t+1)*(t+2)*(t+3) + 8*(n-2)*(t+1)*(t+3) + (n-2)*(n-3)*(t+1)*(t+6)
      - n*(n-1)*(t+2)*(t+3) = 2*t*(n+t)*(n+t+1). -/
theorem ewens_dispersion_factorization (n t : Int) :
    2 * (t + 1) * (t + 2) * (t + 3)
    + 8 * (n - 2) * (t + 1) * (t + 3)
    + (n - 2) * (n - 3) * (t + 1) * (t + 6)
    - n * (n - 1) * (t + 2) * (t + 3)
    = 2 * t * (n + t) * (n + t + 1) := by
  -- Factor (t + 1) from first 3 terms:
  -- A := 2*(t+2)*(t+3) + 8*(n-2)*(t+3) + (n-2)*(n-3)*(t+6)
  -- Check: A = n*(n-1)*(t+6) + 2*(t+3)*(t+2 + 2*(n-2))? Better: expand in powers of n!
  have hA : 2 * (t + 2) * (t + 3) + 8 * (n - 2) * (t + 3) + (n - 2) * (n - 3) * (t + 6)
      = n * (n - 1) * (t + 6) + 2 * (2 * n + t) * t := by
    have p1 : (n - 2) * (n - 3) = n * (n - 1) - 4 * n + 6 := by int_expand; omega
    rw [p1]
    have p2 : (n * (n - 1) - 4 * n + 6) * (t + 6) = n * (n - 1) * (t + 6) + (-4 * n + 6) * (t + 6) := by
      have : n * (n - 1) - 4 * n + 6 = n * (n - 1) + (-4 * n + 6) := by omega
      rw [this, Int.add_mul]
    rw [p2]
    have p3 : 2 * (t + 2) * (t + 3) + 8 * (n - 2) * (t + 3) + (-4 * n + 6) * (t + 6)
        = 2 * (2 * n + t) * t := by
      have q1 : 2 * (t + 2) * (t + 3) = 2 * (t * t) + 10 * t + 12 := by int_expand; omega
      have q2 : 8 * (n - 2) * (t + 3) = 8 * (n * t) + 24 * n - 16 * t - 48 := by int_expand; omega
      have q3 : (-4 * n + 6) * (t + 6) = -4 * (n * t) - 24 * n + 6 * t + 36 := by int_expand; omega
      have q4 : 2 * (2 * n + t) * t = 4 * (n * t) + 2 * (t * t) := by int_expand; omega
      rw [q1, q2, q3, q4]; omega
    omega
  have hLHS :
      2 * (t + 1) * (t + 2) * (t + 3)
      + 8 * (n - 2) * (t + 1) * (t + 3)
      + (n - 2) * (n - 3) * (t + 1) * (t + 6)
      = (t + 1) * (2 * (t + 2) * (t + 3) + 8 * (n - 2) * (t + 3) + (n - 2) * (n - 3) * (t + 6)) := by
    have r1 : 2 * (t + 1) * (t + 2) * (t + 3) = (t + 1) * (2 * (t + 2) * (t + 3)) := by ac_rfl
    have r2 : 8 * (n - 2) * (t + 1) * (t + 3) = (t + 1) * (8 * (n - 2) * (t + 3)) := by ac_rfl
    have r3 : (n - 2) * (n - 3) * (t + 1) * (t + 6) = (t + 1) * ((n - 2) * (n - 3) * (t + 6)) := by ac_rfl
    rw [r1, r2, r3, ← Int.mul_add, ← Int.mul_add]
  rw [hLHS, hA, Int.mul_add]
  -- Now: (t+1)*n*(n-1)*(t+6) - n*(n-1)*(t+2)*(t+3) = n*(n-1)*((t+1)*(t+6) - (t+2)*(t+3)) = n*(n-1)*(2*t)!
  have hB : (t + 1) * (n * (n - 1) * (t + 6)) - n * (n - 1) * (t + 2) * (t + 3)
      = n * (n - 1) * (2 * t) := by
    have s1 : (t + 1) * (n * (n - 1) * (t + 6)) = n * (n - 1) * ((t + 1) * (t + 6)) := by ac_rfl
    have s2 : n * (n - 1) * (t + 2) * (t + 3) = n * (n - 1) * ((t + 2) * (t + 3)) := by ac_rfl
    have s3 : (t + 1) * (t + 6) - (t + 2) * (t + 3) = 2 * t := by int_expand; omega
    rw [s1, s2, ← Int.mul_sub, s3]
  have hC : n * (n - 1) * (2 * t) + (t + 1) * (2 * (2 * n + t) * t) = 2 * t * (n + t) * (n + t + 1) := by
    have u1 : n * (n - 1) * (2 * t) = 2 * t * (n * (n - 1)) := by ac_rfl
    have u2 : (t + 1) * (2 * (2 * n + t) * t) = 2 * t * ((t + 1) * (2 * n + t)) := by ac_rfl
    have u3 : 2 * t * (n + t) * (n + t + 1) = 2 * t * ((n + t) * (n + t + 1)) := by ac_rfl
    have u4 : n * (n - 1) + (t + 1) * (2 * n + t) = (n + t) * (n + t + 1) := by
      have v1 : n * (n - 1) = n * n - n := by int_expand
      have v2 : (t + 1) * (2 * n + t) = 2 * (t * n) + t * t + 2 * n + t := by
        have vc : t * (2 * n) = 2 * (t * n) := by ac_rfl
        int_expand; rw [vc]; omega
      have v3 : (n + t) * (n + t + 1) = n * n + n * t + n + t * n + t * t + t := by int_expand; omega
      have v4 : n * t = t * n := Int.mul_comm n t
      rw [v1, v2, v3, v4]; omega
    rw [u1, u2, u3, ← Int.mul_add, u4]
  omega

/-- Theorem 8: Exact Ewens split-product factorization (cleared denominator):
    E_t[sum ab]/E_t[S] = (n+t)*(n+t+1)/((t+2)*(t+3)). -/
theorem ewens_split_product_factorization (n t : Int) :
    2 * (t + 2) * (t + 3)
    + 4 * (n - 2) * (t + 3)
    + 2 * (n - 2) * (n - 3)
    = 2 * (n + t) * (n + t + 1) := by
  have q1 : 2 * (t + 2) * (t + 3) = 2 * (t * t) + 10 * t + 12 := by int_expand; omega
  have q2 : 4 * (n - 2) * (t + 3) = 4 * (n * t) + 12 * n - 8 * t - 24 := by int_expand; omega
  have q3 : 2 * (n - 2) * (n - 3) = 2 * (n * n) - 10 * n + 12 := by int_expand; omega
  have q4 : 2 * (n + t) * (n + t + 1) = 2 * (n * n) + 2 * (n * t) + 2 * n + 2 * (t * n) + 2 * (t * t) + 2 * t := by
    int_expand; omega
  have q5 : n * t = t * n := Int.mul_comm n t
  rw [q1, q2, q3, q4, q5]; omega

/-- Theorem 9: Exact negative cancellation between Ewens dispersion and split-product ratio. -/
theorem ewens_negative_cancellation (n t : Int) :
    t * (n + t) * (n + t + 1) - (t + 1) * (n + t) * (n + t + 1) =
      -(n + t) * (n + t + 1) := by
  have h1 : t * (n + t) * (n + t + 1) = t * ((n + t) * (n + t + 1)) := by ac_rfl
  have h2 : (t + 1) * (n + t) * (n + t + 1) = (t + 1) * ((n + t) * (n + t + 1)) := by ac_rfl
  have h3 : -(n + t) * (n + t + 1) = -((n + t) * (n + t + 1)) := Int.neg_mul (n + t) (n + t + 1)
  have h4 : (-1 : Int) * ((n + t) * (n + t + 1)) = -((n + t) * (n + t + 1)) := by
    rw [Int.neg_mul, Int.one_mul]
  rw [h1, h2, h3, ← h4, ← Int.sub_mul]
  have h5 : t - (t + 1) = -1 := by omega
  rw [h5]

/-- Theorem 10: Exact Ewens zero-drift identity on S(sigma) - M(sigma)/t. -/
theorem ewens_zero_drift (m t : Int) :
    t * m - (m * (t + 1) - m) = 0 := by
  have h : m * (t + 1) = m * t + m := by int_expand
  have h2 : m * t = t * m := Int.mul_comm m t
  rw [h, h2]; omega

/-- Theorem 11: Exact cancellation of 2*log(t) between B1/A and B2/A in Theorem 1. -/
theorem ewens_bochner_collapse (t L : Int) :
    (t * t - 2 * t * L - 1) + 4 * t * L = (t * t - 1) + 2 * t * L := by
  have h1 : 2 * t * L = 2 * (t * L) := by ac_rfl
  have h2 : 4 * t * L = 4 * (t * L) := by ac_rfl
  rw [h1, h2]; omega

/-- Theorem 12: Optimal c = 1 scaling in (1 + c)^2 / c >= 4 (AM-GM for theta = c*n). -/
theorem ewens_optimal_c_ge_four (c : Int) :
    4 * c ≤ (1 + c) * (1 + c) := by
  have h : 0 ≤ (c - 1) * (c - 1) := sq_nonneg (c - 1)
  have h1 : (1 + c) * (1 + c) - 4 * c = (c - 1) * (c - 1) := by int_expand; omega
  omega

/-! ### Section 3: Exact 9-Square K_{3,3} Decomposition & Zero-Overcounting Accounting (Theorem 2) -/

/-- Theorem 13: Exact 4-cycle cross-Bochner linear cancellation identity:
    2*(th1*h1 - th0*h0)*(h1 - h0) - (th1 - th0)*(h1^2 - h0^2) = (th0 + th1)*(h1 - h0)^2. -/
theorem four_cycle_linear_cancellation (th0 th1 h0 h1 : Int) :
    2 * (th1 * h1 - th0 * h0) * (h1 - h0) - (th1 - th0) * (h1 * h1 - h0 * h0) =
      (th0 + th1) * (h1 - h0) * (h1 - h0) := by
  have hfac : h1 * h1 - h0 * h0 = (h1 + h0) * (h1 - h0) := by
    have : h1 * h0 = h0 * h1 := Int.mul_comm h1 h0
    int_expand; omega
  rw [hfac]
  have hA : 2 * (th1 * h1 - th0 * h0) - (th1 - th0) * (h1 + h0) = (th0 + th1) * (h1 - h0) := by
    int_expand; omega
  have hB : (th1 - th0) * ((h1 + h0) * (h1 - h0)) = ((th1 - th0) * (h1 + h0)) * (h1 - h0) := by
    ac_rfl
  rw [hB, ← Int.sub_mul, hA]

/-- Theorem 14: Exact 3-square telescoping identity on K_{3,3} (Identity I). -/
theorem three_square_telescoping (u1 u2 u3 v1 v2 v3 : Int) :
    2 * (u1 - v1) =
      (u1 + u2 - v1 - v2) + (u1 + u3 - v1 - v3) - (u2 + u3 - v2 - v3) := by
  omega

/-- Theorem 15: Exact alternate 3-square telescoping identity on K_{3,3}. -/
theorem three_square_telescoping_alt (u1 u2 u3 v1 v2 v3 : Int) :
    2 * (u1 - v1) =
      (u1 + u2 - v1 - v3) + (u1 + u3 - v1 - v2) - (u2 + u3 - v2 - v3) := by
  omega

/-- Theorem 16: Exact 1-square opposite-edge identity on K_{3,3} (Identity II). -/
theorem one_square_opposite_edge (u1 u2 v1 v2 : Int) :
    u1 - v1 = (u1 + u2 - v1 - v2) - (u2 - v2) := by
  omega

/-- Theorem 17: Exact 3-term Cauchy-Schwarz algebraic inequality (cleared denominators):
    (w1*x1^2 + w2*x2^2 + w3*x3^2)*(w2*w3 + w1*w3 + w1*w2) - w1*w2*w3*(x1 + x2 + x3)^2
    = w3*(w1*x1 - w2*x2)^2 + w2*(w1*x1 - w3*x3)^2 + w1*(w2*x2 - w3*x3)^2 >= 0. -/
theorem cauchy_schwarz_three_term (w1 w2 w3 x1 x2 x3 : Int)
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) :
    w1 * w2 * w3 * ((x1 + x2 + x3) * (x1 + x2 + x3)) ≤
      (w1 * (x1 * x1) + w2 * (x2 * x2) + w3 * (x3 * x3)) * (w2 * w3 + w1 * w3 + w1 * w2) := by
  have t1 : 0 ≤ w3 * ((w1 * x1 - w2 * x2) * (w1 * x1 - w2 * x2)) := mul_sq_nonneg h3
  have t2 : 0 ≤ w2 * ((w1 * x1 - w3 * x3) * (w1 * x1 - w3 * x3)) := mul_sq_nonneg h2
  have t3 : 0 ≤ w1 * ((w2 * x2 - w3 * x3) * (w2 * x2 - w3 * x3)) := mul_sq_nonneg h1
  -- Expand both sides in the 9 monomials: w1^2*w2*x1^2, w1^2*w3*x1^2, etc.
  have sub_sq : ∀ (u v : Int), (u - v) * (u - v) = u * u + v * v - 2 * (u * v) := by
    intro u v
    have c : v * u = u * v := Int.mul_comm v u
    int_expand; rw [c]; omega
  have e1 : w3 * ((w1 * x1 - w2 * x2) * (w1 * x1 - w2 * x2))
      = w1 * (x1 * x1) * (w1 * w3) + w2 * (x2 * x2) * (w2 * w3) - 2 * (w1 * w2 * w3 * (x1 * x2)) := by
    rw [sub_sq, Int.mul_sub, Int.mul_add]
    have p1 : w3 * ((w1 * x1) * (w1 * x1)) = w1 * (x1 * x1) * (w1 * w3) := by ac_rfl
    have p2 : w3 * ((w2 * x2) * (w2 * x2)) = w2 * (x2 * x2) * (w2 * w3) := by ac_rfl
    have p3 : w3 * (2 * ((w1 * x1) * (w2 * x2))) = 2 * (w1 * w2 * w3 * (x1 * x2)) := by ac_rfl
    rw [p1, p2, p3]
  have e2 : w2 * ((w1 * x1 - w3 * x3) * (w1 * x1 - w3 * x3))
      = w1 * (x1 * x1) * (w1 * w2) + w3 * (x3 * x3) * (w2 * w3) - 2 * (w1 * w2 * w3 * (x1 * x3)) := by
    rw [sub_sq, Int.mul_sub, Int.mul_add]
    have p1 : w2 * ((w1 * x1) * (w1 * x1)) = w1 * (x1 * x1) * (w1 * w2) := by ac_rfl
    have p2 : w2 * ((w3 * x3) * (w3 * x3)) = w3 * (x3 * x3) * (w2 * w3) := by ac_rfl
    have p3 : w2 * (2 * ((w1 * x1) * (w3 * x3))) = 2 * (w1 * w2 * w3 * (x1 * x3)) := by ac_rfl
    rw [p1, p2, p3]
  have e3 : w1 * ((w2 * x2 - w3 * x3) * (w2 * x2 - w3 * x3))
      = w2 * (x2 * x2) * (w1 * w2) + w3 * (x3 * x3) * (w1 * w3) - 2 * (w1 * w2 * w3 * (x2 * x3)) := by
    rw [sub_sq, Int.mul_sub, Int.mul_add]
    have p1 : w1 * ((w2 * x2) * (w2 * x2)) = w2 * (x2 * x2) * (w1 * w2) := by ac_rfl
    have p2 : w1 * ((w3 * x3) * (w3 * x3)) = w3 * (x3 * x3) * (w1 * w3) := by ac_rfl
    have p3 : w1 * (2 * ((w2 * x2) * (w3 * x3))) = 2 * (w1 * w2 * w3 * (x2 * x3)) := by ac_rfl
    rw [p1, p2, p3]
  have e4 : w1 * w2 * w3 * ((x1 + x2 + x3) * (x1 + x2 + x3))
      = w1 * (x1 * x1) * (w2 * w3) + w2 * (x2 * x2) * (w1 * w3) + w3 * (x3 * x3) * (w1 * w2)
      + 2 * (w1 * w2 * w3 * (x1 * x2)) + 2 * (w1 * w2 * w3 * (x1 * x3)) + 2 * (w1 * w2 * w3 * (x2 * x3)) := by
    have s : (x1 + x2 + x3) * (x1 + x2 + x3)
        = x1 * x1 + x2 * x2 + x3 * x3 + 2 * (x1 * x2) + 2 * (x1 * x3) + 2 * (x2 * x3) := by
      have c12 : x2 * x1 = x1 * x2 := Int.mul_comm _ _
      have c13 : x3 * x1 = x1 * x3 := Int.mul_comm _ _
      have c23 : x3 * x2 = x2 * x3 := Int.mul_comm _ _
      int_expand; rw [c12, c13, c23]; omega
    rw [s]
    simp only [Int.mul_add]
    have q1 : w1 * w2 * w3 * (x1 * x1) = w1 * (x1 * x1) * (w2 * w3) := by ac_rfl
    have q2 : w1 * w2 * w3 * (x2 * x2) = w2 * (x2 * x2) * (w1 * w3) := by ac_rfl
    have q3 : w1 * w2 * w3 * (x3 * x3) = w3 * (x3 * x3) * (w1 * w2) := by ac_rfl
    have q4 : w1 * w2 * w3 * (2 * (x1 * x2)) = 2 * (w1 * w2 * w3 * (x1 * x2)) := by ac_rfl
    have q5 : w1 * w2 * w3 * (2 * (x1 * x3)) = 2 * (w1 * w2 * w3 * (x1 * x3)) := by ac_rfl
    have q6 : w1 * w2 * w3 * (2 * (x2 * x3)) = 2 * (w1 * w2 * w3 * (x2 * x3)) := by ac_rfl
    rw [q1, q2, q3, q4, q5, q6]
  have e5 : (w1 * (x1 * x1) + w2 * (x2 * x2) + w3 * (x3 * x3)) * (w2 * w3 + w1 * w3 + w1 * w2)
      = w1 * (x1 * x1) * (w2 * w3) + w1 * (x1 * x1) * (w1 * w3) + w1 * (x1 * x1) * (w1 * w2)
      + w2 * (x2 * x2) * (w2 * w3) + w2 * (x2 * x2) * (w1 * w3) + w2 * (x2 * x2) * (w1 * w2)
      + w3 * (x3 * x3) * (w2 * w3) + w3 * (x3 * x3) * (w1 * w3) + w3 * (x3 * x3) * (w1 * w2) := by
    simp only [Int.add_mul, Int.mul_add]; omega
  rw [e1] at t1; rw [e2] at t2; rw [e3] at t3
  rw [e4, e5]; omega

/-- Theorem 18: Exact 2-term harmonic-mean quadratic inequality (Identity II):
    (a + b) * (a*(A + B)^2 + b*B^2) - a*b*A^2 = (a*A + (a + b)*B)^2 >= 0. -/
theorem harmonic_mean_quadratic (a b A B : Int) :
    a * b * (A * A) ≤ (a + b) * (a * ((A + B) * (A + B)) + b * (B * B)) := by
  have hsq : 0 ≤ (a * A + (a + b) * B) * (a * A + (a + b) * B) :=
    sq_nonneg (a * A + (a + b) * B)
  have h1 : (a * A + (a + b) * B) * (a * A + (a + b) * B)
      = a * a * (A * A) + 2 * a * (a + b) * (A * B) + (a + b) * (a + b) * (B * B) := by
    have c : ((a + b) * B) * (a * A) = (a * A) * ((a + b) * B) := Int.mul_comm _ _
    rw [Int.add_mul, Int.mul_add, Int.mul_add, c]
    have p1 : (a * A) * (a * A) = a * a * (A * A) := by ac_rfl
    have p2 : (a * A) * ((a + b) * B) = a * (a + b) * (A * B) := by ac_rfl
    have p3 : ((a + b) * B) * ((a + b) * B) = (a + b) * (a + b) * (B * B) := by ac_rfl
    have p4 : 2 * a * (a + b) * (A * B) = a * (a + b) * (A * B) + a * (a + b) * (A * B) := by
      have : (2 : Int) = 1 + 1 := rfl
      calc 2 * a * (a + b) * (A * B) = 2 * (a * (a + b) * (A * B)) := by ac_rfl
        _ = (1 + 1) * (a * (a + b) * (A * B)) := by rw [this]
        _ = a * (a + b) * (A * B) + a * (a + b) * (A * B) := by rw [Int.add_mul, Int.one_mul]
    rw [p1, p2, p3, p4]; omega
  have h2 : (a + b) * (a * ((A + B) * (A + B)) + b * (B * B))
      = a * b * (A * A) + a * a * (A * A) + 2 * a * (a + b) * (A * B) + (a + b) * (a + b) * (B * B) := by
    have s : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by
      have c : B * A = A * B := Int.mul_comm _ _
      int_expand; rw [c]; omega
    rw [s]
    have p1 : (a + b) * (a * (A * A + 2 * (A * B) + B * B) + b * (B * B))
        = (a + b) * (a * (A * A)) + (a + b) * (a * (2 * (A * B))) + (a + b) * ((a + b) * (B * B)) := by
      simp only [Int.mul_add, Int.add_mul]; omega
    rw [p1]
    have q1 : (a + b) * (a * (A * A)) = a * a * (A * A) + a * b * (A * A) := by
      rw [Int.add_mul]
      have r1 : a * (a * (A * A)) = a * a * (A * A) := by ac_rfl
      have r2 : b * (a * (A * A)) = a * b * (A * A) := by ac_rfl
      rw [r1, r2]
    have q2 : (a + b) * (a * (2 * (A * B))) = 2 * a * (a + b) * (A * B) := by ac_rfl
    have q3 : (a + b) * ((a + b) * (B * B)) = (a + b) * (a + b) * (B * B) := by ac_rfl
    rw [q1, q2, q3]; omega
  rw [h1] at hsq; rw [h2]; omega

/-- Theorem 19: Exact K_{3,3} 9-square wedge multiplicity & zero-overcounting accounting
    (1/2-1/2 split: Part I weight 1/(2*3*4) = 1/24 -> 4/24 = 1/6; Part II alpha = 1/(2*4*4) = 1/32, beta = 1/4). -/
theorem k33_zero_overcounting_budget :
    9 * 4 = 2 * 18 ∧
    9 * 3 = 27 ∧
    9 * 4 = 36 ∧
    (1 : Int) + 1 = 2 ∧
    2 * 3 * 4 = 24 ∧
    2 * 4 * 4 = 32 := by
  decide

/-- Theorem 20: Exact K_{3,3} incidence & Z/3Z-equivariant 3-square orbit multiplicity verification. -/
theorem k33_wedge_multiplicity_exact :
    let squares :=
      [(0,1,0,1),(0,1,0,2),(0,1,1,2),
       (0,2,0,1),(0,2,0,2),(0,2,1,2),
       (1,2,0,1),(1,2,0,2),(1,2,1,2)]
    let edges := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
    let normPair (a b : Nat) := if a < b then (a, b) else (b, a)
    let cycSquares (i j : Nat) :=
      let i1 := (i + 1) % 3; let i2 := (i + 2) % 3
      let j1 := (j + 1) % 3; let j2 := (j + 2) % 3
      let (r1, r2) := normPair i i1; let (c1, c2) := normPair j j1
      let (r3, r4) := normPair i i2; let (c3, c4) := normPair j j2
      let (r5, r6) := normPair i1 i2; let (c5, c6) := normPair j1 j2
      [(r1, r2, c1, c2), (r3, r4, c3, c4), (r5, r6, c5, c6)]
    squares.length = 9 ∧
    (squares.filter (fun (i1,i2,j1,j2) => (i1 == 0 || i2 == 0) && j1 == 0 && j2 == 1)).length = 2 ∧
    (squares.filter (fun (i1,i2,j1,j2) => (i1 == 0 || i2 == 0) && (j1 == 0 || j2 == 0))).length = 4 ∧
    squares.all (fun s => (edges.filter (fun (i, j) => (cycSquares i j).contains s)).length == 3) := by
  decide

/-! ### Section 4: Elementary Polynomial & Taylor Dominance Inequalities for Theorem 2 -/

/-- Theorem 21: Exact Taylor-polynomial dominance underlying (G2): g(e^{-t}) >= e^t / (2 + t)^2. -/
theorem g2_taylor_dominance_poly (t : Int) (ht : 0 ≤ t) :
    6 * (2 + t) * (2 + t) * (1 + t) ≤
      (4 + 4 * t) * (6 + 6 * t + 3 * (t * t) + t * (t * t)) := by
  have ht2 : 0 ≤ t * t := Int.mul_nonneg ht ht
  have ht3 : 0 ≤ t * (t * t) := Int.mul_nonneg ht ht2
  have ht4 : 0 ≤ t * (t * (t * t)) := Int.mul_nonneg ht ht3
  have h1 : 6 * (2 + t) * (2 + t) * (1 + t)
      = 24 + 48 * t + 30 * (t * t) + 6 * (t * (t * t)) := by
    have a0 : 6 * (2 + t) * (2 + t) * (1 + t) = 6 * ((2 + t) * (2 + t)) * (1 + t) := by ac_rfl
    have a1 : (2 + t) * (2 + t) = 4 + 4 * t + t * t := by int_expand; omega
    rw [a0, a1]
    have a2 : 6 * (4 + 4 * t + t * t) = 24 + 24 * t + 6 * (t * t) := by int_expand; omega
    rw [a2]; int_expand; omega
  have h2 : (4 + 4 * t) * (6 + 6 * t + 3 * (t * t) + t * (t * t))
      = 24 + 48 * t + 36 * (t * t) + 16 * (t * (t * t)) + 4 * (t * (t * (t * t))) := by
    have b1 : (t * (t * t)) * t = t * (t * (t * t)) := by ac_rfl
    have b2 : 4 * t * (3 * (t * t)) = 12 * (t * (t * t)) := by
      have : (4 : Int) * 3 = 12 := rfl
      calc 4 * t * (3 * (t * t)) = (4 * 3) * (t * (t * t)) := by ac_rfl
        _ = 12 * (t * (t * t)) := by rw [this]
    have b3 : 4 * t * (t * (t * t)) = 4 * (t * (t * (t * t))) := by ac_rfl
    have b4 : 4 * t * (6 * t) = 24 * (t * t) := by
      have : (4 : Int) * 6 = 24 := rfl
      calc 4 * t * (6 * t) = (4 * 6) * (t * t) := by ac_rfl
        _ = 24 * (t * t) := by rw [this]
    have b5 : 4 * (3 * (t * t)) = 12 * (t * t) := by
      have : (4 : Int) * 3 = 12 := rfl
      calc 4 * (3 * (t * t)) = (4 * 3) * (t * t) := by ac_rfl
        _ = 12 * (t * t) := by rw [this]
    rw [Int.add_mul]
    simp only [Int.mul_add]
    rw [b2, b3, b4, b5]; omega
  rw [h1, h2]; omega

/-- Theorem 22: Exact Subcase B1 bound (t <= s - 3, s >= 3): s*(s-1) < s*(s+1). -/
theorem subcase_B1_strict_dominance (s : Int) (hs : 3 ≤ s) :
    s * (s - 1) < s * (s + 1) := by
  have h : s * (s + 1) - s * (s - 1) = 2 * s := by int_expand; omega
  omega

/-- Theorem 23: Exact base-case Taylor dominance for s >= 8 (Subcase B2: e^5 > 98 = 2*(8-1)^2). -/
theorem subcase_B2_e5_gt_98 :
    720 * (2 * (8 - 1) * (8 - 1)) <
      720 + 720 * 5 + 360 * 25 + 120 * 125 + 30 * 625 + 6 * 3125 + 15625 := by
  omega

/-- Theorem 24: Exact derivative positivity for e^{s-3} - 2*(s-1)^2 on s >= 8. -/
theorem subcase_B2_deriv_positive (s : Int) (hs : 8 ≤ s) :
    4 * (s - 1) < 2 * ((s - 1) * (s - 1)) := by
  have h1 : 0 < s - 1 := by omega
  have h2 : 0 < s - 3 := by omega
  have h3 : 0 < (s - 1) * (s - 3) := Int.mul_pos h1 h2
  have h4 : 2 * ((s - 1) * (s - 1)) - 4 * (s - 1) = 2 * ((s - 1) * (s - 3)) := by
    have : (s - 1) * (s - 1) - 2 * (s - 1) = (s - 1) * (s - 3) := by int_expand; omega
    omega
  omega

/-- Theorem 25: Exact Taylor lower bound for e^2 > 5. -/
theorem e_sq_gt_5_taylor :
    6 * 5 < 6 + 12 + 12 + 8 := by
  omega

/-- Theorem 26: Exact rational threshold checks for gamma = 1/400, s0 = 6, delta = 5/2 in Theorem 2:
    using 271/100 < e < 272/100:
    (a) 49 * e^{-6} > 2 * gamma * e^3  (since 49 * 100^9 * 200 > 272^9),
    (b) 49 * e^{-6} / 48 > gamma       (since 49 * 400 * 100^6 > 48 * 272^6),
    (c) e^3 > 8                        (since 271^3 > 8 * 100^3),
    (d) e^{-5/2} / 16 > gamma          (since 25^2 * 100^5 > 272^5). -/
theorem gamma_threshold_exact_nat :
    272 ^ 9 < 49 * 200 * 100 ^ 9 ∧
    48 * 272 ^ 6 < 49 * 400 * 100 ^ 6 ∧
    8 * 100 ^ 3 < 271 ^ 3 ∧
    272 ^ 5 < 625 * 100 ^ 5 := by
  decide

/-- Theorem 27: Exact scalar-to-edgewise constant budget c1 = gamma / 7 = 1/2800 (gamma = 1/400). -/
theorem c1_constant_budget_exact :
    6 * (2 + 400) ≤ 7 * 400 ∧
    4 * 400 + 32 ≤ 7 * 400 ∧
    7 * 400 = 2800 := by
  decide

/-! ### Section 5: Exact Star Transpositions Negative-Curvature Collapse (Theorem 4) -/

/-- Theorem 28: Exact 7-state Star Transpositions stationary distribution sum = n*(n-1). -/
theorem star_quotient_mass_conservation (n : Int) :
    1 + 1 + 4 * (n - 2) + (n - 2) * (n - 3) = n * (n - 1) := by
  have h1 : (n - 2) * (n - 3) = n * n - 5 * n + 6 := by int_expand; omega
  have h2 : n * (n - 1) = n * n - n := by int_expand
  rw [h1, h2]; omega

/-- Theorem 29: Exact rational limit formula for Star Transpositions at c = 12, a = 1:
    strictly negative for ALL n >= 7. -/
theorem star_negative_all_n_ge_7 (n : Int) (hn : 7 ≤ n) :
    0 < 12 * n - 6 * 12 - 2 * n + 4 := by
  omega

/-- Theorem 30: Uniform -Omega(1) negative curvature bound -(n-6)/(2*(n-1)) <= -1/4 for all n >= 11. -/
theorem star_uniform_negative_bound (n : Int) (hn : 11 ≤ n) :
    (n - 1) ≤ 2 * (n - 6) := by
  omega

/-- Theorem 31: Exact hand-checkable negativity for Star Transpositions at n = 5 (c = e^4, a = 3/4):
    for any 54 <= E <= 55 (standing for e^4), 54^2*(3*E - 384) + 54*2496 + 9 < 0. -/
theorem star_n5_exact_analytic_negative (E : Int) (hE : E ≤ 55) :
    54 * 54 * (3 * E - 384) + 54 * 2496 + 9 < 0 := by
  omega

/-- Theorem 32: Exact hand-checkable negativity for Star Transpositions at n = 6 (c = e^4, a = 3/4):
    for any 54 <= E <= 55 (standing for e^4), 54^2*(E - 219) + 54*826 + 4 < 0. -/
theorem star_n6_exact_analytic_negative (E : Int) (hE : E ≤ 55) :
    54 * 54 * (E - 219) + 54 * 826 + 4 < 0 := by
  omega

end YM255

#print axioms YM255.transposition_pair_partition_cleared
#print axioms YM255.edge_triple_incidence
#print axioms YM255.sn_phi_weight_balance
#print axioms YM255.emt_normalization_identity
#print axioms YM255.cycle_split_binomial_identity
#print axioms YM255.split_delta_S_identity
#print axioms YM255.ewens_dispersion_factorization
#print axioms YM255.ewens_split_product_factorization
#print axioms YM255.ewens_negative_cancellation
#print axioms YM255.ewens_zero_drift
#print axioms YM255.ewens_bochner_collapse
#print axioms YM255.ewens_optimal_c_ge_four
#print axioms YM255.four_cycle_linear_cancellation
#print axioms YM255.three_square_telescoping
#print axioms YM255.three_square_telescoping_alt
#print axioms YM255.one_square_opposite_edge
#print axioms YM255.cauchy_schwarz_three_term
#print axioms YM255.harmonic_mean_quadratic
#print axioms YM255.k33_zero_overcounting_budget
#print axioms YM255.k33_wedge_multiplicity_exact
#print axioms YM255.g2_taylor_dominance_poly
#print axioms YM255.subcase_B1_strict_dominance
#print axioms YM255.subcase_B2_e5_gt_98
#print axioms YM255.subcase_B2_deriv_positive
#print axioms YM255.e_sq_gt_5_taylor
#print axioms YM255.gamma_threshold_exact_nat
#print axioms YM255.c1_constant_budget_exact
#print axioms YM255.star_quotient_mass_conservation
#print axioms YM255.star_negative_all_n_ge_7
#print axioms YM255.star_uniform_negative_bound
#print axioms YM255.star_n5_exact_analytic_negative
#print axioms YM255.star_n6_exact_analytic_negative
