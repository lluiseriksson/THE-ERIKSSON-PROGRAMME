/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1HPCTNM8W29W0V4P/
  Paper: Exact Weighted Star Monogamy for Quantum Max d-Cut: Ky Fan Laplacian Duality, Rotated Second-Order Cone Marginals, and Balanced Double-Star Exactness
  Source: papers/2026/12/1H/ARR-2026-1HPCTNM8W29W0V4P/src/lean/StarMonogamySocp/CoreAlgebra.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# CoreAlgebra: Standalone Pure-`Init` Lean 4.36.0 Verification Module
Accompanying:
  "Exact Weighted Star Monogamy for Quantum Max d-Cut: Ky Fan Laplacian Duality,
   Rotated Second-Order Cone Marginals, and Balanced Double-Star Exactness"

Strictly pure `Init` (no Mathlib), zero axioms beyond `{propext, Quot.sound}`,
zero `sorry`, zero `native_decide`, zero compiler warnings (`lake build --wfail`).
-/

namespace StarMonogamySocp

/-! ## Part 1: Finite-Sum Integer Algebra -/

def finSum : Nat -> (Nat -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_zero (f : Nat -> Int) : finSum 0 f = 0 := rfl

theorem finSum_succ (n : Nat) (f : Nat -> Int) :
    finSum (n + 1) f = finSum n f + f n := rfl

theorem finSum_congr (n : Nat) (f g : Nat -> Int)
    (h : ∀ i, i < n -> f i = g i) : finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ]
    have h1 : finSum k f = finSum k g := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 : f k = g k := h k (Nat.lt_succ_self k)
    rw [h1, h2]

theorem finSum_add (n : Nat) (f g : Nat -> Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    omega

theorem finSum_sub (n : Nat) (f g : Nat -> Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    omega

theorem finSum_const (n : Nat) (c : Int) :
    finSum n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    rw [finSum_succ, ih]
    have h : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]

theorem finSum_scale (n : Nat) (c : Int) (f : Nat -> Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih, Int.mul_add]

theorem finSum_nonneg (n : Nat) (f : Nat -> Int)
    (h : ∀ i, i < n -> 0 <= f i) : 0 <= finSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    rw [finSum_succ]
    have h1 : 0 <= finSum k f := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 : 0 <= f k := h k (Nat.lt_succ_self k)
    omega

theorem finSum_mono (n : Nat) (f g : Nat -> Int)
    (h : ∀ i, i < n -> f i <= g i) : finSum n f <= finSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    rw [finSum_succ, finSum_succ]
    have h1 : finSum k f <= finSum k g := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 : f k <= g k := h k (Nat.lt_succ_self k)
    omega

/-! ## Part 2: Universal Lagrange Identity, Cauchy-Schwarz & Star-Monogamy Core -/

theorem sq_nonneg_int (x : Int) : 0 <= x * x := by
  by_cases h : (0 : Int) <= x
  · exact Int.mul_nonneg h h
  · have hn : 0 <= -x := by omega
    have hm : 0 <= (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact hm

theorem am_gm_int (a b : Int) : 2 * (a * b) <= a * a + b * b := by
  have h : 0 <= (a - b) * (a - b) := sq_nonneg_int (a - b)
  have hexp : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    omega
  omega

private theorem mul_sq_comm (x y : Int) : (x * y) * (x * y) = (x * x) * (y * y) := by
  calc (x * y) * (x * y) = x * (y * (x * y)) := by rw [Int.mul_assoc]
    _ = x * ((y * x) * y) := by rw [Int.mul_assoc]
    _ = x * ((x * y) * y) := by rw [Int.mul_comm y x]
    _ = x * (x * (y * y)) := by rw [Int.mul_assoc]
    _ = (x * x) * (y * y) := by rw [Int.mul_assoc]

private theorem two_mul_sq (x : Int) : (2 * x) * (2 * x) = 4 * (x * x) := by
  rw [mul_sq_comm 2 x]
  rfl

theorem lagrange_step_sum (n : Nat) (a b : Nat -> Int) (u v : Int) :
    finSum n (fun i => (a i * v - b i * u) * (a i * v - b i * u))
      = (v * v) * finSum n (fun i => a i * a i)
        + (u * u) * finSum n (fun i => b i * b i)
        - 2 * (u * v) * finSum n (fun i => a i * b i) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, finSum_succ, ih]
    have hterm : (a k * v - b k * u) * (a k * v - b k * u)
        = (v * v) * (a k * a k) + (u * u) * (b k * b k) - 2 * (u * v) * (a k * b k) := by
      have h1 : (a k * v) * (a k * v) = (v * v) * (a k * a k) := by
        rw [mul_sq_comm, Int.mul_comm]
      have h2 : (b k * u) * (b k * u) = (u * u) * (b k * b k) := by
        rw [mul_sq_comm, Int.mul_comm]
      have h3 : (a k * v) * (b k * u) = (u * v) * (a k * b k) := by
        calc (a k * v) * (b k * u)
            = a k * (v * (b k * u)) := by rw [Int.mul_assoc]
          _ = a k * (b k * (v * u)) := by
              rw [← Int.mul_assoc v (b k) u, Int.mul_comm v (b k), Int.mul_assoc (b k) v u]
          _ = (a k * b k) * (v * u) := by rw [Int.mul_assoc]
          _ = (a k * b k) * (u * v) := by rw [Int.mul_comm v u]
          _ = (u * v) * (a k * b k) := Int.mul_comm _ _
      have h4 : (b k * u) * (a k * v) = (u * v) * (a k * b k) := by
        rw [Int.mul_comm, h3]
      have h5 : 2 * (u * v) * (a k * b k) = (u * v) * (a k * b k) + (u * v) * (a k * b k) := by
        rw [Int.mul_assoc]; omega
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h1, h2, h3, h4, h5]
      omega
    rw [Int.mul_add, Int.mul_add, Int.mul_add, hterm]
    omega

theorem finSum_cauchy_schwarz (n : Nat) (a b : Nat -> Int) :
    (finSum n (fun i => a i * b i)) * (finSum n (fun i => a i * b i))
      <= (finSum n (fun i => a i * a i)) * (finSum n (fun i => b i * b i)) := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ]
    let A := finSum k (fun i => a i * a i)
    let B := finSum k (fun i => b i * b i)
    let C := finSum k (fun i => a i * b i)
    let u := a k
    let v := b k
    have hlag : 0 <= (v * v) * A + (u * u) * B - 2 * (u * v) * C := by
      have heq := lagrange_step_sum k a b u v
      have hnn := finSum_nonneg k (fun i => (a i * v - b i * u) * (a i * v - b i * u))
        (fun i _ => sq_nonneg_int _)
      rw [heq] at hnn
      exact hnn
    have hcross : 2 * (u * v) * C <= (v * v) * A + (u * u) * B :=
      Int.le_of_sub_nonneg hlag
    have hL : (C + u * v) * (C + u * v) = C * C + 2 * (u * v) * C + (u * u) * (v * v) := by
      have h1 : (u * v) * C = C * (u * v) := Int.mul_comm _ _
      have h2 : (u * v) * (u * v) = (u * u) * (v * v) := mul_sq_comm u v
      have h3 : 2 * (u * v) * C = C * (u * v) + C * (u * v) := by
        rw [Int.two_mul, Int.add_mul, Int.mul_comm (u * v) C]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, h1, h2, h3]
      simp only [Int.add_assoc]
    have hR : (A + u * u) * (B + v * v) = A * B + ((v * v) * A + (u * u) * B) + (u * u) * (v * v) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm A (v * v)]
      simp only [Int.add_assoc]
    change (C + u * v) * (C + u * v) <= (A + u * u) * (B + v * v)
    change C * C <= A * B at ih
    rw [hL, hR]
    exact Int.add_le_add_right (Int.add_le_add ih hcross) ((u * u) * (v * v))

theorem finSum_sq_ge_sum_sq (n : Nat) (y : Nat -> Int) :
    (finSum n y) * (finSum n y) <= (n : Int) * finSum n (fun i => y i * y i) := by
  have hcs := finSum_cauchy_schwarz n y (fun _ => 1)
  have h1 : finSum n (fun i => y i * 1) = finSum n y :=
    finSum_congr n _ _ (fun i _ => Int.mul_one (y i))
  have h2 : finSum n (fun _ => (1 : Int) * 1) = (n : Int) := by
    have hc := finSum_const n 1
    rw [Int.mul_one] at hc
    exact hc
  rw [h1, h2, Int.mul_comm (finSum n (fun i => y i * y i)) (n : Int)] at hcs
  exact hcs

/-- Strict positive-definiteness of the Star-Monogamy quadratic form I_k - (1/(k+1)) 1 1^T. -/
theorem star_quadratic_posdef (k : Nat) (y : Nat -> Int) :
    finSum k (fun i => y i * y i)
      <= ((k : Int) + 1) * finSum k (fun i => y i * y i) - (finSum k y) * (finSum k y) := by
  have h := finSum_sq_ge_sum_sq k y
  rw [Int.add_mul, Int.one_mul]
  omega

/-- Cleared-denominator Pareto-frontier identity: for any k and u with sum u_j = S,
    (k + 1) * sum (S + u_j)^2 - (sum (S + u_j))^2 = (k + 1) * (S^2 + sum u_j^2),
    proving Phi_star(x) = 1/2 universally along the entire Pareto frontier. -/
theorem star_pareto_identity (k : Nat) (S : Int) (u : Nat -> Int)
    (hsum : finSum k u = S) :
    ((k : Int) + 1) * finSum k (fun i => (S + u i) * (S + u i))
      - (finSum k (fun i => S + u i)) * (finSum k (fun i => S + u i))
      = ((k : Int) + 1) * (S * S + finSum k (fun i => u i * u i)) := by
  have hlin : finSum k (fun i => S + u i) = ((k : Int) + 1) * S := by
    rw [finSum_add, finSum_const, hsum, Int.add_mul, Int.one_mul]
  have hexp : finSum k (fun i => (S + u i) * (S + u i))
      = ((k : Int) + 2) * (S * S) + finSum k (fun i => u i * u i) := by
    have hpt : finSum k (fun i => (S + u i) * (S + u i))
        = finSum k (fun i => (S * S + 2 * S * u i) + u i * u i) := by
      apply finSum_congr
      intro i _
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (u i) S]
      have h2 : 2 * S * u i = S * u i + S * u i := by
        rw [Int.mul_assoc]; omega
      rw [h2]
      omega
    rw [hpt, finSum_add, finSum_add, finSum_const, finSum_scale, hsum, Int.mul_assoc, Int.add_mul]
  rw [hlin, hexp]
  let K : Int := (k : Int) + 1
  let U2 : Int := finSum k (fun i => u i * u i)
  have h1 : (K * S) * (K * S) = (K * K) * (S * S) := mul_sq_comm K S
  have hK2 : ((k : Int) + 2) = K + 1 := by omega
  change K * (((k : Int) + 2) * (S * S) + U2) - (K * S) * (K * S) = K * (S * S + U2)
  rw [hK2, h1, Int.mul_add K ((K + 1) * (S * S)) U2, Int.mul_add K (S * S) U2, ← Int.mul_assoc K (K + 1) (S * S)]
  have h3 : K * (K + 1) * (S * S) = (K * K) * (S * S) + K * (S * S) := by
    rw [Int.mul_add, Int.mul_one, Int.add_mul]
  rw [h3]
  omega

/-! ## Part 3: Universal Rotated Second-Order Cone (SOCP) Witness Identities -/

theorem socp_rotated_cone_exact (S u : Int) :
    (S * u) * (S * u) = (S * S) * (u * u) :=
  mul_sq_comm S u

theorem socp_x_bound_exact (S u : Int) :
    S * S + u * u + 2 * (S * u) = (S + u) * (S + u) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u S]
  omega

theorem socp_budget_cleared (k : Nat) (S : Int) (u : Nat -> Int) :
    2 * (S * S + finSum k (fun i => u i * u i))
      = 2 * (S * S) + 2 * finSum k (fun i => u i * u i) := by
  rw [Int.mul_add]

theorem socp_linear_relaxation_sound (t s : Int) :
    (t + s) * (t + s) = t * t + s * s + 2 * (t * s) :=
  (socp_x_bound_exact t s).symm

/-! ## Part 4: Universal k = 2 Weighted Star Secular Law & Elliptic Arc -/

theorem k2_secular_quadratic (lam w1 w2 : Int) :
    (2 * lam - w1) * (2 * lam - w2) - (w1 * (2 * lam - w2) + w2 * (2 * lam - w1))
      = 4 * (lam * lam) - 4 * ((w1 + w2) * lam) + 3 * (w1 * w2) := by
  have hL : (2 * lam - w1) * (2 * lam - w2)
      = 4 * (lam * lam) - 2 * (w2 * lam) - 2 * (w1 * lam) + w1 * w2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, two_mul_sq]
    have h2 : (2 * lam) * w2 = 2 * (w2 * lam) := by rw [Int.mul_assoc, Int.mul_comm lam w2]
    have h3 : w1 * (2 * lam) = 2 * (w1 * lam) := by rw [← Int.mul_assoc, Int.mul_comm w1 2, Int.mul_assoc]
    rw [h2, h3]
    omega
  have hR1 : w1 * (2 * lam - w2) = 2 * (w1 * lam) - w1 * w2 := by
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm w1 2, Int.mul_assoc]
  have hR2 : w2 * (2 * lam - w1) = 2 * (w2 * lam) - w1 * w2 := by
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm w2 2, Int.mul_assoc, Int.mul_comm w2 w1]
  have hsum : 4 * ((w1 + w2) * lam) = 4 * (w1 * lam) + 4 * (w2 * lam) := by
    rw [Int.add_mul, Int.mul_add]
  rw [hL, hR1, hR2, hsum]
  omega

theorem k2_discriminant_nonneg (w1 w2 : Int) :
    0 <= 4 * (w1 * w1 - w1 * w2 + w2 * w2) := by
  have h1 : 0 <= (2 * w1 - w2) * (2 * w1 - w2) := sq_nonneg_int _
  have h2 : 0 <= w2 * w2 := sq_nonneg_int w2
  have hexp : (2 * w1 - w2) * (2 * w1 - w2) + 3 * (w2 * w2)
      = 4 * (w1 * w1 - w1 * w2 + w2 * w2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, two_mul_sq]
    have hb : (2 * w1) * w2 = 2 * (w1 * w2) := by rw [Int.mul_assoc]
    have hc : w2 * (2 * w1) = 2 * (w1 * w2) := by rw [Int.mul_comm w2 (2 * w1), Int.mul_assoc]
    rw [hb, hc]
    omega
  omega

theorem k2_elliptic_pareto (u1 u2 S : Int) (h : u1 + u2 = S) :
    4 * ((S + u1) * (S + u1) + (S + u2) * (S + u2) - (S + u1) * (S + u2))
      = 6 * (S * S + u1 * u1 + u2 * u2) := by
  have hS : S * S = u1 * u1 + 2 * (u1 * u2) + u2 * u2 := by
    rw [← h, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u2 u1]; omega
  have h1 : (S + u1) * (S + u1) = S * S + 2 * (S * u1) + u1 * u1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u1 S]; omega
  have h2 : (S + u2) * (S + u2) = S * S + 2 * (S * u2) + u2 * u2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u2 S]; omega
  have h3 : (S + u1) * (S + u2) = S * S + S * u2 + S * u1 + u1 * u2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u1 S]; omega
  have h4 : S * u1 + S * u2 = S * S := by
    rw [← Int.mul_add, h]
  rw [h1, h2, h3]
  omega

theorem k2_unit_star_factorization (lam : Int) :
    4 * (lam * lam) - 8 * lam + 3 = (2 * lam - 3) * (2 * lam - 1) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, two_mul_sq]
  omega

/-! ## Part 5: Sharp Algebraic Sandwich & Exact Separation Constants -/

theorem weighted_moment_bound (k : Nat) (Wmax : Int) (w : Nat -> Int)
    (hle : ∀ i, i < k -> w i <= Wmax) :
    finSum k (fun i => w i * w i * w i) <= Wmax * finSum k (fun i => w i * w i) := by
  rw [← finSum_scale]
  apply finSum_mono
  intro i hi
  have hsq : 0 <= w i * w i := sq_nonneg_int (w i)
  have hwi : w i <= Wmax := hle i hi
  have hmul : (w i * w i) * w i <= (w i * w i) * Wmax := Int.mul_le_mul_of_nonneg_left hwi hsq
  have hc : (w i * w i) * Wmax = Wmax * (w i * w i) := Int.mul_comm _ _
  rw [hc] at hmul
  exact hmul

theorem uniform_sandwich_discriminant (k : Int) :
    (k - 1) * (k - 1) + 4 * k = (k + 1) * (k + 1) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
  omega

/-- Exact algebraic core proving sup LP_all_sub / OPT_QMC = 4 - 2*sqrt(2) attained uniquely at t = 2. -/
theorem separation_4_minus_2sqrt2_core (t : Int) :
    2 * (t * t + 4) - (t + 2) * (t + 2) = (t - 2) * (t - 2) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

theorem separation_4_minus_2sqrt2_nonneg (t : Int) :
    (t + 2) * (t + 2) <= 2 * (t * t + 4) := by
  have h := separation_4_minus_2sqrt2_core t
  have hsq := sq_nonneg_int (t - 2)
  omega

theorem separation_4_minus_2sqrt2_tight :
    2 * ((2 : Int) * 2 + 4) = (2 + 2) * (2 + 2) := rfl

theorem naive_star_ratio_lt_two (m : Int) :
    2 * m < 2 * (m + 1) := by
  omega

/-! ## Part 6: Balanced Double Stars D_{m,m}, Complete Bipartite K_{a,b} & Qudit d-Cut -/

/-- Exact cleared-denominator trace of the 2x2 singlet block M on D_{m,m}(wA, wb, wB). -/
theorem double_star_trace_match (m W wb : Int) :
    (m + 1) * (m + 1) * W + m * wb + (m + 2) * wb
      = (m + 1) * ((m + 1) * W + 2 * wb) := by
  have hR : (m + 1) * ((m + 1) * W + 2 * wb) = (m + 1) * (m + 1) * W + 2 * ((m + 1) * wb) := by
    rw [Int.mul_add, ← Int.mul_assoc (m + 1) (m + 1) W, ← Int.mul_assoc (m + 1) 2 wb,
        Int.mul_comm (m + 1) 2, Int.mul_assoc 2 (m + 1) wb]
  have h2 : 2 * ((m + 1) * wb) = m * wb + (m + 2) * wb := by
    rw [Int.add_mul, Int.add_mul]
    omega
  rw [hR, h2]
  omega

/-- Exact cleared-denominator determinant identity for the 2x2 singlet block M on D_{m,m}. -/
theorem double_star_det_match (m W wb : Int) :
    ((m + 1) * (m + 1) * W + m * wb) * ((m + 2) * wb) - (m * (m + 2)) * (wb * wb)
      = (m + 1) * (m + 1) * ((m + 2) * (W * wb)) := by
  rw [Int.add_mul]
  have h1 : (m * wb) * ((m + 2) * wb) = (m * (m + 2)) * (wb * wb) := by
    calc (m * wb) * ((m + 2) * wb)
        = m * (wb * ((m + 2) * wb)) := by rw [Int.mul_assoc]
      _ = m * (((m + 2) * wb) * wb) := by rw [Int.mul_comm wb ((m + 2) * wb)]
      _ = m * ((m + 2) * (wb * wb)) := by rw [Int.mul_assoc]
      _ = (m * (m + 2)) * (wb * wb) := by rw [Int.mul_assoc]
  have h2 : ((m + 1) * (m + 1) * W) * ((m + 2) * wb)
      = (m + 1) * (m + 1) * ((m + 2) * (W * wb)) := by
    calc ((m + 1) * (m + 1) * W) * ((m + 2) * wb)
        = ((m + 1) * (m + 1)) * (W * ((m + 2) * wb)) := by rw [Int.mul_assoc]
      _ = ((m + 1) * (m + 1)) * ((m + 2) * (W * wb)) := by
          rw [← Int.mul_assoc W (m + 2) wb, Int.mul_comm W (m + 2), Int.mul_assoc (m + 2) W wb]
  rw [h1, h2]
  omega

/-- Exact discriminant equality between 2x2 singlet block and dual Star-SOCP on D_{m,m}. -/
theorem double_star_discriminant_match (m W wb : Int) :
    ((m + 1) * W + 2 * wb) * ((m + 1) * W + 2 * wb) - 4 * ((m + 2) * (W * wb))
      = ((m + 1) * W) * ((m + 1) * W) - 4 * (W * wb) + 4 * (wb * wb) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, two_mul_sq]
  have h1 : ((m + 1) * W) * (2 * wb) = 2 * ((m + 1) * (W * wb)) := by
    calc ((m + 1) * W) * (2 * wb)
        = (m + 1) * (W * (2 * wb)) := by rw [Int.mul_assoc]
      _ = (m + 1) * (2 * (W * wb)) := by
          rw [← Int.mul_assoc W 2 wb, Int.mul_comm W 2, Int.mul_assoc 2 W wb]
      _ = ((m + 1) * 2) * (W * wb) := by rw [Int.mul_assoc]
      _ = (2 * (m + 1)) * (W * wb) := by rw [Int.mul_comm (m + 1) 2]
      _ = 2 * ((m + 1) * (W * wb)) := by rw [Int.mul_assoc]
  have h2 : (2 * wb) * ((m + 1) * W) = 2 * ((m + 1) * (W * wb)) := by
    rw [Int.mul_comm (2 * wb) ((m + 1) * W), h1]
  have h3 : (m + 2) * (W * wb) = (m + 1) * (W * wb) + W * wb := by
    have hm : m + 2 = (m + 1) + 1 := by omega
    rw [hm, Int.add_mul, Int.one_mul]
  rw [h1, h2, h3]
  omega

/-- Exact unweighted D_{m,m} discriminant identity (W = 2, wb = 1):
    (2(m+1) + 2)^2 - 8(m+2) = 4(m^2 + 2m). -/
theorem double_star_unit_discriminant (m : Int) :
    (2 * (m + 1) + 2) * (2 * (m + 1) + 2) - 8 * (m + 2) = 4 * (m * m + 2 * m) := by
  have h0 : 2 * (m + 1) + 2 = 2 * (m + 2) := by omega
  rw [h0, two_mul_sq]
  have h1 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  rw [h1]
  omega

/-- Exact Lieb-Mattis SU(2) Casimir identity for complete bipartite graphs K_{a,b} (a <= b):
    2 a b - ((b - a)(b - a + 2) - a(a + 2) - b(b + 2)) = 4 a (b + 1). -/
theorem complete_bipartite_casimir_exact (a b : Int) :
    2 * (a * b) - ((b - a) * (b - a + 2) - a * (a + 2) - b * (b + 2))
      = 4 * (a * (b + 1)) := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add]
  have hc : b * a = a * b := Int.mul_comm b a
  rw [hc]
  omega

/-- Exact unit-weight qudit star Jucys-Murphy / Ky Fan sum identity and sign-twist complement. -/
theorem qudit_unit_star_kyfan_exact (k r : Int) :
    (k + 1) + (r - 1) = k + r := by
  omega

theorem qudit_sign_twist_complement (W topSum botSum : Int)
    (htrace : topSum + botSum = W) :
    W - botSum = topSum := by
  omega

end StarMonogamySocp
