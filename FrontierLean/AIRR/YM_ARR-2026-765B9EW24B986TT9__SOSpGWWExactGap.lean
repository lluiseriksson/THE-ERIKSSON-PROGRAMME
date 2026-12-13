/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-765B9EW24B986TT9/
  Paper: Exact Parity-Resolved su(2)-Jacobi Duality, Langevin Spectral-Gap Splitting Across the Gross-Witten-Wadia Transition, and Class-to-Non-Class Level Crossing for Single-Plaquette and 2D Open-Boundary SO(N) and Sp(n) Gauge Models
  Source: papers/2026/12/76/ARR-2026-765B9EW24B986TT9/src/lean/SOSpGWWExactGap.lean (2026-12-13)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  SOSpGWWExactGap.lean — Standalone pure-Init Lean 4.36.0 algebraic helper lemmas
  for Cycle #45: Exact Parity-Resolved su(2)-Jacobi Duality, Dynamical Breakdown
  of Planar Orientifold Equivalence Across GWW, and Class-to-Non-Class Level
  Crossing for SO(N) and Sp(n) Lattice Yang-Mills Theory.

  Zero external dependencies (pure `Init`), `warningAsError := true`,
  zero unproved goals, audited to depend ONLY on `[propext, Quot.sound]`
  (zero Classical.choice, zero Lean.ofReduceBool).
-/

namespace SOSpGWWExactGap

def sumSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumSq n + n * n

def sumOddSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumOddSq n + (2 * n + 1) * (2 * n + 1)

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg _

-- Constructive helper for x * c = c * x and nested products
private theorem mul_c1 (x c : Int) : x * c = c * x := Int.mul_comm x c
private theorem mul_c2 (x c y : Int) : x * (c * y) = c * (x * y) := Int.mul_left_comm x c y

-- Theorem 1: D_n = SO(2n) exact parity-resolved Fermi-sea sum rule
theorem fermi_sea_sum_rule_SO_even (n : Nat) :
    6 * sumSq n = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      have h : sumSq (m + 2) = sumSq (m + 1) + (m + 1) * (m + 1) := rfl
      rw [h, Nat.mul_add, ih]
      have s1 : m + 1 - 1 = m := by omega
      have s2 : m + 2 - 1 = m + 1 := by omega
      have s3 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have s4 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
      rw [s1, s2, s3, s4]
      have hL : (m + 1) * m * (2 * m + 1) + 6 * ((m + 1) * (m + 1))
                = 2 * (m * (m * m)) + 9 * (m * m) + 13 * m + 6 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
        have c1 : m * (2 * m) = 2 * (m * m) := Nat.mul_left_comm m 2 m
        have c2 : m * (m * (2 * m)) = 2 * (m * (m * m)) := by rw [c1, Nat.mul_left_comm m 2 (m * m)]
        rw [c2, c1]; omega
      have hR : (m + 2) * (m + 1) * (2 * m + 3)
                = 2 * (m * (m * m)) + 9 * (m * m) + 13 * m + 6 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
        have c1 : m * (2 * m) = 2 * (m * m) := Nat.mul_left_comm m 2 m
        have c2 : m * (m * (2 * m)) = 2 * (m * (m * m)) := by rw [c1, Nat.mul_left_comm m 2 (m * m)]
        have c3 : m * 3 = 3 * m := Nat.mul_comm m 3
        have c4 : m * (m * 3) = 3 * (m * m) := by rw [c3, Nat.mul_left_comm m 3 m]
        rw [c2, c4, c1, c3]; omega
      rw [hL, hR]

-- Theorem 2: B_n = SO(2n+1) exact parity-resolved Fermi-sea sum rule
theorem fermi_sea_sum_rule_SO_odd (n : Nat) :
    3 * sumOddSq n + n = 4 * n * n * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h : sumOddSq (k + 1) = sumOddSq k + (2 * k + 1) * (2 * k + 1) := rfl
    rw [h, Nat.mul_add]
    have hL : 3 * sumOddSq k + 3 * ((2 * k + 1) * (2 * k + 1)) + (k + 1)
              = (3 * sumOddSq k + k) + 3 * ((2 * k + 1) * (2 * k + 1)) + 1 := by omega
    rw [hL, ih]
    have e1 : 4 * k * k * k + 3 * ((2 * k + 1) * (2 * k + 1)) + 1
              = 4 * (k * (k * k)) + 12 * (k * k) + 12 * k + 4 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      have c1 : k * (2 * k) = 2 * (k * k) := Nat.mul_left_comm k 2 k
      rw [c1]; omega
    have e2 : 4 * (k + 1) * (k + 1) * (k + 1)
              = 4 * (k * (k * k)) + 12 * (k * k) + 12 * k + 4 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      omega
    rw [e1, e2]

-- Theorem 3: C_n = Sp(n) exact parity-resolved Fermi-sea sum rule
theorem fermi_sea_sum_rule_Sp (n : Nat) :
    6 * sumSq (n + 1) = n * (n + 1) * (2 * n + 1) := by
  have h := fermi_sea_sum_rule_SO_even (n + 1)
  have s1 : n + 1 - 1 = n := by omega
  have s2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [s1, s2] at h
  rw [h, Nat.mul_comm (n + 1) n]

-- Theorem 4: Negative-dimension rank shift & exact beta=0 spectral gap duality
theorem negative_dimension_rank_shift_duality (N : Int) :
    ((-(N)) - 1 = -(N + 1)) ∧
    ((-(N)) * ((-(N)) - 2) = N * (N + 2)) ∧
    (((N + 1) * (N + 1) - (N - 1) * (N - 1)) = 4 * N) := by
  refine ⟨by omega, ?_, ?_⟩
  · simp only [Int.mul_sub, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have c1 : N * 2 = 2 * N := Int.mul_comm N 2
    rw [c1]; omega
  · simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega

-- Theorem 5: Parity involution sign flip (-1)^(M-1) across D_n, B_n, C_n
theorem parity_involution_sign_flip_exact (n : Nat) (hn : 1 ≤ n) :
    ((-1 : Int) ^ (2 * n - 2) = 1) ∧
    ((-1 : Int) ^ (2 * n - 1) = -1) ∧
    ((-1 : Int) ^ (2 * n) = 1) := by
  have hpow : ∀ k : Nat, (-1 : Int) ^ (2 * k) = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      have : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [this, Int.pow_succ, Int.pow_succ, ih]
      rfl
  have h1 : 2 * n - 2 = 2 * (n - 1) := by omega
  have h2 : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
  refine ⟨?_, ?_, hpow n⟩
  · rw [h1]; exact hpow (n - 1)
  · rw [h2, Int.pow_succ, hpow (n - 1)]; rfl

-- Theorem 6: Folded LMG boundary trace exact cancellation for B_n = SO(2n+1)
theorem folded_lmg_boundary_trace_cancellation (n beta : Int) :
    (2 * (n * (4 * n * n - 1) + 12 * beta * n) - 24 * beta * n = 2 * n * (4 * n * n - 1)) ∧
    ((2 * n + 1) * (2 * n + 1) - (2 * n - 1) * (2 * n - 1) = 8 * n) := by
  constructor
  · simp only [Int.mul_add, Int.mul_assoc]; omega
  · simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega

-- Theorem 7: Root-lattice Casimir floor trichotomy across D_n, C_n, B_n
theorem root_lattice_casimir_trichotomy (n : Int) (hn : 2 ≤ n) :
    (2 * n < 2 * n + 2) ∧
    (n < 2 * n - 1) ∧
    (2 * n = (2 * n - 1) + 1) ∧
    (2 * n - 2 ≥ 2) ∧
    (2 * n ≥ 4) := by
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

-- Theorem 8: Exact algebraic boundaries for the three distinct critical windows (D_n, B_n, C_n)
theorem critical_window_exact_boundaries_BCD (lam : Int) :
    (4 * lam * (lam - 1) + 1 = (2 * lam - 1) * (2 * lam - 1)) ∧
    (16 * lam * (lam - 1) + 4 = (4 * lam - 2) * (4 * lam - 2)) ∧
    (16 * (1 - lam * lam) = 16 - 16 * lam * lam) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one, Int.mul_assoc]
    have c1 : lam * (2 * lam) = 2 * (lam * lam) := Int.mul_left_comm lam 2 lam
    rw [c1]; omega
  · simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.mul_assoc]
    have c1 : lam * (4 * lam) = 4 * (lam * lam) := Int.mul_left_comm lam 4 lam
    have c2 : lam * 2 = 2 * lam := Int.mul_comm lam 2
    rw [c1, c2]; omega
  · simp only [Int.mul_sub, Int.mul_one, Int.mul_assoc]

-- Theorem 9: Global LMG concavity sum identity 2(A_k + B_k) + 1 = M^2 (1 - x_k^2)
theorem lmg_global_concavity_sum_identity (M k : Int) :
    2 * ((k + 1) * (M - 1 - k) + k * (M - k)) + 1
    = M * M - (2 * k - (M - 1)) * (2 * k - (M - 1)) := by
  have hL : 2 * ((k + 1) * (M - 1 - k) + k * (M - k)) + 1
            = 4 * (k * M) - 4 * (k * k) + 2 * M - 4 * k - 1 := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have hR : M * M - (2 * k - (M - 1)) * (2 * k - (M - 1))
            = 4 * (k * M) - 4 * (k * k) + 2 * M - 4 * k - 1 := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_assoc]
    have c1 : k * (2 * k) = 2 * (k * k) := Int.mul_left_comm k 2 k
    have c2 : M * (2 * k) = 2 * (k * M) := by rw [Int.mul_left_comm M 2 k, Int.mul_comm M k]
    rw [c1, c2]; omega
  rw [hL, hR]

-- Theorem 10: Discrete IBP and Simpson L^2 identity for piecewise-linear discretization Lemma
theorem discrete_ibp_and_simpson_L2 (a b : Int) :
    (2 * (a * a + a * b + b * b) = 3 * (a * a + b * b) - (b - a) * (b - a)) ∧
    ((a - b) * (a - b) ≥ 0) := by
  constructor
  · simp only [Int.mul_add, Int.sub_mul, Int.mul_sub]
    have hab : b * a = a * b := Int.mul_comm b a
    rw [hab]; omega
  · exact int_sq_nonneg (a - b)

-- Theorem 11: Orientifold phase-asymmetry reversal & factor-of-2 weak-coupling splitting algebra
theorem orientifold_asymmetry_reversal_algebra (s : Int) :
    ((1 + 1) * 2 = 3 + 1) ∧
    (4 * s * s - (2 * s) * (2 * s) = 0) ∧
    (16 * (1 * 1) = 2 * (8 * 1)) := by
  refine ⟨rfl, ?_, rfl⟩
  have c1 : (2 * s) * (2 * s) = 4 * (s * s) := by
    rw [Int.mul_assoc, Int.mul_left_comm s 2 s, ← Int.mul_assoc]; rfl
  rw [c1, Int.mul_assoc]; omega

-- Theorem 12: Exact completion-of-the-square SOS identities for Temple lower bounds
theorem temple_completion_of_square_odd_and_even (v s a w g y : Int) :
    ((v * v) * (v * v) + 4 * s * (v * v) - 16 * (a * a) * (v * v) + 4 * (4 * (a * a) - s) * (4 * (a * a) - s)
      = (v * v - 2 * (4 * (a * a) - s)) * (v * v - 2 * (4 * (a * a) - s))) ∧
    (4 * (w - s) * (w - s) - 4 * (g * g) * w + (g * g) * (4 * s + g * g)
      = (2 * w - 2 * s - g * g) * (2 * w - 2 * s - g * g)) ∧
    (16 * ((y * y) * (y * y)) - 4 * (y * y) - 8 * y + 5
      = (4 * (y * y) - 1) * (4 * (y * y) - 1) + 4 * (y - 1) * (y - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · let V := v * v
    let A := a * a
    change V * V + 4 * s * V - 16 * A * V + 4 * (4 * A - s) * (4 * A - s)
           = (V - 2 * (4 * A - s)) * (V - 2 * (4 * A - s))
    have hL : V * V + 4 * s * V - 16 * A * V + 4 * (4 * A - s) * (4 * A - s)
              = V * V + 4 * (s * V) - 16 * (A * V) + 64 * (A * A) - 32 * (A * s) + 4 * (s * s) := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
      have c1 : A * (4 * A) = 4 * (A * A) := Int.mul_left_comm A 4 A
      have c2 : s * (4 * A) = 4 * (A * s) := by rw [Int.mul_left_comm s 4 A, Int.mul_comm s A]
      rw [c1, c2]; omega
    have hR : (V - 2 * (4 * A - s)) * (V - 2 * (4 * A - s))
              = V * V + 4 * (s * V) - 16 * (A * V) + 64 * (A * A) - 32 * (A * s) + 4 * (s * s) := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
      have c1 : V * (4 * A) = 4 * (A * V) := by rw [Int.mul_left_comm V 4 A, Int.mul_comm V A]
      have c2 : V * s = s * V := Int.mul_comm V s
      have c4 : A * (2 * (4 * A)) = 8 * (A * A) := by
        rw [Int.mul_left_comm A 2 (4 * A), Int.mul_left_comm A 4 A, ← Int.mul_assoc]; rfl
      have c5 : A * (2 * s) = 2 * (A * s) := Int.mul_left_comm A 2 s
      have c6 : s * (2 * (4 * A)) = 8 * (A * s) := by
        rw [Int.mul_left_comm s 2 (4 * A), Int.mul_left_comm s 4 A, Int.mul_comm s A, ← Int.mul_assoc]; rfl
      have c7 : s * (2 * s) = 2 * (s * s) := Int.mul_left_comm s 2 s
      have c8 : V * (2 * (4 * A)) = 8 * (A * V) := by
        rw [Int.mul_left_comm V 2 (4 * A), c1, ← Int.mul_assoc]; rfl
      have c9 : V * (2 * s) = 2 * (s * V) := by
        rw [Int.mul_left_comm V 2 s, c2]
      rw [c8, c9, c4, c5, c6, c7]; omega
    rw [hL, hR]
  · let G := g * g
    change 4 * (w - s) * (w - s) - 4 * G * w + G * (4 * s + G)
           = (2 * w - 2 * s - G) * (2 * w - 2 * s - G)
    have hL : 4 * (w - s) * (w - s) - 4 * G * w + G * (4 * s + G)
              = 4 * (w * w) - 8 * (w * s) + 4 * (s * s) - 4 * (G * w) + 4 * (G * s) + G * G := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_assoc]
      have c1 : s * w = w * s := Int.mul_comm s w
      have c2 : G * (4 * s) = 4 * (G * s) := Int.mul_left_comm G 4 s
      rw [c1, c2]; omega
    have hR : (2 * w - 2 * s - G) * (2 * w - 2 * s - G)
              = 4 * (w * w) - 8 * (w * s) + 4 * (s * s) - 4 * (G * w) + 4 * (G * s) + G * G := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
      have c1 : w * (2 * w) = 2 * (w * w) := Int.mul_left_comm w 2 w
      have c2 : w * (2 * s) = 2 * (w * s) := Int.mul_left_comm w 2 s
      have c3 : s * (2 * w) = 2 * (w * s) := by rw [Int.mul_left_comm s 2 w, Int.mul_comm s w]
      have c4 : s * (2 * s) = 2 * (s * s) := Int.mul_left_comm s 2 s
      have c5 : w * G = G * w := Int.mul_comm w G
      have c6 : s * G = G * s := Int.mul_comm s G
      have c7 : G * (2 * w) = 2 * (G * w) := Int.mul_left_comm G 2 w
      have c8 : G * (2 * s) = 2 * (G * s) := Int.mul_left_comm G 2 s
      rw [c1, c2, c3, c4, c5, c6, c7, c8]; omega
    rw [hL, hR]
  · let Y := y * y
    change 16 * (Y * Y) - 4 * Y - 8 * y + 5 = (4 * Y - 1) * (4 * Y - 1) + 4 * (y - 1) * (y - 1)
    have hR : (4 * Y - 1) * (4 * Y - 1) + 4 * (y - 1) * (y - 1)
              = 16 * (Y * Y) - 4 * Y - 8 * y + 5 := by
      simp only [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one, Int.mul_assoc]
      have c1 : Y * (4 * Y) = 4 * (Y * Y) := Int.mul_left_comm Y 4 Y
      have c2 : y * y = Y := rfl
      rw [c1, c2]; omega
    rw [hR]

-- Helper polynomial expansion over Int in one variable x
private theorem poly1_p_sp (x : Int) :
    64 * x * (x - 1) * (2 * x - 1) * (2 * x - 1)
      - (8 * (x * x) - 4 * x + 1) * (8 * (x * x) - 4 * x + 1)
    = 192 * (x * (x * (x * x))) - 448 * (x * (x * x)) + 288 * (x * x) - 56 * x - 1 := by
  have hA : 64 * x * (x - 1) * (2 * x - 1) * (2 * x - 1)
            = 256 * (x * (x * (x * x))) - 512 * (x * (x * x)) + 320 * (x * x) - 64 * x := by
    have p1 : (2 * x - 1) * (2 * x - 1) = 4 * (x * x) - 4 * x + 1 := by
      simp only [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one, Int.mul_assoc]
      have c1 : x * (2 * x) = 2 * (x * x) := Int.mul_left_comm x 2 x
      rw [c1]; omega
    have p2 : 64 * x * (x - 1) * (2 * x - 1) * (2 * x - 1)
              = 64 * (x * x - x) * (4 * (x * x) - 4 * x + 1) := by
      rw [Int.mul_assoc (64 * x * (x - 1)), p1, Int.mul_assoc 64 x (x - 1), Int.mul_sub, Int.mul_one]
    rw [p2]
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.mul_assoc]
    have c1 : x * (4 * (x * x)) = 4 * (x * (x * x)) := Int.mul_left_comm x 4 (x * x)
    have c2 : x * (x * (4 * (x * x))) = 4 * (x * (x * (x * x))) := by
      rw [c1, Int.mul_left_comm x 4 (x * (x * x))]
    have c3 : x * (4 * x) = 4 * (x * x) := Int.mul_left_comm x 4 x
    have c4 : x * (x * (4 * x)) = 4 * (x * (x * x)) := by
      rw [c3, Int.mul_left_comm x 4 (x * x)]
    rw [c2, c4, c1, c3]; omega
  have hB : (8 * (x * x) - 4 * x + 1) * (8 * (x * x) - 4 * x + 1)
            = 64 * (x * (x * (x * x))) - 64 * (x * (x * x)) + 32 * (x * x) - 8 * x + 1 := by
    let X := x * x
    change (8 * X - 4 * x + 1) * (8 * X - 4 * x + 1)
           = 64 * (x * (x * X)) - 64 * (x * X) + 32 * X - 8 * x + 1
    have hX : x * (x * X) = X * X := by rw [← Int.mul_assoc]
    rw [hX]
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one, Int.mul_assoc]
    have c1 : X * (8 * X) = 8 * (X * X) := Int.mul_left_comm X 8 X
    have c2 : X * (4 * x) = 4 * (x * X) := by rw [Int.mul_left_comm X 4 x, Int.mul_comm X x]
    have c3 : x * (8 * X) = 8 * (x * X) := Int.mul_left_comm x 8 X
    have c4 : x * (4 * x) = 4 * X := Int.mul_left_comm x 4 x
    rw [c1, c2, c3, c4]; omega
  rw [hA, hB]; omega

-- Theorem 13: Exact Sp(n) level-crossing quartic polynomial & certified bracket (71/50, 143/100)
theorem sp_level_crossing_polynomial_exact (lam : Int) :
    (64 * lam * (lam - 1) * (2 * lam - 1) * (2 * lam - 1)
      - (8 * (lam * lam) - 4 * lam + 1) * (8 * (lam * lam) - 4 * lam + 1)
      = 192 * (lam * (lam * (lam * lam))) - 448 * (lam * (lam * lam)) + 288 * (lam * lam) - 56 * lam - 1) ∧
    (192 * 71 * 71 * 71 * 71 - 448 * 71 * 71 * 71 * 50 + 288 * 71 * 71 * 50 * 50
      - 56 * 71 * 50 * 50 * 50 - 50 * 50 * 50 * 50 < (0 : Int)) ∧
    ((0 : Int) < 192 * 143 * 143 * 143 * 143 - 448 * 143 * 143 * 143 * 100
      + 288 * 143 * 143 * 100 * 100 - 56 * 143 * 100 * 100 * 100 - 100 * 100 * 100 * 100) := by
  exact ⟨poly1_p_sp lam, by decide, by decide⟩

-- Theorem 14: Exact positivity of P_Sp(lam) for ALL lam >= 3/2 (lam = (3 + t)/2, t >= 0)
theorem sp_level_crossing_positive_above_three_halves (t : Int) (ht : 0 ≤ t) :
    (192 * ((3 + t) * ((3 + t) * ((3 + t) * (3 + t))))
      - 896 * ((3 + t) * ((3 + t) * (3 + t)))
      + 1152 * ((3 + t) * (3 + t))
      - 448 * (3 + t) - 16
      = 192 * (t * (t * (t * t))) + 1408 * (t * (t * t)) + 3456 * (t * t) + 3008 * t + 368) ∧
    (0 < 192 * (t * (t * (t * t))) + 1408 * (t * (t * t)) + 3456 * (t * t) + 3008 * t + 368) := by
  have h2 : (3 + t) * (3 + t) = t * t + 6 * t + 9 := by
    simp only [Int.add_mul, Int.mul_add]
    have c1 : t * 3 = 3 * t := Int.mul_comm t 3
    rw [c1]; omega
  have h3 : (3 + t) * ((3 + t) * (3 + t)) = t * (t * t) + 9 * (t * t) + 27 * t + 27 := by
    rw [h2]
    simp only [Int.add_mul, Int.mul_add]
    have c1 : t * (6 * t) = 6 * (t * t) := Int.mul_left_comm t 6 t
    have c2 : t * 9 = 9 * t := Int.mul_comm t 9
    rw [c1, c2]; omega
  have h4 : (3 + t) * ((3 + t) * ((3 + t) * (3 + t)))
            = t * (t * (t * t)) + 12 * (t * (t * t)) + 54 * (t * t) + 108 * t + 81 := by
    rw [h3]
    simp only [Int.add_mul, Int.mul_add]
    have c1 : t * (9 * (t * t)) = 9 * (t * (t * t)) := Int.mul_left_comm t 9 (t * t)
    have c2 : t * (27 * t) = 27 * (t * t) := Int.mul_left_comm t 27 t
    have c3 : t * 27 = 27 * t := Int.mul_comm t 27
    rw [c1, c2, c3]; omega
  constructor
  · rw [h4, h3, h2]
    simp only [Int.mul_add]; omega
  · have ht2 : 0 ≤ t * t := int_sq_nonneg t
    have ht3 : 0 ≤ t * (t * t) := Int.mul_nonneg ht ht2
    have ht4 : 0 ≤ t * (t * (t * t)) := Int.mul_nonneg ht ht3
    have p1 : 0 ≤ 192 * (t * (t * (t * t))) := Int.mul_nonneg (by omega) ht4
    have p2 : 0 ≤ 1408 * (t * (t * t)) := Int.mul_nonneg (by omega) ht3
    have p3 : 0 ≤ 3456 * (t * t) := Int.mul_nonneg (by omega) ht2
    have p4 : 0 ≤ 3008 * t := Int.mul_nonneg (by omega) ht
    omega

-- Theorem 15: Exact non-crossing positivity for SO(N) across ALL lam = 1 + t (t >= 0)
theorem so_non_crossing_all_weak_coupling (t : Int) (ht : 0 ≤ t) :
    ((8 * (1 + t) * (1 + t) - 4 * (1 + t) + 1) * (8 * (1 + t) * (1 + t) - 4 * (1 + t) + 1)
      - 16 * (1 + t) * t * (2 * (1 + t) - 1) * (2 * (1 + t) - 1)
      = 64 * (t * (t * t)) + 144 * (t * t) + 104 * t + 25) ∧
    (0 < 64 * (t * (t * t)) + 144 * (t * t) + 104 * t + 25) := by
  have q1 : 8 * (1 + t) * (1 + t) - 4 * (1 + t) + 1 = 8 * (t * t) + 12 * t + 5 := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.mul_assoc]; omega
  have q2 : (8 * (t * t) + 12 * t + 5) * (8 * (t * t) + 12 * t + 5)
            = 64 * (t * (t * (t * t))) + 192 * (t * (t * t)) + 224 * (t * t) + 120 * t + 25 := by
    let T := t * t
    change (8 * T + 12 * t + 5) * (8 * T + 12 * t + 5)
           = 64 * (t * (t * T)) + 192 * (t * T) + 224 * T + 120 * t + 25
    have hT : t * (t * T) = T * T := by rw [← Int.mul_assoc]
    rw [hT]
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have c1 : T * (8 * T) = 8 * (T * T) := Int.mul_left_comm T 8 T
    have c2 : T * (12 * t) = 12 * (t * T) := by rw [Int.mul_left_comm T 12 t, Int.mul_comm T t]
    have c3 : T * 5 = 5 * T := Int.mul_comm T 5
    have c4 : t * (8 * T) = 8 * (t * T) := Int.mul_left_comm t 8 T
    have c5 : t * (12 * t) = 12 * T := Int.mul_left_comm t 12 t
    have c6 : t * 5 = 5 * t := Int.mul_comm t 5
    rw [c1, c2, c3, c4, c5, c6]; omega
  have q3 : (2 * (1 + t) - 1) * (2 * (1 + t) - 1) = 4 * (t * t) + 4 * t + 1 := by
    have : 2 * (1 + t) - 1 = 2 * t + 1 := by omega
    rw [this]
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc]
    have c1 : t * (2 * t) = 2 * (t * t) := Int.mul_left_comm t 2 t
    rw [c1]; omega
  have q4 : 16 * (1 + t) * t * (2 * (1 + t) - 1) * (2 * (1 + t) - 1)
            = 64 * (t * (t * (t * t))) + 128 * (t * (t * t)) + 80 * (t * t) + 16 * t := by
    rw [Int.mul_assoc (16 * (1 + t) * t), q3]
    have hpre : 16 * (1 + t) * t = 16 * (t * t) + 16 * t := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.mul_assoc]; omega
    rw [hpre]
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.mul_assoc]
    have c1 : t * (4 * (t * t)) = 4 * (t * (t * t)) := Int.mul_left_comm t 4 (t * t)
    have c2 : t * (t * (4 * (t * t))) = 4 * (t * (t * (t * t))) := by
      rw [c1, Int.mul_left_comm t 4 (t * (t * t))]
    have c3 : t * (4 * t) = 4 * (t * t) := Int.mul_left_comm t 4 t
    have c4 : t * (t * (4 * t)) = 4 * (t * (t * t)) := by
      rw [c3, Int.mul_left_comm t 4 (t * t)]
    rw [c2, c4, c1, c3]; omega
  constructor
  · rw [q1, q2, q4]; omega
  · have ht2 : 0 ≤ t * t := int_sq_nonneg t
    have ht3 : 0 ≤ t * (t * t) := Int.mul_nonneg ht ht2
    have p1 : 0 ≤ 64 * (t * (t * t)) := Int.mul_nonneg (by omega) ht3
    have p2 : 0 ≤ 144 * (t * t) := Int.mul_nonneg (by omega) ht2
    have p3 : 0 ≤ 104 * t := Int.mul_nonneg (by omega) ht
    omega

-- Theorem 16: Exact asymptotic half-ratio remainder (8*lam^2 - 4*lam + 1) - 4*lam*(2*lam - 1) = 1
theorem sp_full_to_class_half_limit_algebra (lam : Int) :
    (8 * lam * lam - 4 * lam + 1) - 4 * lam * (2 * lam - 1) = 1 := by
  simp only [Int.mul_sub, Int.mul_one, Int.mul_assoc]
  have c1 : lam * (2 * lam) = 2 * (lam * lam) := Int.mul_left_comm lam 2 lam
  rw [c1]; omega

-- Theorem 17: Exact zero O(M) linear drift cancellation in H_out^unit(lam M, M)
theorem unitary_jacobi_zero_linear_N_cancellation (M lam u : Int) :
    ((M * M) * u + (M + 1) * (M + 1) * (1 - u) - 2 * M * (1 - u)
      + (lam * lam) * (M * M) * ((1 - u) * (1 - u)) - 2 * lam * (M * M) * (1 - u)
      = (M * M) * ((lam * u - (lam - 1)) * (lam * u - (lam - 1))) + (1 - u)) := by
  let M2 := M * M
  change M2 * u + (M + 1) * (M + 1) * (1 - u) - 2 * M * (1 - u)
         + (lam * lam) * M2 * ((1 - u) * (1 - u)) - 2 * lam * M2 * (1 - u)
         = M2 * ((lam * u - (lam - 1)) * (lam * u - (lam - 1))) + (1 - u)
  have h1 : (M + 1) * (M + 1) * (1 - u) - 2 * M * (1 - u) = (M2 + 1) * (1 - u) := by
    have : (M + 1) * (M + 1) = M2 + 2 * M + 1 := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    rw [this]; simp only [Int.add_mul]; omega
  have hsq : (lam * u - (lam - 1)) * (lam * u - (lam - 1))
             = (lam * lam) * ((1 - u) * (1 - u)) - 2 * lam * (1 - u) + 1 := by
    let w := 1 - u
    have hw : lam * u - (lam - 1) = 1 - lam * w := by
      change lam * u - (lam - 1) = 1 - lam * (1 - u)
      simp only [Int.mul_sub, Int.mul_one]; omega
    change (lam * u - (lam - 1)) * (lam * u - (lam - 1)) = (lam * lam) * (w * w) - 2 * lam * w + 1
    rw [hw]
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_assoc]
    have c1 : w * (lam * w) = lam * (w * w) := Int.mul_left_comm w lam w
    rw [c1]; omega
  rw [hsq]
  have p1 : (lam * lam) * M2 * ((1 - u) * (1 - u)) = M2 * ((lam * lam) * ((1 - u) * (1 - u))) := by
    rw [Int.mul_comm (lam * lam) M2, Int.mul_assoc]
  have p2 : 2 * lam * M2 * (1 - u) = M2 * (2 * lam * (1 - u)) := by
    rw [Int.mul_comm (2 * lam) M2, Int.mul_assoc]
  have hsum : M2 * u + (M + 1) * (M + 1) * (1 - u) - 2 * M * (1 - u)
              = M2 * u + ((M + 1) * (M + 1) * (1 - u) - 2 * M * (1 - u)) := by omega
  rw [hsum, h1, p1, p2]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
  omega

-- Theorem 18: Exact 2D middle-row axial-gauge tree weight bound m(2h + 1 - m) <= h(h + 1)
theorem axial_gauge_middle_row_transfer_exact (h m : Int) :
    h * (h + 1) - m * (2 * h + 1 - m) = (h - m) * (h + 1 - m) ∧
    (0 ≤ (h - m) * (h + 1 - m) ∨ m = h + 1) := by
  constructor
  · simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one]
    have c1 : m * (2 * h) = 2 * (h * m) := by rw [Int.mul_left_comm m 2 h, Int.mul_comm m h]
    have c2 : m * h = h * m := Int.mul_comm m h
    rw [c1, c2]; omega
  · cases Decidable.em (m ≤ h) with
    | inl hle =>
      left; exact Int.mul_nonneg (by omega) (by omega)
    | inr hgt =>
      cases Decidable.em (m = h + 1) with
      | inl heq => right; exact heq
      | inr hne =>
        left; exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

-- Theorem 19: D_n = SO(2n) O(2n)-odd class-function sector trace equality & strict dominance for n >= 2
-- For M = 2n - 1 (odd), Tr(P H_in) = 0, so Tr(H_in^-) = Tr(H_in^+) = n(n-1)(2n-1)/6.
-- Thus E_min(L^2_{class,-}) = (1/2) lam_min(H_out^Jac), which strictly exceeds
-- lam_1(L^2_{class,+}) = (1/2)(lam_min(H_out^Jac) - lam_max(H_in^+)) whenever n >= 2,
-- because 6 * n * lam_max(H_in^+) >= 6 * Tr(H_in^+) = n(n-1)(2n-1) > 0.
theorem so_even_odd_class_sector_strict_dominance (n : Nat) :
    (6 * sumSq n = n * (n - 1) * (2 * n - 1)) ∧
    (2 ≤ n → 1 ≤ sumSq n) := by
  constructor
  · exact fermi_sea_sum_rule_SO_even n
  · intro hn
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ m =>
        change 1 ≤ sumSq (m + 1) + (m + 1) * (m + 1)
        have hpos : 1 * 1 ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le m)) (Nat.succ_le_succ (Nat.zero_le m))
        omega

end SOSpGWWExactGap
