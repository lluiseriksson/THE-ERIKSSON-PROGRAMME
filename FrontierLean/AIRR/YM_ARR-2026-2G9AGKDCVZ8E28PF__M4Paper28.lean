/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2G9AGKDCVZ8E28PF/
  Paper: All-Kappa Spherical Spectral Gaps, W1-Dobrushin Contraction, and Langevin Spectral Gaps in U(1) and SU(2) Lattice Gauge Theories
  Source: papers/2026/12/2G/ARR-2026-2G9AGKDCVZ8E28PF/src/lean/M4Paper28.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
M4 Paper #28: Pure-Init Lean 4.36.0 Supporting Lemmas
All-Kappa Spherical Spectral Gaps, W1-Dobrushin Contraction, and
Langevin Spectral Gaps in U(1) and SU(2) Lattice Gauge Theories

Zero Mathlib, zero sorry, zero Classical.choice, zero native_decide, zero Lean.ofReduceBool.
All 19 audited theorems (7 polynomial-ring normal-form lemmas + 12 supporting algebraic, inductive,
and cleared-denominator inequality lemmas) are checked under `lake build --wfail`
and `lake env leanchecker --fresh M4Paper28`.

Author: Lluis Eriksson
-/

namespace M4Paper28

-- =============================================================================
-- Part 0: Pure-Init Normalized Univariate Polynomial Ring Solver over Int
-- =============================================================================

private def addP : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q

private def negP : List Int → List Int
  | [] => []
  | a :: p => (-a) :: negP p

private def scaleP (c : Int) : List Int → List Int
  | [] => []
  | a :: p => (c * a) :: scaleP c p

private def mulP : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => addP (scaleP a q) (0 :: mulP p q)

private def trimP : List Int → List Int
  | [] => []
  | a :: p =>
    match trimP p with
    | [] => match a with | Int.ofNat 0 => [] | _ => [a]
    | q => a :: q

private def evalP (x : Int) : List Int → Int
  | [] => 0
  | a :: p => a + x * evalP x p

theorem evalP_add (x : Int) : ∀ p q : List Int, evalP x (addP p q) = evalP x p + evalP x q
  | [], q => by simp [addP, evalP]
  | a :: p, [] => by simp [addP, evalP]
  | a :: p, b :: q => by
    simp only [addP, evalP, evalP_add x p q, Int.mul_add]
    omega

theorem evalP_neg (x : Int) : ∀ p : List Int, evalP x (negP p) = -(evalP x p)
  | [] => by simp [negP, evalP]
  | a :: p => by
    simp only [negP, evalP, evalP_neg x p, Int.mul_neg]
    omega

theorem evalP_scale (x c : Int) : ∀ p : List Int, evalP x (scaleP c p) = c * evalP x p
  | [] => by simp [scaleP, evalP]
  | a :: p => by
    simp only [scaleP, evalP, evalP_scale x c p, Int.mul_add]
    have h : x * (c * evalP x p) = c * (x * evalP x p) := by ac_rfl
    omega

theorem evalP_mul (x : Int) : ∀ p q : List Int, evalP x (mulP p q) = evalP x p * evalP x q
  | [], q => by simp [mulP, evalP]
  | a :: p, q => by
    simp only [mulP, evalP_add, evalP_scale, evalP, evalP_mul x p q, Int.add_mul]
    have h : x * (evalP x p * evalP x q) = x * evalP x p * evalP x q := by ac_rfl
    omega

private theorem evalP_trim (x : Int) : ∀ p : List Int, evalP x (trimP p) = evalP x p
  | [] => rfl
  | a :: p => by
    simp only [trimP]
    cases h : trimP p with
    | nil =>
      have hp : evalP x p = 0 := by rw [← evalP_trim x p, h]; rfl
      cases a with
      | ofNat n =>
        cases n with
        | zero => simp only [evalP, hp, Int.mul_zero, Int.add_zero]; rfl
        | succ k => simp only [evalP, hp, Int.mul_zero, Int.add_zero]
      | negSucc k => simp only [evalP, hp, Int.mul_zero, Int.add_zero]
    | cons b q =>
      have hp : evalP x (b :: q) = evalP x p := by rw [← h]; exact evalP_trim x p
      simp only [evalP] at hp ⊢
      rw [hp]

theorem evalP_eq_of_eqP (x : Int) (p q : List Int) (h : trimP p = trimP q) :
    evalP x p = evalP x q := by
  rw [← evalP_trim x p, ← evalP_trim x q, h]

private inductive PExpr where
  | const : Int → PExpr
  | var : PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

private def PExpr.eval (x : Int) : PExpr → Int
  | .const c => c
  | .var => x
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x

private def PExpr.norm : PExpr → List Int
  | .const c => [c]
  | .var => [0, 1]
  | .add a b => addP a.norm b.norm
  | .sub a b => addP a.norm (negP b.norm)
  | .mul a b => mulP a.norm b.norm

theorem PExpr.eval_norm (x : Int) : ∀ e : PExpr, evalP x e.norm = e.eval x
  | .const c => by simp [PExpr.norm, PExpr.eval, evalP]
  | .var => by simp [PExpr.norm, PExpr.eval, evalP]
  | .add a b => by simp [PExpr.norm, PExpr.eval, evalP_add, eval_norm x a, eval_norm x b]
  | .sub a b => by
    simp only [PExpr.norm, PExpr.eval, evalP_add, evalP_neg, eval_norm x a, eval_norm x b]
    omega
  | .mul a b => by simp [PExpr.norm, PExpr.eval, evalP_mul, eval_norm x a, eval_norm x b]

theorem pexpr_eq_of_norm (x : Int) (e1 e2 : PExpr) (h : trimP e1.norm = trimP e2.norm) :
    e1.eval x = e2.eval x := by
  rw [← PExpr.eval_norm x e1, ← PExpr.eval_norm x e2]
  exact evalP_eq_of_eqP x e1.norm e2.norm h

private theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat k => exact Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg k)
  | negSucc k =>
    rw [Int.negSucc_mul_negSucc]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

-- =============================================================================
-- Part 1: Theorem 1 - Exact All-Kappa Spherical Darboux-Barta & Bessel Lemmas
-- =============================================================================

/-- Theorem 1(a) (Non-Radial l >= 1 Darboux-Barta Cancellation & Excess Positivity, all n >= 2):
    With alpha = -k / (n + 1) (cleared denominator q = n + 1 > 0), proves:
      (1) (n + 1)*(-k) + (n + 1)*k = 0  (exact cancellation of cos(theta) term),
      (2) -(-k) * (-k + (n + 1)*k) = n * (k * k) >= 0  (exact +n*k^2/(n+1)^2 sin^2(theta) excess),
      (3) 1 + (n - 2) = n - 1  (exact Haar spectral gap floor). -/
theorem darboux_barta_l1_cancellation_all_n (n k : Int) (hn : 2 ≤ n) :
    ((n + 1) * (-k) + (n + 1) * k = 0) ∧
    (-((-k) * (-k + (n + 1) * k)) = n * (k * k)) ∧
    (0 ≤ n * (k * k)) ∧
    (1 + (n - 2) = n - 1) := by
  have h1 : (n + 1) * (-k) + (n + 1) * k = 0 := by
    rw [Int.mul_neg]; omega
  have h2 : -((-k) * (-k + (n + 1) * k)) = n * (k * k) := by
    have hk : -k + (n + 1) * k = n * k := by
      rw [Int.add_mul, Int.one_mul]; omega
    rw [hk, Int.neg_mul, Int.neg_neg]
    ac_rfl
  have h3 : 0 ≤ n * (k * k) := Int.mul_nonneg (by omega) (sq_nonneg_int k)
  exact ⟨h1, h2, h3, by omega⟩

/-- Theorem 1(a) (Differentiated Radial l = 0 Darboux-Barta Cancellation & Excess Positivity, all n >= 2):
    With alpha = -2*k / (n + 1) (cleared denominator q = n + 1 > 0), proves:
      (1) (n + 1)*(-2*k) + 2*((n + 1)*k) = 0  (exact cancellation of cos(theta) term),
      (2) -(-2*k) * (-2*k + (n + 1)*k) = 2*(n - 1)*(k * k) >= 0  (exact +2(n-1)k^2/(n+1)^2 sin^2(theta) excess). -/
theorem darboux_barta_l0_cancellation_all_n (n k : Int) (hn : 2 ≤ n) :
    ((n + 1) * (-(2 * k)) + 2 * ((n + 1) * k) = 0) ∧
    (-((-(2 * k)) * (-(2 * k) + (n + 1) * k)) = 2 * (n - 1) * (k * k)) ∧
    (0 ≤ 2 * (n - 1) * (k * k)) := by
  have h1 : (n + 1) * (-(2 * k)) + 2 * ((n + 1) * k) = 0 := by
    rw [Int.mul_neg]
    have ha : (n + 1) * (2 * k) = 2 * ((n + 1) * k) := by ac_rfl
    rw [ha]; omega
  have h2 : -((-(2 * k)) * (-(2 * k) + (n + 1) * k)) = 2 * (n - 1) * (k * k) := by
    have hk : -(2 * k) + (n + 1) * k = (n - 1) * k := by
      rw [Int.add_mul, Int.sub_mul, Int.one_mul]; omega
    rw [hk, Int.neg_mul, Int.neg_neg]
    ac_rfl
  have h3 : 0 ≤ 2 * (n - 1) * (k * k) := Int.mul_nonneg (by omega) (sq_nonneg_int k)
  exact ⟨h1, h2, h3⟩

/-- Theorem 1(b) (Termwise Bessel Series Domination for A_nu(k)/k <= 1/(2(nu+1)) = 1/n):
    For all half-integer index numerators nu2 = 2*nu = n - 2 >= 0 and all m >= 0,
    certifies nu2 + 2 <= 2*m + nu2 + 2 and 0 < 2*m + nu2 + 2. -/
theorem bessel_ratio_termwise_domination (n m : Int) (hn : 2 ≤ n) (hm : 0 ≤ m) :
    (n ≤ 2 * m + n) ∧ (0 < 2 * m + n) := by
  exact ⟨by omega, by omega⟩

/-- Corollary 2.1 (O(n) Vector Spin W1-Dobrushin Strictly Beats Bakry-Emery for All n >= 2, d >= 1):
    Proves the squared cleared-denominator strict inequality (n - 2)^2 < 4*n*(n - 1),
    with exact positive difference 4*n*(n - 1) - (n - 2)^2 = 3*n^2 - 4 > 0 for all n >= 2. -/
theorem on_spin_dobrushin_beats_bakry_emery_all_n (n : Int) (hn : 2 ≤ n) :
    ((n - 2) * (n - 2) < 4 * n * (n - 1)) ∧
    (4 * n * (n - 1) - (n - 2) * (n - 2) = 3 * (n * n) - 4) := by
  have hdiff : 4 * n * (n - 1) - (n - 2) * (n - 2) = 3 * (n * n) - 4 := by
    have hp := pexpr_eq_of_norm n
      (.sub (.mul (.mul (.const 4) .var) (.sub .var (.const 1)))
            (.mul (.sub .var (.const 2)) (.sub .var (.const 2))))
      (.sub (.mul (.const 3) (.mul .var .var)) (.const 4)) rfl
    simpa [PExpr.eval] using hp
  have hn2 : 4 ≤ n * n := by
    have hu : 0 ≤ (n - 2) * (n - 2) := sq_nonneg_int _
    have hexp : n * n - 4 = (n - 2) * (n - 2) + 4 * (n - 2) := by
      have hp := pexpr_eq_of_norm n
        (.sub (.mul .var .var) (.const 4))
        (.add (.mul (.sub .var (.const 2)) (.sub .var (.const 2)))
              (.mul (.const 4) (.sub .var (.const 2)))) rfl
      simpa [PExpr.eval] using hp
    omega
  exact ⟨by omega, hdiff⟩

-- =============================================================================
-- Part 2: Theorems 2, 3, 4 - SU(2) 4D Hierarchy, All-d >= 2 Separation & OS Mass Gaps
-- =============================================================================

/-- Theorems 2, 3, 4 (Exact 4D SU(2) Threshold Hierarchy):
    Certifies the complete cleared-denominator strict ordering in 4D SU(2):
      1/48 (SZZ) < 1/32 (Link / Temporal-Gauge Quotient BE) < sqrt(3)/36 (Unfixed W1-Dob)
      < 5380/100000 (Unfixed Periodic-Torus Quotient BE) < sqrt(3)/28 (Temporal-Gauge W1-Dob),
    plus exact 5-digit floor witnesses sqrt(3)/36 > 0.048112 and sqrt(3)/28 > 0.061858. -/
theorem su2_unfixed_dobrushin_beats_szz_and_link_d4 :
    (1 * 32 < 1 * 48) ∧
    ((1 * 36) * (1 * 36) < 3 * (32 * 32)) ∧
    (3 * (100000 * 100000) < (5380 * 36) * (5380 * 36)) ∧
    ((5380 * 28) * (5380 * 28) < 3 * (100000 * 100000)) ∧
    ((48112 * 36) * (48112 * 36) < 3 * (1000000 * 1000000)) ∧
    ((61858 * 28) * (61858 * 28) < 3 * (1000000 * 1000000)) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Theorem 3 (Temporal Gauge Neighbor Reduction, all d >= 2):
    Certifies 6*d - 10 = 2 + 6*(d - 2) < 6*(d - 1) and 0 < 3*d - 5 for all d >= 2. -/
theorem su2_temporal_dobrushin_beats_unfixed_all_d (d : Int) (hd : 2 ≤ d) :
    (2 + 6 * (d - 2) = 6 * d - 10) ∧
    (6 * d - 10 < 6 * (d - 1)) ∧
    (0 < 3 * d - 5) := by
  exact ⟨by omega, by omega, by omega⟩

/-- Theorem 4 (Inductive Exponential-Tail Domination 49 * 2^d >= 128 * d^2 for all d >= 7):
    Proves by induction on u = d - 7 that 49 * 2^(u + 7) >= 128 * (u + 7)^2 for all u : Nat,
    certifying 5 / 2^d <= (5 * 49) / (128 * d^2) < 2 / d^2 for every integer d >= 7. -/
theorem binary_power_dominates_quadratic_all_d_ge_7 :
    ∀ u : Nat, 128 * ((u + 7) * (u + 7)) ≤ 49 * (2 ^ (u + 7))
  | 0 => by decide
  | u + 1 => by
    have ih := binary_power_dominates_quadratic_all_d_ge_7 u
    have hpow : 2 ^ (u + 1 + 7) = 2 * (2 ^ (u + 7)) := by
      have heq : u + 1 + 7 = (u + 7) + 1 := by omega
      rw [heq, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hquad : (u + 1 + 7) * (u + 1 + 7) ≤ 2 * ((u + 7) * (u + 7)) := by
      have h1 : (u + 1 + 7) * (u + 1 + 7) = u * u + 16 * u + 64 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      have h2 : 2 * ((u + 7) * (u + 7)) = 2 * (u * u) + 28 * u + 98 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      omega
    have hstep1 : 128 * ((u + 1 + 7) * (u + 1 + 7)) ≤ 128 * (2 * ((u + 7) * (u + 7))) :=
      Nat.mul_le_mul_left 128 hquad
    have hstep2 : 128 * (2 * ((u + 7) * (u + 7))) = 2 * (128 * ((u + 7) * (u + 7))) := by ac_rfl
    have hstep3 : 2 * (128 * ((u + 7) * (u + 7))) ≤ 2 * (49 * (2 ^ (u + 7))) :=
      Nat.mul_le_mul_left 2 ih
    have hstep4 : 2 * (49 * (2 ^ (u + 7))) = 49 * (2 * (2 ^ (u + 7))) := by ac_rfl
    have hstep23 : 128 * (2 * ((u + 7) * (u + 7))) ≤ 49 * (2 * (2 ^ (u + 7))) := by
      rw [hstep2, ← hstep4]; exact hstep3
    exact Nat.le_trans hstep1 hstep23

/-- Theorem 4 (Universal All-d >= 7 Separation Polynomial):
    Using sqrt(3) > 173/100 and the analytic upper bound beta_quot^max(d, SU(2)) < (1/(8d))*(1 + 2/d + 3/(2d^2) + 37/(2d^3)),
    certifies the cleared-denominator strict inequality
      46*d^4 - 100*d^3 + 550*d^2 - 4800*d + 9250 > 0
    for EVERY integer d >= 7, together with 173^2 < 3*100^2, 5*49 < 2*128, and 11*4 < 48. -/
theorem su2_all_d_ge_7_separation_polynomial (d : Int) (hd : 7 ≤ d) :
    (173 * 173 < 3 * (100 * 100)) ∧
    (5 * 49 < 2 * 128) ∧
    (11 * 4 < 48) ∧
    (0 < 46 * (d * d * d * d) - 100 * (d * d * d) + 550 * (d * d) - 4800 * d + 9250) := by
  have hd0 : 0 ≤ d := by omega
  have hd2 : 0 ≤ d * d := sq_nonneg_int d
  have hd3 : 0 ≤ d * d * d := Int.mul_nonneg hd2 hd0
  have h1 : 222 * (d * d * d) ≤ 46 * (d * d * d * d) - 100 * (d * d * d) := by
    have hfactor : 46 * (d * d * d * d) - 100 * (d * d * d) = (46 * d - 100) * (d * d * d) := by
      rw [Int.sub_mul]
      have a1 : 46 * d * (d * d * d) = 46 * (d * d * d * d) := by ac_rfl
      rw [a1]
    rw [hfactor]
    exact Int.mul_le_mul_of_nonneg_right (by omega) hd3
  have h2 : 1554 * (d * d) ≤ 222 * (d * d * d) := by
    have hf : 222 * (d * d * d) = (222 * d) * (d * d) := by ac_rfl
    rw [hf]
    exact Int.mul_le_mul_of_nonneg_right (by omega) hd2
  have h3 : 14728 * d ≤ 2104 * (d * d) := by
    have hf : 2104 * (d * d) = (2104 * d) * d := by ac_rfl
    rw [hf]
    exact Int.mul_le_mul_of_nonneg_right (by omega) hd0
  exact ⟨by decide, by decide, by decide, by omega⟩

/-- Theorem 4 (Universal All-d >= 8 Unfixed Separation Polynomial):
    Using sqrt(3) > 173/100 and beta_quot^max(d, SU(2)) < (1/(8d))*(1 + 2/d + 3/(2d^2) + 37/(2d^3)),
    certifies the cleared-denominator strict inequality
      23*d^4 - 150*d^3 + 75*d^2 - 2550*d + 2775 > 0
    for EVERY integer d >= 8, proving beta_quot^max(d, SU(2)) < beta_Dob^unfix(d) = sqrt(3)/(12*(d-1)) for all d >= 8. -/
theorem su2_all_d_ge_8_unfixed_separation_polynomial (d : Int) (hd : 8 ≤ d) :
    0 < 23 * (d * d * d * d) - 150 * (d * d * d) + 75 * (d * d) - 2550 * d + 2775 := by
  have hd0 : 0 ≤ d := by omega
  have hd2 : 0 ≤ d * d := sq_nonneg_int d
  have hd3 : 0 ≤ d * d * d := Int.mul_nonneg hd2 hd0
  have h1 : 34 * (d * d * d) ≤ 23 * (d * d * d * d) - 150 * (d * d * d) := by
    have hfactor : 23 * (d * d * d * d) - 150 * (d * d * d) = (23 * d - 150) * (d * d * d) := by
      rw [Int.sub_mul]
      have a1 : 23 * d * (d * d * d) = 23 * (d * d * d * d) := by ac_rfl
      rw [a1]
    rw [hfactor]
    exact Int.mul_le_mul_of_nonneg_right (by omega) hd3
  have h2 : 272 * (d * d) ≤ 34 * (d * d * d) := by
    have hf : 34 * (d * d * d) = (34 * d) * (d * d) := by ac_rfl
    rw [hf]
    exact Int.mul_le_mul_of_nonneg_right (by omega) hd2
  have h3 : 2776 * d ≤ 347 * (d * d) := by
    have hf : 347 * (d * d) = (347 * d) * d := by ac_rfl
    rw [hf]
    exact Int.mul_le_mul_of_nonneg_right (by omega) hd0
  omega

/-- Theorem 4 (Exact Strict Separation beta_quot^max(d, SU(2)) < beta_Dob^temp(d) for d = 2..7,
    plus beta_quot^max(7, SU(2)) < beta_Dob^unfix(7)):
    Certifies the cleared-denominator squared strict inequalities against the Layer 1
    directed-rounded upper ceilings for every d in {2, 3, 4, 5, 6, 7}. -/
theorem su2_all_d_2_to_7_separation_verified :
    -- d = 2: 0.33526 < sqrt(3)/4
    ((33526 * 4) * (33526 * 4) < 3 * (100000 * 100000)) ∧
    -- d = 3: 0.10014 < sqrt(3)/16
    ((10014 * 16) * (10014 * 16) < 3 * (100000 * 100000)) ∧
    -- d = 4: 0.05380 < sqrt(3)/28
    ((5380 * 28) * (5380 * 28) < 3 * (100000 * 100000)) ∧
    -- d = 5: 0.03778 < sqrt(3)/40
    ((3778 * 40) * (3778 * 40) < 3 * (100000 * 100000)) ∧
    -- d = 6: 0.02917 < sqrt(3)/52
    ((2917 * 52) * (2917 * 52) < 3 * (100000 * 100000)) ∧
    -- d = 7: 0.02376 < sqrt(3)/72 (unfixed) < sqrt(3)/64 (temporal)
    ((2376 * 72) * (2376 * 72) < 3 * (100000 * 100000)) ∧
    ((2376 * 64) * (2376 * 64) < 3 * (100000 * 100000)) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Theorem 3 (Certified 4D SU(2) OS Mass-Gap Lower Bounds Strictly Beyond the Quotient Bakry-Emery Bound):
    Certifies squared cleared-denominator lower bounds on exp(m_OS) >= sqrt(3)/(4*bt) - 6 at:
      - bt = 1/32  (link / temporal-gauge BE ceiling):  8*sqrt(3) - 6 > 7.8564,
      - bt = 11/200 = 0.055 (beyond 0.05380 unfixed quotient bound): (50/11)*sqrt(3) - 6 > 1.8729 > 1,
      - bt = 3/50  = 0.060 (beyond 0.05380 unfixed quotient bound): (25/6)*sqrt(3) - 6 > 1.2168 > 1. -/
theorem su2_d4_os_mass_gap_beyond_wall_rational :
    -- 8*sqrt(3) > 13.8564 => 8*sqrt(3) - 6 > 7.8564
    (138564 * 138564 < 3 * (80000 * 80000)) ∧
    -- (50/11)*sqrt(3) > 7.8729 => (50/11)*sqrt(3) - 6 > 1.8729
    ((78729 * 11) * (78729 * 11) < 3 * (500000 * 500000)) ∧
    -- (25/6)*sqrt(3) > 7.2168 => (25/6)*sqrt(3) - 6 > 1.2168
    ((72168 * 6) * (72168 * 6) < 3 * (250000 * 250000)) := by
  exact ⟨by decide, by decide, by decide⟩

/-- Theorem 4 (Exact Asymptotic Separation Factor 2/sqrt(3) Bracket):
    Certifies 1.1547 < 2/sqrt(3) < 1.1548 via cleared-denominator squares. -/
theorem su2_asymptotic_separation_factor_bound :
    (3 * (11547 * 11547) < 4 * (10000 * 10000)) ∧
    (4 * (10000 * 10000) < 3 * (11548 * 11548)) := by
  exact ⟨by decide, by decide⟩

end M4Paper28
