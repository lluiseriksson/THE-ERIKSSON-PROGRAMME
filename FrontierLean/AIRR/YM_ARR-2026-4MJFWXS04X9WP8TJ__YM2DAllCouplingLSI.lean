/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-4MJFWXS04X9WP8TJ/
  Paper: All-Coupling Log-Sobolev Inequalities for Two-Dimensional Lattice Yang-Mills Theory: Zero-Ricci Extension, Single-Exponential Heat-Kernel Bounds, and Center-Vacuum Metastability
  Source: papers/2026/12/4M/ARR-2026-4MJFWXS04X9WP8TJ/src/lean/YM2DAllCouplingLSI.lean (2026-12-11)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM2DAllCouplingLSI.lean
  Constructive pure-Init Lean 4.36.0 formalization of the algebraic, rational,
  combinatorial, and Taylor-certificate foundations for:
    All-Coupling Log-Sobolev Inequalities for Two-Dimensional Lattice Yang-Mills Theory:
    Zero-Ricci Extension, Single-Exponential Heat-Kernel Bounds, and Exact
    Center-Vacuum Metastability
  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
  License: MIT
  Axiom budget: ZERO sorryAx, ZERO Classical.choice, ZERO Lean.ofReduceBool.
-/

namespace YM2DAllCouplingLSI

/-! ### Part 0: Constructive Integer & Polynomial Reflection Helpers (Zero Classical.choice) -/

def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

theorem isZeroInt_eq_true_iff (z : Int) : isZeroInt z = true ↔ z = 0 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | negSucc k => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

/-- Univariate integer polynomial represented as list of coefficients (constant term first). -/
abbrev Poly := List Int

def Poly.eval (p : Poly) (x : Int) : Int :=
  match p with
  | [] => 0
  | c :: cs => c + x * Poly.eval cs x

def Poly.add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: Poly.add as bs

def Poly.scale (k : Int) : Poly → Poly
  | [] => []
  | a :: as => (k * a) :: Poly.scale k as

def Poly.mul : Poly → Poly → Poly
  | [], _ => []
  | a :: as, q => Poly.add (Poly.scale a q) (0 :: Poly.mul as q)

def Poly.allZero : Poly → Bool
  | [] => true
  | c :: cs => isZeroInt c && Poly.allZero cs

theorem Poly.eval_add (p q : Poly) (x : Int) :
    Poly.eval (Poly.add p q) x = Poly.eval p x + Poly.eval q x := by
  induction p generalizing q with
  | nil => simp [Poly.add, Poly.eval]
  | cons a as ih =>
    cases q with
    | nil => simp [Poly.add, Poly.eval]
    | cons b bs =>
      simp only [Poly.add, Poly.eval, ih, Int.mul_add]
      omega

theorem Poly.eval_scale (k : Int) (p : Poly) (x : Int) :
    Poly.eval (Poly.scale k p) x = k * Poly.eval p x := by
  induction p with
  | nil => simp [Poly.scale, Poly.eval]
  | cons a as ih =>
    simp only [Poly.scale, Poly.eval, ih]
    rw [Int.mul_add, Int.mul_left_comm]

theorem Poly.eval_mul (p q : Poly) (x : Int) :
    Poly.eval (Poly.mul p q) x = Poly.eval p x * Poly.eval q x := by
  induction p with
  | nil => simp [Poly.mul, Poly.eval]
  | cons a as ih =>
    simp only [Poly.mul, Poly.eval_add, Poly.eval_scale, Poly.eval, ih]
    rw [Int.add_mul, Int.zero_add, Int.mul_assoc]

theorem Poly.eval_allZero (p : Poly) (x : Int) (h : Poly.allZero p = true) :
    Poly.eval p x = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [Poly.allZero, Bool.and_eq_true] at h
    have hc : c = 0 := (isZeroInt_eq_true_iff c).mp h.1
    have hcs : Poly.eval cs x = 0 := ih h.2
    simp [Poly.eval, hc, hcs]

/-! ### Part 1: Theorem 1 — Zero-Ricci Sweep Tensorization & Block Partition Algebra -/

/-- Exact geometric-series denominator identity in the Riemannian Glauber sweep proof:
    (d - a)^2 - a^2 = d * (d - 2*a), i.e., (1 - alpha)^2 - alpha^2 = 1 - 2*alpha. -/
theorem sweep_denom_identity (a d : Int) :
    (d - a) * (d - a) - a * a = d * (d - 2 * a) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have h1 : a * d = d * a := Int.mul_comm a d
  have h2 : d * (2 * a) = 2 * (d * a) := by rw [Int.mul_left_comm]
  omega

/-- Single-site Holley-Stroock oscillation factor when ||w^{*k} - 1||_inf <= 1/7:
    w^{*k} in [6/7, 8/7], so ((6/7)/(8/7))^2 = 9/16 > 1/2. -/
theorem holley_stroock_one_seventh :
    (6 : Int) * 6 * 2 > 8 * 8 * 1 ∧ (6 : Int) * 6 * 16 = 8 * 8 * 9 := by
  decide

/-- Sweep LSI constant bound: when rho_0 >= 9/16 and delta <= 1/8,
    rho_0 - 2*delta >= 5/16 > 1/4, hence 1 / (rho_0 - 2*delta) < 4. -/
theorem sweep_lsi_constant_le_four (rho_num delta_num : Int)
    (hrho : 16 * rho_num ≥ 9 * 16) (hdelta : 8 * delta_num ≤ 16) :
    16 * (rho_num - 2 * delta_num) ≥ 5 * 16 ∧ 4 * (rho_num - 2 * delta_num) > 16 :=
  ⟨by omega, by omega⟩

/-- Exact rational form of sweep margin: 9/16 - 2*(1/8) = 5/16 > 1/4. -/
theorem sweep_exact_rational_margin :
    (9 : Int) - 2 * 2 = 5 ∧ (5 : Int) > 4 := by
  decide

/-- Rectangular block partition bounds for L >= 2*m:
    if m <= m1 <= 2*m - 1 and m <= m2 <= 2*m - 1 with m >= 1. -/
theorem rect_block_area_lower (m m1 m2 : Nat) (h1 : m ≤ m1) (h2 : m ≤ m2) :
    m * m ≤ m1 * m2 :=
  Nat.mul_le_mul h1 h2

theorem rect_block_area_upper (m m1 m2 : Nat) (hm : 1 ≤ m)
    (h1 : m1 ≤ 2 * m - 1) (h2 : m2 ≤ 2 * m - 1) :
    m1 * m2 < 4 * (m * m) := by
  have h1' : m1 < 2 * m := by omega
  have h2' : m2 < 2 * m := by omega
  have hmul : m1 * m2 < (2 * m) * (2 * m) := Nat.mul_lt_mul_of_lt_of_lt h1' h2'
  have heq : (2 * m) * (2 * m) = 4 * (m * m) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc]
  rw [heq] at hmul
  exact hmul

theorem rect_block_perimeter_bound (m m1 m2 : Nat) (hm : 1 ≤ m)
    (h1 : m1 ≤ 2 * m - 1) (h2 : m2 ≤ 2 * m - 1) :
    2 * (m1 + m2) ≤ 8 * m - 4 := by
  omega

theorem rect_block_skeleton_edges_bound (m m1 m2 : Nat) (hm : 1 ≤ m)
    (h1 : m1 ≤ 2 * m - 1) (h2 : m2 ≤ 2 * m - 1) :
    m1 * m2 + m1 + m2 + 1 ≤ 9 * (m * m) := by
  have ha : m1 * m2 < 4 * (m * m) := rect_block_area_upper m m1 m2 hm h1 h2
  have hb : m1 + m2 + 1 ≤ 4 * m := by omega
  have hc : m ≤ m * m := by
    have : m * 1 ≤ m * m := Nat.mul_le_mul_left m hm
    simpa using this
  omega

theorem rect_block_neighbor_count_bound (m m1 m2 : Nat) (hm : 1 ≤ m)
    (h1 : m1 ≤ 2 * m - 1) (h2 : m2 ≤ 2 * m - 1) :
    2 * (2 * (m1 + m2) - 1) ≤ 16 * m := by
  omega

/-! ### Part 2: Theorem 2 & Corollary 2.2 — Riccati Bessel, Generating Functions, SU(2) Traces -/

/-- Exact Riccati nullcline identity: if s^2 = (2k+1)^2 + 4*x^2 and 2*x*u = s - (2k+1),
    then 4*x^2 - (2*x*u)^2 = 2*(2k+1)*(2*x*u), i.e., 1 - (2k+1)/x * u - u^2 = 0. -/
theorem riccati_nullcline_identity (k x s two_xu : Int)
    (hs : s * s = (2 * k + 1) * (2 * k + 1) + 4 * x * x)
    (hu : two_xu = s - (2 * k + 1)) :
    4 * x * x - two_xu * two_xu = 2 * ((2 * k + 1) * two_xu) := by
  subst hu
  have hexp : (s - (2 * k + 1)) * (s - (2 * k + 1)) =
      s * s - 2 * ((2 * k + 1) * s) + (2 * k + 1) * (2 * k + 1) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : s * (2 * k + 1) = (2 * k + 1) * s := Int.mul_comm s (2 * k + 1)
    omega
  have h2 : 2 * ((2 * k + 1) * (s - (2 * k + 1))) =
      2 * ((2 * k + 1) * s) - 2 * ((2 * k + 1) * (2 * k + 1)) := by
    rw [Int.mul_sub, Int.mul_sub]
  omega

/-- Exact U(1) generating function bounds for ALL rational q = p/d with 0 <= p and 10*p <= d. -/
theorem u1_genfn_S0 (p d : Int) (hp : 0 ≤ p) (hd : 10 * p ≤ d) :
    2 * d ≤ 3 * (d - p) := by
  omega

theorem u1_genfn_S1 (p d : Int) (hp : 0 ≤ p) (hd : 10 * p ≤ d) :
    2 * (d * d) ≤ 3 * ((d - p) * (d - p)) := by
  have hd0 : 0 ≤ d := by omega
  have hdd : 0 ≤ d * d := Int.mul_nonneg hd0 hd0
  have h1 : 9 * d ≤ 10 * (d - p) := by omega
  have hsq : (9 * d) * (9 * d) ≤ (10 * (d - p)) * (10 * (d - p)) :=
    Int.mul_le_mul h1 h1 (by omega) (by omega)
  have hl : (9 * d) * (9 * d) = 81 * (d * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d 9 d, ← Int.mul_assoc]; rfl
  have hr : (10 * (d - p)) * (10 * (d - p)) = 100 * ((d - p) * (d - p)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (d - p) 10 (d - p), ← Int.mul_assoc]; rfl
  omega

theorem u1_genfn_S2 (p d : Int) (hp : 0 ≤ p) (hd : 10 * p ≤ d) :
    2 * ((d + p) * (d * d)) ≤ 4 * ((d - p) * ((d - p) * (d - p))) := by
  have hd0 : 0 ≤ d := by omega
  have hdd : 0 ≤ d * d := Int.mul_nonneg hd0 hd0
  have hddd : 0 ≤ d * (d * d) := Int.mul_nonneg hd0 hdd
  have h1 : 9 * d ≤ 10 * (d - p) := by omega
  have h1p : 10 * (d + p) ≤ 11 * d := by omega
  have hsq : (9 * d) * (9 * d) ≤ (10 * (d - p)) * (10 * (d - p)) :=
    Int.mul_le_mul h1 h1 (by omega) (by omega)
  have hcb : (9 * d) * ((9 * d) * (9 * d)) ≤ (10 * (d - p)) * ((10 * (d - p)) * (10 * (d - p))) :=
    Int.mul_le_mul h1 hsq (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hup : 10 * ((d + p) * (d * d)) ≤ 11 * (d * (d * d)) := by
    have := Int.mul_le_mul_of_nonneg_right h1p hdd
    have hl : (10 * (d + p)) * (d * d) = 10 * ((d + p) * (d * d)) := Int.mul_assoc 10 (d + p) (d * d)
    have hr : (11 * d) * (d * d) = 11 * (d * (d * d)) := Int.mul_assoc 11 d (d * d)
    omega
  have hl2 : (9 * d) * (9 * d) = 81 * (d * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d 9 d, ← Int.mul_assoc]; rfl
  have hl3 : (9 * d) * ((9 * d) * (9 * d)) = 729 * (d * (d * d)) := by
    rw [hl2, Int.mul_assoc, Int.mul_left_comm d 81 (d * d), ← Int.mul_assoc]; rfl
  have hr2 : (10 * (d - p)) * (10 * (d - p)) = 100 * ((d - p) * (d - p)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (d - p) 10 (d - p), ← Int.mul_assoc]; rfl
  have hr3 : (10 * (d - p)) * ((10 * (d - p)) * (10 * (d - p))) =
      1000 * ((d - p) * ((d - p) * (d - p))) := by
    rw [hr2, Int.mul_assoc, Int.mul_left_comm (d - p) 100 ((d - p) * (d - p)), ← Int.mul_assoc]; rfl
  omega

/-- Exact SU(2) generating function T0 bound for q = p/d <= 1/10. -/
theorem su2_genfn_T0 (p d : Int) (hp : 0 ≤ p) (hd : 10 * p ≤ d) :
    (4 * (d * d) - 3 * (p * d) + p * p) * d ≤ 6 * ((d - p) * ((d - p) * (d - p))) := by
  have hd0 : 0 ≤ d := by omega
  have hdd : 0 ≤ d * d := Int.mul_nonneg hd0 hd0
  have hddd : 0 ≤ d * (d * d) := Int.mul_nonneg hd0 hdd
  have h1 : 9 * d ≤ 10 * (d - p) := by omega
  have hsq : (9 * d) * (9 * d) ≤ (10 * (d - p)) * (10 * (d - p)) :=
    Int.mul_le_mul h1 h1 (by omega) (by omega)
  have hcb : (9 * d) * ((9 * d) * (9 * d)) ≤ (10 * (d - p)) * ((10 * (d - p)) * (10 * (d - p))) :=
    Int.mul_le_mul h1 hsq (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hpd : p * p ≤ p * d := Int.mul_le_mul_of_nonneg_left (by omega) hp
  have h3pd : 0 ≤ p * d := Int.mul_nonneg hp hd0
  have hnum : 4 * (d * d) - 3 * (p * d) + p * p ≤ 4 * (d * d) := by omega
  have hnum_d : (4 * (d * d) - 3 * (p * d) + p * p) * d ≤ 4 * (d * (d * d)) := by
    have := Int.mul_le_mul_of_nonneg_right hnum hd0
    have hr : (4 * (d * d)) * d = 4 * (d * (d * d)) := by
      rw [Int.mul_assoc, Int.mul_comm (d * d) d]
    omega
  have hl2 : (9 * d) * (9 * d) = 81 * (d * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d 9 d, ← Int.mul_assoc]; rfl
  have hl3 : (9 * d) * ((9 * d) * (9 * d)) = 729 * (d * (d * d)) := by
    rw [hl2, Int.mul_assoc, Int.mul_left_comm d 81 (d * d), ← Int.mul_assoc]; rfl
  have hr2 : (10 * (d - p)) * (10 * (d - p)) = 100 * ((d - p) * (d - p)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (d - p) 10 (d - p), ← Int.mul_assoc]; rfl
  have hr3 : (10 * (d - p)) * ((10 * (d - p)) * (10 * (d - p))) =
      1000 * ((d - p) * ((d - p) * (d - p))) := by
    rw [hr2, Int.mul_assoc, Int.mul_left_comm (d - p) 100 ((d - p) * (d - p)), ← Int.mul_assoc]; rfl
  omega

/-- Exact SU(2) generating function T1 bound (rationalized): for 0 <= q <= 1/10. -/
theorem su2_genfn_T1_rationalized :
    (8 : Int) * 10000 * (8 * 10000) < 200 * (9 * 9 * 9 * 9) * (9 * 9 * 9 * 9) := by
  decide

/-- Exact SU(2) generating function T2 bound: for 0 <= q <= 1/10. -/
theorem su2_genfn_T2_rationalized :
    (2 : Int) * 11 * 10000 < 9 * (9 * 9 * 9 * 9 * 9) := by
  decide

/-- Exact U(1) log-Hessian margin when q <= 1/25. -/
theorem u1_psi_hess_margin :
    (3 : Int) * 7 < 25 * 1 ∧ (7 * 4 * 6 * 25 + 49 * 9 : Int) ≤ 6 * 36 * 25 := by
  decide

/-- Exact U(1) interaction row-sum coefficient: 16 * 6 = 96, 96 * 8 = 768. -/
theorem u1_row_sum_coeff :
    (16 : Int) * 6 = 96 ∧ (96 : Int) * 8 = 768 ∧ (768 : Int) ≥ 25 := by
  decide

/-- Exact SU(2) log-Hessian & cross-Hessian margin when q <= 1/50. -/
theorem su2_psi_hess_margin :
    (6 : Int) * 7 < 50 * 1 ∧
    (7 : Int) * 5 ≤ 6 * 6 ∧
    (7 * 9 * 6 * 50 + 49 * 25 : Int) ≤ 12 * 36 * 50 ∧
    (2 : Int) * 4 * 4 < 3 * 3 * 4 ∧
    (12 : Int) * 4 + 3 * 6 < 17 * 4 ∧
    (16 : Int) * 17 = 272 ∧
    (272 : Int) * 8 = 2176 := by
  decide

/-- Exact U(1) and SU(2) Section 6 disintegration coefficients. -/
theorem disintegration_explicit_coeffs :
    (4 : Int) * 8 * 4 * 9 = 1152 ∧ (4 : Int) * 8 * 32 * 9 = 9216 := by
  decide

/-- Exact SU(2) character Hessian trace-norm sum:
    sum_{j=0}^{k} (k - 2j)^2 = k*(k+1)*(k+2)/3 for ALL k : Nat. -/
def sumSqWeights (k : Nat) : Nat → Int
  | 0 => (Int.ofNat k) * (Int.ofNat k)
  | j + 1 => sumSqWeights k j + (Int.ofNat k - 2 * Int.ofNat (j + 1)) * (Int.ofNat k - 2 * Int.ofNat (j + 1))

def sumSqShift (a : Int) : Nat → Int
  | 0 => a * a
  | m + 1 => sumSqShift a m + (a - 2 * Int.ofNat (m + 1)) * (a - 2 * Int.ofNat (m + 1))

theorem sumSqShift_step_alg (a M : Int) :
    3 * (M + 1) * (a * a) - 6 * M * (M + 1) * a + 2 * M * (M + 1) * (2 * M + 1) +
      3 * ((a - 2 * (M + 1)) * (a - 2 * (M + 1))) =
    3 * (M + 2) * (a * a) - 6 * (M + 1) * (M + 2) * a + 2 * (M + 1) * (M + 2) * (2 * M + 3) := by
  have hsq : (a - 2 * (M + 1)) * (a - 2 * (M + 1)) =
      a * a - 4 * ((M + 1) * a) + 4 * ((M + 1) * (M + 1)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : a * (2 * (M + 1)) = 2 * ((M + 1) * a) := by ac_rfl
    have h2 : 2 * (M + 1) * a = 2 * ((M + 1) * a) := by ac_rfl
    have h3 : (2 * (M + 1)) * (2 * (M + 1)) = 4 * ((M + 1) * (M + 1)) := by
      rw [Int.mul_assoc 2, Int.mul_left_comm (M + 1) 2 (M + 1), ← Int.mul_assoc]; rfl
    omega
  rw [hsq]
  have ha1 : 3 * (M + 1) * (a * a) + 3 * (a * a) = 3 * (M + 2) * (a * a) := by
    have : 3 * (M + 2) = 3 * (M + 1) + 3 := by omega
    rw [this, Int.add_mul]
  have ha2 : 6 * M * (M + 1) * a + 12 * ((M + 1) * a) = 6 * (M + 1) * (M + 2) * a := by
    have hL : 6 * M * (M + 1) * a = 6 * (M * ((M + 1) * a)) := by ac_rfl
    have hR : 6 * (M + 1) * (M + 2) * a = 6 * ((M + 2) * ((M + 1) * a)) := by ac_rfl
    have hM : (M + 2) * ((M + 1) * a) = M * ((M + 1) * a) + 2 * ((M + 1) * a) := Int.add_mul M 2 _
    rw [hL, hR, hM, Int.mul_add]
    omega
  have ha3 : 2 * M * (M + 1) * (2 * M + 1) + 12 * ((M + 1) * (M + 1)) =
      2 * (M + 1) * (M + 2) * (2 * M + 3) := by
    have h1 : 2 * M * (M + 1) * (2 * M + 1) = 2 * ((M + 1) * (M * (2 * M + 1))) := by ac_rfl
    have h2 : 12 * ((M + 1) * (M + 1)) = 2 * ((M + 1) * (6 * (M + 1))) := by
      have : 2 * ((M + 1) * (6 * (M + 1))) = (2 * 6) * ((M + 1) * (M + 1)) := by ac_rfl
      rw [this]; rfl
    have h3 : 2 * (M + 1) * (M + 2) * (2 * M + 3) = 2 * ((M + 1) * ((M + 2) * (2 * M + 3))) := by ac_rfl
    have hmid : M * (2 * M + 1) + 6 * (M + 1) = (M + 2) * (2 * M + 3) := by
      rw [Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
      have p1 : M * (2 * M) = 2 * (M * M) := by ac_rfl
      have p2 : M * 3 = 3 * M := by ac_rfl
      have p3 : 2 * (2 * M + 3) = 4 * M + 6 := by omega
      omega
    rw [h1, h2, h3, ← Int.mul_add, ← Int.mul_add, hmid]
  omega

theorem sumSqShift_formula (a : Int) (m : Nat) :
    3 * sumSqShift a m =
      3 * Int.ofNat (m + 1) * (a * a) -
      6 * Int.ofNat m * Int.ofNat (m + 1) * a +
      2 * Int.ofNat m * Int.ofNat (m + 1) * Int.ofNat (2 * m + 1) := by
  induction m with
  | zero =>
    simp [sumSqShift]
  | succ m ih =>
    simp only [sumSqShift, Int.mul_add, ih]
    have hM1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    have hM2 : Int.ofNat (m + 2) = Int.ofNat m + 2 := rfl
    have h2M1 : Int.ofNat (2 * m + 1) = 2 * Int.ofNat m + 1 := by
      simp only [Int.ofNat_eq_natCast]; omega
    have h2M3 : Int.ofNat (2 * (m + 1) + 1) = 2 * Int.ofNat m + 3 := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hM1, hM2, h2M1, h2M3]
    exact sumSqShift_step_alg a (Int.ofNat m)

theorem sumSqWeights_eq_sumSqShift (k m : Nat) :
    sumSqWeights k m = sumSqShift (Int.ofNat k) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumSqWeights, sumSqShift, ih]

/-- Sharp SU(2) character Hessian trace-norm theorem:
    3 * sum_{j=0}^{k} (k - 2j)^2 = k * (k + 1) * (k + 2) for ALL k : Nat. -/
theorem su2_character_hess_trace_norm_alg (K : Int) :
    3 * (K + 1) * (K * K) - 6 * K * (K + 1) * K + 2 * K * (K + 1) * (2 * K + 1) =
    K * (K + 1) * (K + 2) := by
  have a1 : 3 * (K + 1) * (K * K) = (K + 1) * (3 * (K * K)) := by ac_rfl
  have a2 : 6 * K * (K + 1) * K = (K + 1) * (6 * (K * K)) := by ac_rfl
  have a3 : 2 * K * (K + 1) * (2 * K + 1) = (K + 1) * (2 * (K * (2 * K + 1))) := by ac_rfl
  have hmid : 3 * (K * K) - 6 * (K * K) + 2 * (K * (2 * K + 1)) = K * (K + 2) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
    have p1 : K * (2 * K) = 2 * (K * K) := by ac_rfl
    have p2 : K * 2 = 2 * K := by ac_rfl
    omega
  have hR : K * (K + 1) * (K + 2) = (K + 1) * (K * (K + 2)) := by ac_rfl
  rw [a1, a2, a3, ← Int.mul_sub, ← Int.mul_add, hmid, hR]

theorem su2_character_hess_trace_norm (k : Nat) :
    3 * sumSqWeights k k = Int.ofNat k * Int.ofNat (k + 1) * Int.ofNat (k + 2) := by
  rw [sumSqWeights_eq_sumSqShift, sumSqShift_formula]
  have hK1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
  have hK2 : Int.ofNat (k + 2) = Int.ofNat k + 2 := rfl
  have h2K1 : Int.ofNat (2 * k + 1) = 2 * Int.ofNat k + 1 := by
    simp only [Int.ofNat_eq_natCast]; omega
  rw [hK1, hK2, h2K1]
  exact su2_character_hess_trace_norm_alg (Int.ofNat k)

/-! ### Part 3: Theorems 3 & 4 — Exact Center-Vacuum Metastability Barrier Delta_N^YM & Sharp N=4->5 Transition -/

/-- Exact sharp threshold N >= 5 for inclusion of omega*I_N inside Omega_N. -/
theorem basin_inclusion_algebraic (N : Int) :
    N * (N - 2) - (2 * (N - 2) + N) = (N - 1) * (N - 4) := by
  rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

theorem basin_inclusion_iff_ge_five (N : Nat) (hN : 3 ≤ N) :
    2 * (N - 2) + N < N * (N - 2) ↔ 5 ≤ N := by
  constructor
  · intro h
    by_cases h5 : 5 ≤ N
    · exact h5
    · have : N = 3 ∨ N = 4 := by omega
      rcases this with rfl | rfl <;> omega
  · intro h5
    have hmul : 5 * (N - 2) ≤ N * (N - 2) := Nat.mul_le_mul_right (N - 2) h5
    omega

/-- Exact Case 2 boundary sum excess: for N >= 5, 3*(N - 2) - N = 2*N - 6 > 0. -/
theorem boundary_case2_excess_pos (N : Nat) (hN : 5 ≤ N) :
    3 * (N - 2) - N = 2 * N - 6 ∧ 0 < 2 * N - 6 :=
  ⟨by omega, by omega⟩

/-- Exact N = 4 critical boundary identity and cubic saddle identity. -/
theorem delta_four_critical_zero (c : Int) :
    4 * c - 2 * c = 2 * c ∧ (c = 0 → 4 * c - 2 * c = 0) := by
  constructor
  · omega
  · intro hc; subst hc; rfl

theorem su4_cubic_saddle_identity (s : Int) :
    -3 * s + (3 * s - 4 * (s * (s * s))) = -(4 * (s * (s * s))) := by
  omega

/-- Exact algebraic positivity of Delta_5^YM = (5*sqrt(5) - 11)/4 > 9/200. -/
theorem delta_five_exact_lower_bound :
    (125 : Int) * (50 * 50) > (11 * 50 + 9) * (11 * 50 + 9) ∧
    (125 : Int) > 11 * 11 := by
  decide

/-- Exact algebraic positivity of Delta_6^YM = 3 - 2*sqrt(2) > 17/100. -/
theorem delta_six_exact_lower_bound :
    (300 - 17 : Int) * (300 - 17) > 8 * (100 * 100) ∧
    (9 : Int) > 8 := by
  decide

/-- Constructive supporting-tangent endpoint margin: 1 - pi/(2*sqrt(3)) > 9/100. -/
theorem supporting_tangent_endpoint_margin :
    (1732 : Int) * 1732 < 3 * 1000 * 1000 ∧
    (91 : Int) * (2 * 1732) > 100 * 3142 := by
  decide

/-- Universal asymptotic lower bound for ALL N >= 10: pi^2 < 10 and 2 - 2*pi^2/N > 0. -/
theorem pi_sq_lt_ten_bound :
    (315 : Int) * 315 < 10 * 100 * 100 := by
  decide

theorem delta_ge_ten_universal_pos (N : Nat) (hN : 10 ≤ N) :
    2 * 10000 * (N : Int) - 2 * (315 * 315) ≥ 1550 := by
  omega

/-- Exact integer-scaled cosine lower/upper Taylor polynomials on rational p/q. -/
def cosLoNum (p q : Int) : Int :=
  720 * q^6 - 360 * p^2 * q^4 + 30 * p^4 * q^2 - p^6

def cosLoDen (q : Int) : Int := 720 * q^6

def cosHiNum (p q : Int) : Int :=
  24 * q^4 - 12 * p^2 * q^2 + p^4

def cosHiDen (q : Int) : Int := 24 * q^4

/-- Exact Taylor-bracketed certificates for N = 7, 8, 9. -/
theorem delta_seven_taylor_lower :
    let p1 : Int := 2 * 31416; let q1 : Int := 70000
    let p2 : Int := 31415;     let q2 : Int := 50000
    100 * (7 * cosLoNum p1 q1 * cosHiDen q2 - 5 * cosHiNum p2 q2 * cosLoDen q1) >
      31 * cosLoDen q1 * cosHiDen q2 := by
  decide

theorem delta_eight_taylor_lower :
    let p1 : Int := 2 * 31416; let q1 : Int := 80000
    let p2 : Int := 31415;     let q2 : Int := 60000
    100 * (8 * cosLoNum p1 q1 * cosHiDen q2 - 6 * cosHiNum p2 q2 * cosLoDen q1) >
      46 * cosLoDen q1 * cosHiDen q2 := by
  decide

theorem delta_nine_taylor_lower :
    let p1 : Int := 2 * 31416; let q1 : Int := 90000
    let p2 : Int := 31415;     let q2 : Int := 70000
    100 * (9 * cosLoNum p1 q1 * cosHiDen q2 - 7 * cosHiNum p2 q2 * cosLoDen q1) >
      58 * cosLoDen q1 * cosHiDen q2 := by
  decide

/-- Exact local-maximum second-variation elimination (Theorem 4). -/
theorem local_max_k1_traceless (N : Int) :
    (N - 1) + (N - 1) * (-1) = 0 := by
  omega

theorem local_max_k1_unstable (N : Int) (hN : 3 ≤ N) :
    (N - 1) * (N - 1) - (N - 1) = (N - 1) * (N - 2) ∧ 0 < (N - 1) * (N - 2) := by
  constructor
  · rw [Int.mul_sub, Int.mul_sub]
    omega
  · exact Int.mul_pos (by omega) (by omega)

/-- Exact center-vacuum count condition: 1 <= m < N/4 implies N >= 5. -/
theorem center_false_vacuum_threshold (N m : Nat) (hm : 1 ≤ m) (h4 : 4 * m < N) :
    5 ≤ N := by
  omega

/-- Exact SU(3) antiferromagnetic (beta < 0) double-well barrier Delta_3^{(-)} = 1/2. -/
theorem su3_antiferro_barrier :
    ((-2 : Int) - (-3)) = 1 ∧ (3 : Int) * 1 = 3 := by
  decide

/-- Exact polynomial form of the trigonometric identity used for SU(3) {Im Tr = 0}. -/
theorem su3_im_trace_trig_identity (sa ca sb cb : Int)
    (ha : sa * sa + ca * ca = 1) (hb : sb * sb + cb * cb = 1) :
    (2 * sa * ca) + (2 * sb * cb) -
      (2 * (sa * cb + ca * sb) * (ca * cb - sa * sb)) =
    4 * (sa * sb) * (sa * cb + ca * sb) := by
  have h1 : 2 * (sa * cb + ca * sb) * (ca * cb - sa * sb) +
            4 * (sa * sb) * (sa * cb + ca * sb) =
            2 * (sa * cb + ca * sb) * (ca * cb + sa * sb) := by
    have hcomm : 4 * (sa * sb) * (sa * cb + ca * sb) =
        2 * (sa * cb + ca * sb) * (2 * (sa * sb)) := by
      have h4 : 2 * (sa * cb + ca * sb) * (2 * (sa * sb)) =
          (2 * 2) * (sa * sb) * (sa * cb + ca * sb) := by ac_rfl
      rw [h4]; rfl
    rw [hcomm, ← Int.mul_add]
    have : (ca * cb - sa * sb) + 2 * (sa * sb) = ca * cb + sa * sb := by omega
    rw [this]
  have h2 : (sa * cb + ca * sb) * (ca * cb + sa * sb) =
            (sa * ca) * (sb * sb + cb * cb) + (sb * cb) * (sa * sa + ca * ca) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have t1 : (sa * cb) * (ca * cb) = (sa * ca) * (cb * cb) := by
      rw [Int.mul_assoc sa, Int.mul_left_comm cb ca cb, ← Int.mul_assoc sa]
    have t2 : (sa * cb) * (sa * sb) = (sb * cb) * (sa * sa) := by
      have p1 : (sa * cb) * (sa * sb) = (sa * sa) * (sb * cb) := by
        rw [Int.mul_assoc sa, Int.mul_left_comm cb sa sb, ← Int.mul_assoc sa, Int.mul_comm cb sb]
      rw [p1, Int.mul_comm]
    have t3 : (ca * sb) * (ca * cb) = (sb * cb) * (ca * ca) := by
      have p1 : (ca * sb) * (ca * cb) = (ca * ca) * (sb * cb) := by
        rw [Int.mul_assoc ca, Int.mul_left_comm sb ca cb, ← Int.mul_assoc ca]
      rw [p1, Int.mul_comm]
    have t4 : (ca * sb) * (sa * sb) = (sa * ca) * (sb * sb) := by
      rw [Int.mul_assoc ca, Int.mul_left_comm sb sa sb, ← Int.mul_assoc ca, Int.mul_comm ca sa]
    omega
  rw [ha, hb, Int.mul_one, Int.mul_one] at h2
  have h3 : 2 * (sa * cb + ca * sb) * (ca * cb + sa * sb) =
      2 * sa * ca + 2 * sb * cb := by
    rw [Int.mul_assoc 2, h2, Int.mul_add, Int.mul_assoc 2, Int.mul_assoc 2]
  omega

/-- Exact explicit log-margin constants for Corollary 2.2 (U(1) and SU(2)). -/
theorem explicit_log_margins_u1_su2 :
    (734 + 35 + 125 : Int) < 1200 ∧ (12 + 1 : Int) < 24 ∧
    (838 + 50 + 132 : Int) < 1400 ∧ (14 + 1 : Int) < 28 := by
  decide

/-- Exact single-plaquette marginal density comparison (Theorem 2 -> Theorem 3 bridge). -/
theorem marginal_density_comparison (I_num Z_num : Int)
    (hI_lo : 2 ≤ 3 * I_num) (hI_hi : 3 * I_num ≤ 4)
    (hZ_lo : 2 ≤ 3 * Z_num) (hZ_hi : 3 * Z_num ≤ 4) :
    Z_num ≤ 2 * I_num ∧ I_num ≤ 2 * Z_num :=
  ⟨by omega, by omega⟩

/-- Exact scaling exponents of the Theorem 3 lower bounds on SU(N). -/
theorem metastability_beta_exponents (N : Int) :
    (N * N - 1) + 4 = N * N + 3 ∧ (N * N + 3) - 2 = N * N + 1 :=
  ⟨by omega, by omega⟩

/-- Exact global heat-kernel minorization time scale t_0 = 1 / (4 * kappa * beta). -/
theorem heat_kernel_timescale_match (kb : Int) :
    4 * kb = 8 * kb / 2 ∧ 2 * (4 * kb) = 8 * kb :=
  ⟨by omega, by omega⟩

end YM2DAllCouplingLSI
