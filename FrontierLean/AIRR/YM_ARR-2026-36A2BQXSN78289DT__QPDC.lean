/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-36A2BQXSN78289DT/
  Paper: Schur-Weyl Frobenius Collapse, SU(r)-Twirl Beta-Moment Bounds, and Complete Rank-Two Rectangular Resolution of the Quadratic Permanental Dominance Conjecture
  Source: papers/2026/12/36/ARR-2026-36A2BQXSN78289DT/src/lean/QPDC.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Exact pure-Init Lean 4.36.0 formalization for pc-main Helium C1 v2.
  Scope (explicitly calibrated, fixes UMO-3):
    - Formalizes the exact algebraic n=2 QPDC bounds over Int and GInt (Z[i]),
    - Formalizes the exact algebraic m=2 (n=4, rank 2) character-elimination
      identity per(A) - imm_{(2,2)}(A) = 6*(T - 2*a_e) and eigenvalue
      Cauchy-Schwarz inequality 2*(l1^2 + l2^2) >= (l1 + l2)^2,
    - Formalizes the exact polynomial inequalities pointwise_separation_nonneg
      and hook_dim_factor_ge,
    - Formalizes the exact integer/rational arithmetic side conditions
      (including the FIXED 10000^6 exponent in m3_regime1_exact).
  Analytic Haar/Schur-Weyl theorems and Python interval covers are NOT
  claimed as formalized in Lean.

  Zero Mathlib imports, zero sorry, zero native_decide, zero custom axioms.
-/

namespace QPDCHeliumV2

/-- Helper: x * x ≥ 0 for all Int x (pure Init). -/
theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  match x with
  | Int.ofNat n => exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | Int.negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      simp [Int.negSucc_mul_negSucc]
    rw [h]
    exact Int.natCast_nonneg _

/-- Helper: (X + Y)^2 - (X - Y)^2 = 4 * X * Y for all Int X, Y. -/
theorem sq_add_sub_sq_sub (X Y : Int) :
    (X + Y) * (X + Y) - (X - Y) * (X - Y) = 4 * X * Y := by
  have h1 : (X + Y) * (X + Y) = X * X + 2 * (X * Y) + Y * Y := by
    simp [Int.mul_add, Int.mul_comm]; omega
  have h2 : (X - Y) * (X - Y) = X * X - 2 * (X * Y) + Y * Y := by
    simp [Int.mul_sub, Int.mul_comm]; omega
  rw [h1, h2]
  have h3 : 4 * X * Y = 4 * (X * Y) := Int.mul_assoc 4 X Y
  omega

/-- Helper: for X, Y ≥ 0, (X - Y)^2 ≤ (X + Y)^2. -/
theorem sq_sub_le_sq_add (X Y : Int) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (X - Y) * (X - Y) ≤ (X + Y) * (X + Y) := by
  have hid := sq_add_sub_sq_sub X Y
  have hnn : 0 ≤ 4 * X * Y := Int.mul_nonneg (Int.mul_nonneg (by omega) hX) hY
  omega

/-- Gaussian integers Z[i]. -/
structure GInt where
  re : Int
  im : Int
deriving DecidableEq, Repr

def GInt.add (x y : GInt) : GInt := ⟨x.re + y.re, x.im + y.im⟩
def GInt.mul (x y : GInt) : GInt := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def GInt.conj (x : GInt) : GInt := ⟨x.re, -x.im⟩
def GInt.normSq (x : GInt) : Int := x.re * x.re + x.im * x.im

theorem gInt_normSq_nonneg (x : GInt) : 0 ≤ x.normSq := by
  unfold GInt.normSq
  exact Int.add_nonneg (int_mul_self_nonneg x.re) (int_mul_self_nonneg x.im)

/-- Real n = 2 Gram matrix det(A)^2 ≤ per(A)^2 and det(A) = det(U)^2. -/
def gram2Real (a b c d : Int) : Int × Int × Int :=
  (a * a + b * b, a * c + b * d, c * c + d * d)

theorem qpdc_n2_real_det_eq_sq (a b c d : Int) :
    let (a11, a12, a22) := gram2Real a b c d
    a11 * a22 - a12 * a12 = (a * d - b * c) * (a * d - b * c) := by
  simp only [gram2Real]
  simp [Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
  omega

theorem qpdc_n2_real_bound (a b c d : Int) :
    let (a11, a12, a22) := gram2Real a b c d
    let per := a11 * a22 + a12 * a12
    let imm := a11 * a22 - a12 * a12
    imm * imm ≤ per * per := by
  simp only [gram2Real]
  have hX : 0 ≤ (a * a + b * b) * (c * c + d * d) :=
    Int.mul_nonneg (Int.add_nonneg (int_mul_self_nonneg a) (int_mul_self_nonneg b))
                   (Int.add_nonneg (int_mul_self_nonneg c) (int_mul_self_nonneg d))
  exact sq_sub_le_sq_add _ _ hX (int_mul_self_nonneg _)

/-- Complex n = 2 Hermitian PSD Gram matrix over Z[i]: det(A)^2 ≤ per(A)^2. -/
theorem qpdc_n2_complex_bound (u11 u12 u21 u22 : GInt) :
    let a11 := u11.normSq + u12.normSq
    let a22 := u21.normSq + u22.normSq
    let a12 := GInt.add (GInt.mul u11 u21.conj) (GInt.mul u12 u22.conj)
    let per := a11 * a22 + a12.normSq
    let imm := a11 * a22 - a12.normSq
    imm * imm ≤ per * per := by
  dsimp only
  have hX : 0 ≤ (u11.normSq + u12.normSq) * (u21.normSq + u22.normSq) :=
    Int.mul_nonneg (Int.add_nonneg (gInt_normSq_nonneg u11) (gInt_normSq_nonneg u12))
                   (Int.add_nonneg (gInt_normSq_nonneg u21) (gInt_normSq_nonneg u22))
  exact sq_sub_le_sq_add _ _ hX (gInt_normSq_nonneg _)

/-- Self-contained m = 2 (n = 4, rank 2) algebraic character elimination (fixes UMO-1):
    If det(A) = a_e - T + V + C - F = 0 and imm_{(2,1,1)}(A) = 3*a_e - T - V + F = 0,
    then per(A) - imm_{(2,2)}(A) = 6 * (T - 2 * a_e). -/
theorem m2_per_sub_imm_identity (ae T V C F : Int)
    (hdet : ae - T + V + C - F = 0)
    (h211 : 3 * ae - T - V + F = 0) :
    (ae + T + V + C + F) - (2 * ae + 2 * V - C) = 6 * (T - 2 * ae) := by
  omega

/-- Two-eigenvalue Cauchy-Schwarz for m = 2: 2*(l1^2 + l2^2) ≥ (l1 + l2)^2. -/
theorem m2_cauchy_schwarz_rank2 (l1 l2 : Int) :
    (l1 + l2) * (l1 + l2) ≤ 2 * (l1 * l1 + l2 * l2) := by
  have hnn : 0 ≤ (l1 - l2) * (l1 - l2) := int_mul_self_nonneg (l1 - l2)
  have hid : 2 * (l1 * l1 + l2 * l2) - (l1 + l2) * (l1 + l2) = (l1 - l2) * (l1 - l2) := by
    simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_comm]; omega
  omega

/-- Pointwise separation inequality for Theorem 3.3 (Lieb-MacMahon):
    (1 + t)^2 * (1 - s^2) - (1 - t^2) * (1 + s)^2 = 2*(1+t)*(1+s)*(t-s) ≥ 0. -/
theorem pointwise_separation_identity (t s : Int) :
    (1 + t) * (1 + t) * (1 - s * s) - (1 - t * t) * (1 + s) * (1 + s)
    = 2 * (1 + t) * (1 + s) * (t - s) := by
  have h1 : (1 + t) * (1 + t) * (1 - s * s)
      = 1 + 2 * t + t * t - s * s - 2 * (t * (s * s)) - t * (t * (s * s)) := by
    rw [Int.mul_sub, Int.mul_one]
    have ha : (1 + t) * (1 + t) = 1 + 2 * t + t * t := by
      simp [Int.mul_add, Int.mul_comm]; omega
    rw [ha]
    simp [Int.add_mul, Int.mul_assoc]
    have hc : 2 * t * (s * s) = 2 * (t * (s * s)) := Int.mul_assoc 2 t (s * s)
    omega
  have h2 : (1 - t * t) * (1 + s) * (1 + s)
      = 1 + 2 * s + s * s - t * t - 2 * (s * (t * t)) - t * (t * (s * s)) := by
    rw [show (1 - t * t) * (1 + s) * (1 + s) = (1 + s) * (1 + s) * (1 - t * t) by
      simp [Int.mul_comm, Int.mul_assoc]]
    rw [Int.mul_sub, Int.mul_one]
    have ha : (1 + s) * (1 + s) = 1 + 2 * s + s * s := by
      simp [Int.mul_add, Int.mul_comm]; omega
    rw [ha]
    simp [Int.add_mul, Int.mul_assoc]
    have hc : s * (s * (t * t)) = t * (t * (s * s)) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    omega
  have hd : 2 * (1 + t) * (1 + s) * (t - s)
      = 2 * t - 2 * s + 2 * (t * t) - 2 * (s * s) + 2 * (s * (t * t)) - 2 * (t * (s * s)) := by
    have ha : (1 + s) * (t - s) = t - s + t * s - s * s := by
      rw [Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_comm s t]; omega
    rw [show 2 * (1 + t) * (1 + s) * (t - s) = 2 * ((1 + t) * ((1 + s) * (t - s))) by
      simp [Int.mul_assoc]]
    rw [ha, Int.add_mul, Int.one_mul]
    simp [Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
    omega
  rw [h1, h2, hd]; omega

theorem pointwise_separation_nonneg (t s : Int) (hs : 0 ≤ s) (hst : s ≤ t) :
    (1 - t * t) * (1 + s) * (1 + s) ≤ (1 + t) * (1 + t) * (1 - s * s) := by
  have hid := pointwise_separation_identity t s
  have hnn : 0 ≤ 2 * (1 + t) * (1 + s) * (t - s) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
  omega

/-- Hook-dimension monotonicity factor: (r*k + r)*(k + j) ≤ (r*k + j)*(k + r). -/
theorem hook_dim_factor_identity (r k j : Int) :
    (r * k + j) * (k + r) - (r * k + r) * (k + j) = (r - 1) * (r - j) * k := by
  simp [Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]; omega

theorem hook_dim_factor_ge (r k j : Int) (hr : 1 ≤ r) (hjr : j ≤ r) (hk : 0 ≤ k) :
    (r * k + r) * (k + j) ≤ (r * k + j) * (k + r) := by
  have hid := hook_dim_factor_identity r k j
  have hnn : 0 ≤ (r - 1) * (r - j) * k :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hk
  omega

/-- Arithmetic side-check: induction step e_up^4 * (2/7) < 16 for m ≥ 10. -/
theorem m_ge_10_induction_step_exact :
    (27183 : Nat) ^ 4 * 2 < 16 * 7 * (10000 : Nat) ^ 4 := by
  decide

/-- Arithmetic side-check: e_up < 3 and 3^2 ≤ 9 for r ≥ 9. -/
theorem universal_r_ge_9_exact :
    (27183 : Nat) < 3 * 10000 ∧ (3 : Nat) * 3 ≤ 9 := by
  decide

/-- Arithmetic side-check: rational lower bounds on sqrt(C_m) for m = 2..10. -/
theorem sqrt_catalan_bounds_exact :
    (1414 : Nat) ^ 2 < 2 * 1000 ^ 2 ∧
    (2236 : Nat) ^ 2 < 5 * 1000 ^ 2 ∧
    (3741 : Nat) ^ 2 < 14 * 1000 ^ 2 ∧
    (6480 : Nat) ^ 2 < 42 * 1000 ^ 2 ∧
    (11489 : Nat) ^ 2 < 132 * 1000 ^ 2 ∧
    (20712 : Nat) ^ 2 < 429 * 1000 ^ 2 ∧
    (37815 : Nat) ^ 2 < 1430 * 1000 ^ 2 ∧
    (69728 : Nat) ^ 2 < 4862 * 1000 ^ 2 ∧
    (129599 : Nat) ^ 2 < 16796 * 1000 ^ 2 := by
  decide

/-- FIXED arithmetic side-check (UMO-3a): 10000^6 (NOT 10000^24)!
    144 * (309/1600) * (27183/10000)^6 ≤ (2236/1000) * 5040. -/
theorem m3_regime1_exact :
    144 * 309 * (27183 : Nat) ^ 6 * 1000 ≤ 2236 * 5040 * 1600 * (10000 : Nat) ^ 6 := by
  decide

/-- Arithmetic side-check: base case m = 10 of rank-2 QPDC. -/
theorem m10_base_case_exact :
    (27183 : Nat) ^ 20 * 1000 < 21 * 184756 * 129599 * (10000 : Nat) ^ 20 := by
  decide

/-- Arithmetic side-check: un-symmetrized Poisson-Jensen integral at octahedron = 225/16. -/
theorem poisson_jensen_octahedron_exact :
    5040 * 20 * 16 = 225 * 1024 * 7 := by
  decide

end QPDCHeliumV2

#print axioms QPDCHeliumV2.int_mul_self_nonneg
#print axioms QPDCHeliumV2.sq_add_sub_sq_sub
#print axioms QPDCHeliumV2.sq_sub_le_sq_add
#print axioms QPDCHeliumV2.gInt_normSq_nonneg
#print axioms QPDCHeliumV2.qpdc_n2_real_det_eq_sq
#print axioms QPDCHeliumV2.qpdc_n2_real_bound
#print axioms QPDCHeliumV2.qpdc_n2_complex_bound
#print axioms QPDCHeliumV2.m2_per_sub_imm_identity
#print axioms QPDCHeliumV2.m2_cauchy_schwarz_rank2
#print axioms QPDCHeliumV2.pointwise_separation_identity
#print axioms QPDCHeliumV2.pointwise_separation_nonneg
#print axioms QPDCHeliumV2.hook_dim_factor_identity
#print axioms QPDCHeliumV2.hook_dim_factor_ge
#print axioms QPDCHeliumV2.m_ge_10_induction_step_exact
#print axioms QPDCHeliumV2.universal_r_ge_9_exact
#print axioms QPDCHeliumV2.sqrt_catalan_bounds_exact
#print axioms QPDCHeliumV2.m3_regime1_exact
#print axioms QPDCHeliumV2.m10_base_case_exact
#print axioms QPDCHeliumV2.poisson_jensen_octahedron_exact
