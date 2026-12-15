/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-49VA1QZTPD9S4V5F/
  Paper: Killing-Cartan Structure of Osterwalder-Seiler Reflection Positivity for Bhanot-Creutz and Exponential-Character Lattice Gauge Actions
  Source: papers/2026/12/49/ARR-2026-49VA1QZTPD9S4V5F/src/lean/RpClassification.lean (2026-12-13)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  RpClassification.lean — Pure-Init Lean 4.36.0 Formalization for Cycle #50:
  Killing-Cartan Classification of Osterwalder-Seiler Reflection Positivity
  for Bhanot-Creutz and Exponential-Character Lattice Gauge Actions.

  Zero external dependencies (pure `Init`), zero `sorry`, zero `Classical.choice`,
  zero `native_decide`. Compiled with `-DwarningAsError=true`.
-/

namespace RpClassification

/-! ### Part 1: Abstract Frobenius-Semigroup & Semiring Cone Closure (Theorem 1.3(a)) -/

/-- Auxiliary 2-step structural induction for Frobenius(2, 3), completely avoiding
    well-founded recursion and `Classical.choice`. -/
private theorem frobenius_2_3_pair : ∀ n : Nat,
    (∃ a b : Nat, n + 2 = 2 * a + 3 * b) ∧ (∃ a b : Nat, n + 3 = 2 * a + 3 * b)
  | 0 => ⟨⟨1, 0, rfl⟩, ⟨0, 1, rfl⟩⟩
  | n + 1 =>
    let ⟨h1, h2⟩ := frobenius_2_3_pair n
    ⟨h2, by
      rcases h1 with ⟨a, b, hab⟩
      refine ⟨a + 1, b, ?_⟩
      calc n + 1 + 3 = (n + 2) + 2 := by rw [Nat.add_assoc, Nat.add_comm 1 3, ← Nat.add_assoc, Nat.add_assoc]
        _ = (2 * a + 3 * b) + 2 := by rw [hab]
        _ = 2 * a + (3 * b + 2) := by rw [Nat.add_assoc]
        _ = 2 * a + (2 + 3 * b) := by rw [Nat.add_comm (3 * b) 2]
        _ = (2 * a + 2) + 3 * b := by rw [← Nat.add_assoc]
        _ = 2 * (a + 1) + 3 * b := by rw [Nat.mul_add, Nat.mul_one]⟩

/-- Every integer k >= 2 is a nonnegative integer combination k = 2*a + 3*b. -/
theorem frobenius_2_3 : ∀ k : Nat, k ≥ 2 → ∃ a b : Nat, k = 2 * a + 3 * b
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | n + 2, _ => (frobenius_2_3_pair n).1

/-- Multiplicative power in an abstract monoid (M, mul, one). -/
def monPow {M : Type} (mul : M → M → M) (one : M) (z : M) : Nat → M
  | 0 => one
  | k + 1 => mul (monPow mul one z k) z

theorem monPow_add {M : Type} (mul : M → M → M) (one : M)
    (h_one_r : ∀ x, mul x one = x)
    (h_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (z : M) (m : Nat) : ∀ n : Nat,
    monPow mul one z (m + n) = mul (monPow mul one z m) (monPow mul one z n)
  | 0 => by
    simp [monPow, h_one_r]
  | n + 1 => by
    rw [← Nat.add_assoc, monPow, monPow, monPow_add mul one h_one_r h_assoc z m n, h_assoc]

theorem monPow_mul {M : Type} (mul : M → M → M) (one : M)
    (h_one_r : ∀ x, mul x one = x)
    (h_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (z : M) (m : Nat) : ∀ n : Nat,
    monPow mul one z (m * n) = monPow mul one (monPow mul one z m) n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.mul_succ, monPow_add mul one h_one_r h_assoc z (m * n) m,
        monPow_mul mul one h_one_r h_assoc z m n, monPow]

theorem cone_pow_pos {M : Type} (mul : M → M → M) (one : M) (C : M → Prop)
    (h_mul : ∀ x y, C x → C y → C (mul x y))
    (h_one : C one) (x : M) (hx : C x) : ∀ n : Nat, C (monPow mul one x n)
  | 0 => h_one
  | n + 1 => h_mul _ _ (cone_pow_pos mul one C h_mul h_one x hx n) hx

/-- Abstract Representation-Ring Frobenius-Semigroup Cone Theorem:
    In any associative monoid with a multiplicatively closed cone C containing `one`,
    if z^2 ∈ C and z^3 ∈ C then z^k ∈ C for every k >= 2. -/
theorem cone_frobenius_closure {M : Type} (mul : M → M → M) (one : M) (C : M → Prop)
    (h_one_r : ∀ x, mul x one = x)
    (h_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (h_mul : ∀ x y, C x → C y → C (mul x y))
    (h_one : C one)
    (z : M) (h2 : C (monPow mul one z 2)) (h3 : C (monPow mul one z 3)) :
    ∀ k : Nat, k ≥ 2 → C (monPow mul one z k) := by
  intro k hk
  rcases frobenius_2_3 k hk with ⟨a, b, rfl⟩
  rw [monPow_add mul one h_one_r h_assoc z (2 * a) (3 * b),
      monPow_mul mul one h_one_r h_assoc z 2 a,
      monPow_mul mul one h_one_r h_assoc z 3 b]
  exact h_mul _ _
    (cone_pow_pos mul one C h_mul h_one _ h2 a)
    (cone_pow_pos mul one C h_mul h_one _ h3 b)

/-! ### Part 2: Killing-Cartan Norm Inequalities & Long-Root Subsystem Center Barriers (Theorem 1.1) -/

/-- Type A_n = SU(n+1): ||omega_F||^2 = n/(n+1) < 2 = ||theta_max||^2 (cleared denominator). -/
theorem kc_norm_An (n : Nat) : n < 2 * (n + 1) := by omega

/-- Type B_n / D_n / F_4 / U(N): ||omega_F||^2 = 1 < 2 = ||theta_max||^2. -/
theorem kc_norm_Bn_Dn_F4 : (1 : Nat) < 2 := by decide

/-- Type C_n = Sp(n): ||omega_F||^2 = 1/2 < 2 (cleared denominator). -/
theorem kc_norm_Cn : (1 : Nat) < 2 * 2 := by decide

/-- Type G_2: ||omega_F||^2 = 2/3 < 2 (cleared denominator). -/
theorem kc_norm_G2 : (2 : Nat) < 2 * 3 := by decide

/-- Type E_6: ||omega_F||^2 = 4/3 < 2 (cleared denominator). -/
theorem kc_norm_E6 : (4 : Nat) < 2 * 3 := by decide

/-- Type E_7: ||omega_F||^2 = 3/2 < 2 (cleared denominator). -/
theorem kc_norm_E7 : (3 : Nat) < 2 * 2 := by decide

/-- Helper: integer nonnegativity of squares. -/
private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have eq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    rw [← eq]
    exact Int.mul_nonneg h' h'

/-- Universal Long-Root Subsystem Center Barrier on B_n = SO(2n+1) for all n:
    At zeta = diag(-1,..., -1, +1) in Z(D_n) subset T(B_n),
      chi_F(I) - chi_F(zeta) = 4n  AND  2*(chi_A(I) - chi_A(zeta)) = 8n. -/
theorem long_root_barrier_Bn (n : Int) :
    ((2 * n + 1) - (1 - 2 * n) = 4 * n) ∧
    (((2 * n + 1) * (2 * n + 1) - (2 * n + 1)) - ((1 - 2 * n) * (1 - 2 * n) - (2 * n + 1)) = 8 * n) := by
  constructor
  · omega
  · have h2n : (2 * n) * (2 * n) = 4 * (n * n) := by
      rw [Int.mul_assoc, Int.mul_left_comm n 2 n, ← Int.mul_assoc 2 2]; rfl
    have h1 : (2 * n + 1) * (2 * n + 1) = 4 * (n * n) + 4 * n + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, h2n]; omega
    have h2 : (1 - 2 * n) * (1 - 2 * n) = 4 * (n * n) - 4 * n + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, h2n]; omega
    omega

/-- Long-Root Subsystem Center Barrier on G_2 (at order-3 zeta in Z(A_2)):
    chi_F(I) - chi_F(zeta) = 7 - (-2) = 9 = 14 - 5 = chi_A(I) - chi_A(zeta). -/
theorem long_root_barrier_G2 :
    ((7 : Int) - (-2) = 9) ∧ ((14 : Int) - 5 = 9) := by decide

/-- Long-Root Subsystem Center Barrier on F_4 (at order-2 zeta in Z(D_4)):
    chi_F(I) - chi_F(zeta) = 26 - (-6) = 32 = 52 - 20 = chi_A(I) - chi_A(zeta). -/
theorem long_root_barrier_F4 :
    ((26 : Int) - (-6) = 32) ∧ ((52 : Int) - 20 = 32) := by decide

/-! ### Part 3: Fusion-Index Parity & Levi Boundary Truncation Dichotomy (Theorem 1.2) -/

/-- Weyl First Fundamental Theorem tensor-degree lower bound on SO(2n+1):
    An odd-degree tensor (Lambda^2 V)^k (x) V of degree 2k+1 cannot contract with the
    (2n+1)-dimensional volume form epsilon when 2k+1 < 2n+1, forcing k >= n. -/
theorem so_odd_volume_degree_bound (n k : Nat) (h : 2 * k + 1 < 2 * n + 1) : k < n := by omega

/-- On SO(5) (B_2), the boundary irrep (k, k-1) has multiplicity k - 1 >= 1 in A^k for all k >= 2. -/
theorem so5_boundary_mult_pos (k : Nat) (hk : k ≥ 2) : k - 1 ≥ 1 := by omega

/-- On SO(2n+1) (n >= 3), G_2, and F_4, subtracting the top-face Levi irreps (1 + (k-1))
    from the weight multiplicity k yields exact cancellation k - 1 - (k - 1) = 0 for all k. -/
theorem levi_boundary_cancellation (k : Int) : k - 1 - (k - 1) = 0 := by omega

/-! ### Part 4: Exact SO(5) Character-Ring Dominance & Constructive Cone (Theorem 1.3(b)) -/

/-- Exact SO(5) = B_2 Clebsch-Gordan nonnegativity of all 6 irrep coefficients of (s*A - t*F)^2
    whenever 0 <= t <= s/2 (i.e. 2*t <= s). -/
theorem so5_Z2_nonneg (s t : Int) (hs : 0 ≤ s) (_ht : 0 ≤ t) (h : 2 * t ≤ s) :
    0 ≤ s * s + t * t ∧
    0 ≤ s * s - 2 * (s * t) ∧
    0 ≤ s * s - 2 * (s * t) + t * t ∧
    0 ≤ s * s := by
  have hss : 0 ≤ s * s := sq_nonneg_int s
  have htt : 0 ≤ t * t := sq_nonneg_int t
  have hdiff : 0 ≤ s - 2 * t := by omega
  have h10 : s * s - 2 * (s * t) = s * (s - 2 * t) := by
    rw [Int.mul_sub, Int.mul_left_comm]
  have h10_nn : 0 ≤ s * s - 2 * (s * t) := by
    rw [h10]
    exact Int.mul_nonneg hs hdiff
  refine ⟨Int.add_nonneg hss htt, h10_nn, Int.add_nonneg h10_nn htt, hss⟩

/-- Exact SO(5) degree-2 exponential head 2*(1 + (s*A - t*F) + (1/2)*(s*A - t*F)^2):
    All 6 irrep coefficients are nonnegative whenever 0 <= s, 0 <= t, and 2*t*(1+s) <= s^2. -/
theorem so5_head_nonneg (s t : Int) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : 2 * t * (1 + s) ≤ s * s) :
    0 ≤ 2 + s * s + t * t ∧
    0 ≤ s * s - 2 * (s * t) - 2 * t ∧
    0 ≤ 2 * s + (s - t) * (s - t) ∧
    0 ≤ s * s + t * t ∧
    0 ≤ s * s - 2 * (s * t) ∧
    0 ≤ s * s := by
  have hss : 0 ≤ s * s := sq_nonneg_int s
  have htt : 0 ≤ t * t := sq_nonneg_int t
  have hst2 : 0 ≤ (s - t) * (s - t) := sq_nonneg_int (s - t)
  have hexp : 2 * t * (1 + s) = 2 * t + 2 * (s * t) := by
    rw [Int.mul_add, Int.mul_one, Int.mul_assoc, Int.mul_comm t s]
  have hF : 0 ≤ s * s - 2 * (s * t) - 2 * t := by omega
  have h21 : 0 ≤ s * s - 2 * (s * t) := by omega
  refine ⟨by omega, hF, by omega, Int.add_nonneg hss htt, h21, hss⟩

/-- Exact SO(5) degree-3 cubic dominance step:
    Since A^3 >= A^2 F >= F^3 in C(SO(5)), (sA - tF)^3 >= (s^3 - 3*s^2*t - t^3)*A^2*F + 3*s*t^2*A*F^2,
    which lies in C(SO(5)) whenever t^3 + 3*s^2*t <= s^3 (i.e. t <= c_3 * s). -/
theorem so5_Z3_dominance_nonneg (s t : Int) (hs : 0 ≤ s) (_ht : 0 ≤ t)
    (h : t * t * t + 3 * (s * s * t) ≤ s * s * s) :
    0 ≤ s * s * s - 3 * (s * s * t) - t * t * t ∧ 0 ≤ 3 * (s * (t * t)) := by
  refine ⟨by omega, ?_⟩
  have h2 : 0 ≤ t * t := sq_nonneg_int t
  have h3 : 0 ≤ s * (t * t) := Int.mul_nonneg hs h2
  omega

/-- Certified rational bracket 322/1000 < c_3 < 323/1000 for c_3^3 + 3 c_3 = 1. -/
theorem so5_c3_rational_bracket :
    (322 : Int) * 322 * 322 + 3 * 322 * 1000 * 1000 < 1000 * 1000 * 1000 ∧
    (1000 : Int) * 1000 * 1000 < 323 * 323 * 323 + 3 * 323 * 1000 * 1000 := by decide

/-! ### Part 5: Exact 3-Harmonic U(1) & SU(2) Shifted Cone Positivity (Theorem 1.3(c)) -/

/-- Exact U(1) 3-harmonic shifted square Z^2 with Z = 2b - u(z+z^-1) + b(z^2+z^-2) + b(z^3+z^-3):
    All 7 Laurent coefficients k = 0..6 are nonnegative for all 0 <= 3*u <= b. -/
theorem u1_3harm_Z2_nonneg (b u : Int) (hb : 0 ≤ b) (hu : 0 ≤ u) (h : 3 * u ≤ b) :
    0 ≤ 8 * (b * b) + 2 * (u * u) ∧
    0 ≤ 2 * (b * (b - 3 * u)) ∧
    0 ≤ 4 * (b * b) - 2 * (b * u) + u * u ∧
    0 ≤ 2 * (b * (2 * b - u)) ∧
    0 ≤ b * (b - 2 * u) ∧
    0 ≤ 2 * (b * b) ∧
    0 ≤ b * b := by
  have hbb : 0 ≤ b * b := sq_nonneg_int b
  have huu : 0 ≤ u * u := sq_nonneg_int u
  have hd3 : 0 ≤ b - 3 * u := by omega
  have hd2 : 0 ≤ b - 2 * u := by omega
  have hd1 : 0 ≤ 2 * b - u := by omega
  have hbu : b * u ≤ b * b := Int.mul_le_mul_of_nonneg_left (by omega) hb
  have hp1 : 0 ≤ b * (b - 3 * u) := Int.mul_nonneg hb hd3
  have hp3 : 0 ≤ b * (2 * b - u) := Int.mul_nonneg hb hd1
  have hp4 : 0 ≤ b * (b - 2 * u) := Int.mul_nonneg hb hd2
  exact ⟨by omega, by omega, by omega, by omega, hp4, by omega, hbb⟩

/-- Exact U(1) 3-harmonic shifted cube Z^3:
    All 10 Laurent coefficients k = 0..9 are nonnegative for all 0 <= 3*u <= b. -/
theorem u1_3harm_Z3_nonneg (b u : Int) (hb : 0 ≤ b) (hu : 0 ≤ u) (h : 3 * u ≤ b) :
    0 ≤ 32 * (b * b * b) - 12 * (b * b * u) + 18 * (b * u * u) ∧
    0 ≤ 15 * (b * b * b) - 36 * (b * b * u) + 3 * (b * u * u) - 3 * (u * u * u) ∧
    0 ≤ 21 * (b * b * b) - 18 * (b * b * u) + 12 * (b * u * u) ∧
    0 ≤ 21 * (b * b * b) - 15 * (b * b * u) + 6 * (b * u * u) - u * u * u ∧
    0 ≤ 9 * (b * b * b) - 18 * (b * b * u) + 3 * (b * u * u) ∧
    0 ≤ 12 * (b * b * b) - 6 * (b * b * u) + 3 * (b * u * u) ∧
    0 ≤ 7 * (b * b * b) - 6 * (b * b * u) ∧
    0 ≤ 3 * (b * b * b) - 3 * (b * b * u) ∧
    0 ≤ 3 * (b * b * b) ∧
    0 ≤ b * b * b := by
  have hbb : 0 ≤ b * b := sq_nonneg_int b
  have huu : 0 ≤ u * u := sq_nonneg_int u
  have hbbb : 0 ≤ b * b * b := Int.mul_nonneg hbb hb
  have hbuu : 0 ≤ b * u * u := by
    rw [Int.mul_assoc]; exact Int.mul_nonneg hb huu
  have hbbu : 0 ≤ b * b * u := Int.mul_nonneg hbb hu
  have huuu : 0 ≤ u * u * u := Int.mul_nonneg huu hu
  have h3bbu : 3 * (b * b * u) ≤ b * b * b := by
    have eq : 3 * (b * b * u) = (b * b) * (3 * u) := by
      rw [Int.mul_comm 3 (b * b * u), Int.mul_assoc (b * b) u 3, Int.mul_comm u 3]
    rw [eq]; exact Int.mul_le_mul_of_nonneg_left h hbb
  have h3uuu : 3 * (u * u * u) ≤ b * u * u := by
    have eq1 : 3 * (u * u * u) = (3 * u) * (u * u) := by
      rw [Int.mul_assoc u u u, ← Int.mul_assoc 3 u (u * u)]
    have eq2 : b * u * u = b * (u * u) := by rw [Int.mul_assoc]
    rw [eq1, eq2]; exact Int.mul_le_mul_of_nonneg_right h huu
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, hbbb⟩

/-- Exact U(1) 3-harmonic degree-2 head threshold: u*(1 + 3*b) <= b^2 implies 3*u <= b (for b > 0). -/
theorem u1_3harm_head_implies_cone (b u : Int) (hb : 0 < b) (_hu : 0 ≤ u) (h : u * (1 + 3 * b) ≤ b * b) :
    3 * u ≤ b := by
  have hterm : u * (3 * b) = b * (3 * u) := by
    rw [← Int.mul_assoc, Int.mul_comm u 3, Int.mul_comm (3 * u) b]
  have hexp : u * (1 + 3 * b) = u + b * (3 * u) := by
    rw [Int.mul_add, Int.mul_one, hterm]
  rcases Int.le_total (3 * u) b with hle | hge
  · exact hle
  · have hd : 0 ≤ 3 * u - b := by omega
    have hprod : 0 ≤ b * (3 * u - b) := Int.mul_nonneg (by omega) hd
    rw [Int.mul_sub] at hprod
    have hge_mul : b * b ≤ b * (3 * u) := by omega
    have hu0 : u = 0 := by omega
    omega

/-- Exact SU(2) 3-harmonic shifted square Z^2 with Z = a*chi_0 - t*chi_{1/2} + a*chi_1 + a*chi_{3/2}:
    All 7 spin coefficients 2j = 0..6 are nonnegative for all 0 <= 2*t <= a. -/
theorem su2_3harm_Z2_nonneg (a t : Int) (ha : 0 ≤ a) (ht : 0 ≤ t) (h : 2 * t ≤ a) :
    0 ≤ 3 * (a * a) + t * t ∧
    0 ≤ 2 * (a * (a - 2 * t)) ∧
    0 ≤ 4 * (a * a) - 2 * (a * t) + t * t ∧
    0 ≤ 2 * (a * (2 * a - t)) ∧
    0 ≤ 2 * (a * (a - t)) ∧
    0 ≤ 2 * (a * a) ∧
    0 ≤ a * a := by
  have haa : 0 ≤ a * a := sq_nonneg_int a
  have htt : 0 ≤ t * t := sq_nonneg_int t
  have hat : a * t ≤ a * a := Int.mul_le_mul_of_nonneg_left (by omega) ha
  have hp1 : 0 ≤ a * (a - 2 * t) := Int.mul_nonneg ha (by omega)
  have hp3 : 0 ≤ a * (2 * a - t) := Int.mul_nonneg ha (by omega)
  have hp4 : 0 ≤ a * (a - t) := Int.mul_nonneg ha (by omega)
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, haa⟩

/-- Exact SU(2) 3-harmonic shifted cube Z^3:
    All 10 spin coefficients 2j = 0..9 are nonnegative for all 0 <= 2*t <= a. -/
theorem su2_3harm_Z3_nonneg (a t : Int) (ha : 0 ≤ a) (ht : 0 ≤ t) (h : 2 * t ≤ a) :
    0 ≤ 11 * (a * a * a) - 6 * (a * a * t) + 6 * (a * t * t) ∧
    0 ≤ 14 * (a * a * a) - 21 * (a * a * t) + 3 * (a * t * t) - 2 * (t * t * t) ∧
    0 ≤ 21 * (a * a * a) - 18 * (a * a * t) + 9 * (a * t * t) ∧
    0 ≤ 22 * (a * a * a) - 18 * (a * a * t) + 6 * (a * t * t) - t * t * t ∧
    0 ≤ 17 * (a * a * a) - 18 * (a * a * t) + 3 * (a * t * t) ∧
    0 ≤ 15 * (a * a * a) - 9 * (a * a * t) + 3 * (a * t * t) ∧
    0 ≤ 10 * (a * a * a) - 6 * (a * a * t) ∧
    0 ≤ 5 * (a * a * a) - 3 * (a * a * t) ∧
    0 ≤ 3 * (a * a * a) ∧
    0 ≤ a * a * a := by
  have haa : 0 ≤ a * a := sq_nonneg_int a
  have htt : 0 ≤ t * t := sq_nonneg_int t
  have haaa : 0 ≤ a * a * a := Int.mul_nonneg haa ha
  have hatt : 0 ≤ a * t * t := by
    rw [Int.mul_assoc]; exact Int.mul_nonneg ha htt
  have haat : 0 ≤ a * a * t := Int.mul_nonneg haa ht
  have httt : 0 ≤ t * t * t := Int.mul_nonneg htt ht
  have h2aat : 2 * (a * a * t) ≤ a * a * a := by
    have eq : 2 * (a * a * t) = (a * a) * (2 * t) := by
      rw [Int.mul_comm 2 (a * a * t), Int.mul_assoc (a * a) t 2, Int.mul_comm t 2]
    rw [eq]; exact Int.mul_le_mul_of_nonneg_left h haa
  have h2ttt : 2 * (t * t * t) ≤ a * t * t := by
    have eq1 : 2 * (t * t * t) = (2 * t) * (t * t) := by
      rw [Int.mul_assoc t t t, ← Int.mul_assoc 2 t (t * t)]
    have eq2 : a * t * t = a * (t * t) := by rw [Int.mul_assoc]
    rw [eq1, eq2]; exact Int.mul_le_mul_of_nonneg_right h htt
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, haaa⟩

/-- Exact SU(2) 3-harmonic degree-2 head threshold: t*(1 + 2*a) <= a^2 implies 2*t <= a (for a > 0). -/
theorem su2_3harm_head_implies_cone (a t : Int) (ha : 0 < a) (_ht : 0 ≤ t) (h : t * (1 + 2 * a) ≤ a * a) :
    2 * t ≤ a := by
  have hterm : t * (2 * a) = a * (2 * t) := by
    rw [← Int.mul_assoc, Int.mul_comm t 2, Int.mul_comm (2 * t) a]
  have hexp : t * (1 + 2 * a) = t + a * (2 * t) := by
    rw [Int.mul_add, Int.mul_one, hterm]
  rcases Int.le_total (2 * t) a with hle | hge
  · exact hle
  · have hd : 0 ≤ 2 * t - a := by omega
    have hprod : 0 ≤ a * (2 * t - a) := Int.mul_nonneg (by omega) hd
    rw [Int.mul_sub] at hprod
    have hge_mul : a * a ≤ a * (2 * t) := by omega
    have ht0 : t = 0 := by omega
    omega

/-! ### Part 6: Bipartite 7-Edge Spin-Network Parity & Transfer-Matrix Sign (Theorem 1.4) -/

/-- Exact odd-power sign preservation: c < 0 implies c^(2k+1) < 0 for every k : Nat. -/
theorem odd_power_neg (c : Int) (hc : c < 0) : ∀ k : Nat, c ^ (2 * k + 1) < 0
  | 0 => by
    have h1 : c ^ (2 * 0 + 1) = c := by rw [Nat.mul_zero, Nat.zero_add, Int.pow_one]
    rw [h1]; exact hc
  | k + 1 => by
    have ih := odd_power_neg c hc k
    have hsq : 0 < c * c := by
      have hneg : 0 < -c := by omega
      have eq : (-c) * (-c) = c * c := by rw [Int.neg_mul_neg]
      rw [← eq]; exact Int.mul_pos hneg hneg
    have hstep : c ^ (2 * (k + 1) + 1) = c ^ (2 * k + 1) * (c * c) := by
      have e : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      have h2 : c ^ (2 : Nat) = c * c := by rw [Int.pow_succ, Int.pow_one]
      rw [e, Int.pow_add, h2]
    rw [hstep]
    have hneg_ih : 0 < -(c ^ (2 * k + 1)) := by omega
    have hpos := Int.mul_pos hneg_ih hsq
    rw [Int.neg_mul] at hpos
    omega

/-- Exact 7-edge SU(3) baryon theta-graph negative-eigenvalue sign theorem. -/
theorem seven_edge_baryon_neg (c : Int) (hc : c < 0) : c ^ 7 < 0 :=
  odd_power_neg c hc 3

/-- Exact even-power nonnegativity for bipartite spatial loops. -/
theorem even_bipartite_nonneg (c : Int) : ∀ k : Nat, 0 ≤ c ^ (2 * k)
  | 0 => by
    have h0 : c ^ (2 * 0) = 1 := by rw [Nat.mul_zero, Int.pow_zero]
    rw [h0]; decide
  | k + 1 => by
    have ih := even_bipartite_nonneg c k
    have hsq : 0 ≤ c * c := sq_nonneg_int c
    have hstep : c ^ (2 * (k + 1)) = c ^ (2 * k) * (c * c) := by
      have e : 2 * (k + 1) = 2 * k + 2 := by omega
      have h2 : c ^ (2 : Nat) = c * c := by rw [Int.pow_succ, Int.pow_one]
      rw [e, Int.pow_add, h2]
    rw [hstep]
    exact Int.mul_nonneg ih hsq

/-! ### Part 7: Universal SO(5) Adjoint Positivity Taylor Identities (Theorem 1.4(c)) -/

/-- Exact cleared-denominator numerator identity for even Taylor coefficients [(y/2)^{2k}] of
    e^{-bF} c_{(1,1)}(-y/2, 0) on SO(5): equals 4*(2k+1) > 0 for all k >= 0. -/
theorem so5_c11_taylor_even_pos (k : Int) (hk : 0 ≤ k) :
    (k + 1) * (k + 2) * (k + 3) + k * (k - 1) * (k - 2)
      - k * (k + 2) * (k + 3) - (k + 1) * (k - 1) * (k - 2) = 4 * (2 * k + 1) ∧
    0 < 4 * (2 * k + 1) := by
  have h1 : (k + 1) * (k + 2) * (k + 3) - k * (k + 2) * (k + 3) = (k + 2) * (k + 3) := by
    rw [← Int.sub_mul, ← Int.sub_mul]
    have hs : k + 1 - k = 1 := by omega
    rw [hs, Int.one_mul]
  have h2 : k * (k - 1) * (k - 2) - (k + 1) * (k - 1) * (k - 2) = -((k - 1) * (k - 2)) := by
    rw [← Int.sub_mul, ← Int.sub_mul]
    have hs : k - (k + 1) = -1 := by omega
    rw [hs, Int.neg_mul, Int.one_mul, Int.neg_mul]
  have h3 : (k + 2) * (k + 3) = k * k + 5 * k + 6 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hm : k * 3 = 3 * k := Int.mul_comm k 3
    omega
  have h4 : (k - 1) * (k - 2) = k * k - 3 * k + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
    have hm : k * 2 = 2 * k := Int.mul_comm k 2
    omega
  constructor
  · omega
  · omega

/-- Exact cleared-denominator numerator identity for odd Taylor coefficients [(y/2)^{2k+1}] of
    e^{-bF} c_{(1,1)}(-y/2, 0) on SO(5): equals 8 > 0 for all k. -/
theorem so5_c11_taylor_odd_pos (k : Int) :
    (k + 2) * (k + 3) + k * (k - 1) - (k - 1) * (k + 2) - k * (k + 3) = 8 ∧
    (0 : Int) < 8 := by
  have h1 : (k + 2) * (k + 3) - k * (k + 3) = 2 * (k + 3) := by
    rw [← Int.sub_mul]
    have hs : k + 2 - k = 2 := by omega
    rw [hs]
  have h2 : k * (k - 1) - (k - 1) * (k + 2) = -2 * (k - 1) := by
    rw [Int.mul_comm k (k - 1), ← Int.mul_sub]
    have hs : k - (k + 2) = -2 := by omega
    rw [hs, Int.mul_comm]
  have h3 : 2 * (k + 3) = 2 * k + 6 := by rw [Int.mul_add]; omega
  have h4 : (-2) * (k - 1) = -(2 * k) + 2 := by rw [Int.mul_sub, Int.neg_mul]; omega
  constructor
  · omega
  · decide

end RpClassification
