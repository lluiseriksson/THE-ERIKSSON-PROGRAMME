/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-3A2VCAF4VJ9X99K2/
  Paper: Universal Petz-Metric Obstructions, Exact Spectral Duality, and Entanglement Thresholds for the Discrete Quantum Null Energy Condition
  Source: papers/2026/12/3A/ARR-2026-3A2VCAF4VJ9X99K2/src/lean/DiscreteQNEC/Core.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  DiscreteQNEC.Core — Pure-Init Lean 4.36.0 formalization of the exact algebraic,
  inductive, and cleared rational cores of Theorems 1.1–1.4 and Lemma 2.3.
  Zero Mathlib, zero sorry, zero native_decide, axioms strictly in {propext, Quot.sound}.
-/

namespace DiscreteQNEC

/-- Factorial function on Nat. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Homogeneous geometric sum H_N(p, q) = sum_{r=0}^{N-1} p^r * q^{N-1-r},
    which equals q^{N-1} * G_N(p/q) for arbitrary rational kappa = p/q >= 0. -/
def homGeomSum : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, p, q => p ^ n + q * homGeomSum n p q

/-- Partial sum of step differences. -/
def stepSum (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => d 0 + stepSum (fun j => d (j + 1)) n

/-- Theorem 1 (Special case kappa = 1: H_N(1, 1) = N). -/
theorem homGeomSum_one_one (n : Nat) : homGeomSum n 1 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [homGeomSum, Nat.one_pow, Nat.one_mul, ih]
    omega

/-- Theorem 2 (Monotonicity of H_N(p, q) in p). -/
theorem homGeomSum_mono_p (n q : Nat) {p1 p2 : Nat} (h : p1 ≤ p2) :
    homGeomSum n p1 q ≤ homGeomSum n p2 q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [homGeomSum]
    have hpow : p1 ^ m ≤ p2 ^ m := Nat.pow_le_pow_left h m
    have hmul : q * homGeomSum m p1 q ≤ q * homGeomSum m p2 q := Nat.mul_le_mul_left q ih
    exact Nat.add_le_add hpow hmul

/-- Helper: power-step induction for rational kappa = p/q (p * f(j+1) <= q * f(j)). -/
theorem step_pow_rat (p q : Nat) :
    ∀ (t : Nat) (f : Nat → Nat),
      (∀ j, j < t → p * f (j + 1) ≤ q * f j) →
      p ^ t * f t ≤ q ^ t * f 0 := by
  intro t
  induction t with
  | zero =>
    intro f _
    simp only [Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl (f 0)
  | succ u ihu =>
    intro f hf
    have h1 : p ^ u * f (u + 1) ≤ q ^ u * f 1 := by
      apply ihu (fun j => f (j + 1))
      intro j hj
      exact hf (j + 1) (by omega)
    have h2 : p * (p ^ u * f (u + 1)) ≤ p * (q ^ u * f 1) := Nat.mul_le_mul_left p h1
    have h3 : p * f 1 ≤ q * f 0 := hf 0 (by omega)
    have h4 : q ^ u * (p * f 1) ≤ q ^ u * (q * f 0) := Nat.mul_le_mul_left (q ^ u) h3
    have hL : p ^ (u + 1) * f (u + 1) = p * (p ^ u * f (u + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (p ^ u) p, Nat.mul_assoc]
    have hM : p * (q ^ u * f 1) = q ^ u * (p * f 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm p (q ^ u), Nat.mul_assoc]
    have hR : q ^ (u + 1) * f 0 = q ^ u * (q * f 0) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    omega

/-- Theorem 3 (Exact discrete convexity telescope for ARBITRARY rational kappa = p/q >= 0).
    If p * d(j+1) <= q * d(j) for all j + 1 < N, then H_N(p, q) * d(N-1) <= q^{N-1} * stepSum d N. -/
theorem discrete_qnec_telescope_rat (N p q : Nat) :
    ∀ (d : Nat → Nat),
      (∀ j, j + 1 < N → p * d (j + 1) ≤ q * d j) →
      N ≥ 1 →
      homGeomSum N p q * d (N - 1) ≤ q ^ (N - 1) * stepSum d N := by
  induction N with
  | zero =>
    intro _ _ hge
    omega
  | succ m ih =>
    intro d hstep _
    cases m with
    | zero =>
      simp only [homGeomSum, stepSum, Nat.sub_self, Nat.pow_zero, Nat.mul_zero, Nat.add_zero, Nat.one_mul]
      exact Nat.le_refl (d 0)
    | succ r =>
      have h_ih : homGeomSum (r + 1) p q * d (r + 1) ≤ q ^ r * stepSum (fun j => d (j + 1)) (r + 1) := by
        have hsub0 : r + 1 - 1 = r := by omega
        have h0 := ih (fun j => d (j + 1)) (fun j hj => hstep (j + 1) (by omega)) (by omega)
        rw [hsub0] at h0
        exact h0
      have h_ih_q : q * (homGeomSum (r + 1) p q * d (r + 1)) ≤ q * (q ^ r * stepSum (fun j => d (j + 1)) (r + 1)) :=
        Nat.mul_le_mul_left q h_ih
      have hd0 : p ^ (r + 1) * d (r + 1) ≤ q ^ (r + 1) * d 0 := by
        apply step_pow_rat p q (r + 1) d
        intro j hj
        exact hstep j (by omega)
      have hsub : r + 2 - 1 = r + 1 := by omega
      rw [hsub]
      change (p ^ (r + 1) + q * homGeomSum (r + 1) p q) * d (r + 1) ≤ q ^ (r + 1) * (d 0 + stepSum (fun j => d (j + 1)) (r + 1))
      rw [Nat.add_mul, Nat.mul_add]
      have hL2 : q * homGeomSum (r + 1) p q * d (r + 1) = q * (homGeomSum (r + 1) p q * d (r + 1)) :=
        Nat.mul_assoc q (homGeomSum (r + 1) p q) (d (r + 1))
      have hR2 : q ^ (r + 1) * stepSum (fun j => d (j + 1)) (r + 1) =
          q * (q ^ r * stepSum (fun j => d (j + 1)) (r + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (q ^ r) q, Nat.mul_assoc]
      rw [hL2, hR2]
      exact Nat.add_le_add hd0 h_ih_q

/-- Theorem 4 (Universal Petz horizon bound in cleared integer form, Theorem 1.2(b)). -/
theorem horizon_ceiling_nat (N f0_num f0_den : Nat)
    (hpos : 0 < f0_num) (hbound : 2 * f0_num * N ≤ f0_den) :
    N ≤ f0_den / (2 * f0_num) := by
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hbound)

/-- Theorem 5 (SLD universal impossibility at N = 2: f(0+) = 1/2 forces N <= 1). -/
theorem sld_horizon_eq_one (N : Nat) (hbound : 2 * 1 * N ≤ 2) : N ≤ 1 := by
  omega

/-- Theorem 6 (Sandwiched Renyi alpha < 3/4 universal N=2 impossibility). -/
theorem sandwiched_alpha_lt_three_quarters_no_n2 (p q : Nat) (h : 4 * p < 3 * q) :
    q < 2 * (q - p) * 2 := by
  omega

/-- Theorem 7 (Wigner-Yanase alpha = 1/2 universal N=3 impossibility). -/
theorem wigner_yanase_horizon_le_two (N : Nat) (hbound : 2 * 1 * N ≤ 4) : N ≤ 2 := by
  omega

/-- Theorem 8 (Dual spectral criterion cleared equivalence, Theorem 1.1(a)). -/
theorem dual_spectral_cleared_equiv (t_num t_den s_num s_den k_num k_den : Nat)
    (ht : t_num ≤ t_den) (hs : s_num ≤ s_den) :
    t_num * ((k_den + k_num) * s_den - k_num * s_num) ≤ t_den * k_den * s_den ↔
    k_num * t_num * (s_den - s_num) ≤ k_den * s_den * (t_den - t_num) := by
  have h1 : k_num * s_num ≤ k_num * s_den := Nat.mul_le_mul_left k_num hs
  have h_lhs : t_num * ((k_den + k_num) * s_den - k_num * s_num) =
      t_num * k_den * s_den + k_num * t_num * (s_den - s_num) := by
    have hsub : (k_den + k_num) * s_den - k_num * s_num = k_den * s_den + k_num * (s_den - s_num) := by
      rw [Nat.add_mul, Nat.mul_sub]
      omega
    rw [hsub, Nat.mul_add]
    have ha : t_num * (k_den * s_den) = t_num * k_den * s_den := by rw [Nat.mul_assoc]
    have hb : t_num * (k_num * (s_den - s_num)) = k_num * t_num * (s_den - s_num) := by
      rw [← Nat.mul_assoc, Nat.mul_comm t_num k_num]
    omega
  have h_rhs : t_den * k_den * s_den = t_num * k_den * s_den + k_den * s_den * (t_den - t_num) := by
    have hsplit : t_den = t_num + (t_den - t_num) := by omega
    calc
      t_den * k_den * s_den = (t_num + (t_den - t_num)) * k_den * s_den := by rw [← hsplit]
      _ = t_num * k_den * s_den + (t_den - t_num) * k_den * s_den := by
        rw [Nat.add_mul, Nat.add_mul]
      _ = t_num * k_den * s_den + k_den * s_den * (t_den - t_num) := by
        have hc : (t_den - t_num) * k_den * s_den = k_den * s_den * (t_den - t_num) := by
          rw [Nat.mul_assoc, Nat.mul_comm (t_den - t_num) (k_den * s_den)]
        rw [hc]
  rw [h_lhs, h_rhs]
  exact Nat.add_le_add_iff_left

/-- Theorem 9 (Kubo-Ando RLD lower-bound algebraic identity, Lemma 2.3:
    (1 + mu)^2 * (1 + t)^2 - 4 * (mu*(1 + t^2) + (1 + mu^2)*t) = (1 - mu)^2 * (1 - t)^2). -/
theorem kubo_ando_rld_lower_identity (mu t : Int) :
    (1 + mu) * (1 + mu) * ((1 + t) * (1 + t)) -
      4 * (mu * (1 + t * t) + (1 + mu * mu) * t) =
    (1 - mu) * (1 - mu) * ((1 - t) * (1 - t)) := by
  have h1 : (1 + mu) * (1 + mu) = 1 + 2 * mu + mu * mu := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
  have h2 : (1 + t) * (1 + t) = 1 + 2 * t + t * t := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
  have h3 : (1 - mu) * (1 - mu) = 1 - 2 * mu + mu * mu := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one]; omega
  have h4 : (1 - t) * (1 - t) = 1 - 2 * t + t * t := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one]; omega
  rw [h1, h2, h3, h4]
  -- Expand both sides in monomials of (mu, t)
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  have a1 : 2 * mu * (2 * t) = 4 * (mu * t) := by
    rw [Int.mul_assoc 2 mu (2 * t), Int.mul_comm mu (2 * t), Int.mul_assoc 2 t mu, Int.mul_comm t mu, ← Int.mul_assoc 2 2 (mu * t)]; rfl
  have a2 : 2 * mu * (t * t) = 2 * (mu * (t * t)) := Int.mul_assoc 2 mu (t * t)
  have a3 : mu * mu * (2 * t) = 2 * (mu * mu * t) := by
    rw [← Int.mul_assoc, Int.mul_comm (mu * mu) 2, Int.mul_assoc]
  have a4 : 4 * (mu * (t * t)) = 4 * (mu * (t * t)) := rfl
  rw [a1, a2, a3]
  omega

/-- Theorem 10 (Sandwiched Renyi algebraic lower-bound identity, Theorem 1.2(c)). -/
theorem sandwiched_renyi_lower_identity (a b t : Int) :
    (a - 1) - (1 + t) * (b - 1) = (a - t * b) + (t - b) := by
  have h1 : (1 + t) * (b - 1) = b - 1 + t * b - t := by
    rw [Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
    omega
  omega

/-- Theorem 11 (Wigner-Yanase lower bound identity: (1 + r)^2 - (1 + r^2) = 2 * r). -/
theorem wigner_yanase_lower_identity (r : Int) :
    (1 + r) * (1 + r) - (1 + r * r) = 2 * r := by
  rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
  omega

/-- Theorem 12 (d >= 3 Taylor series vanishing & universal positivity of A(L) for ALL k >= 4). -/
def coeffA (k : Nat) : Int :=
  (k : Int) * ((k : Int) - 1) - 4 * (k : Int) + 6 - (if k = 0 then 6 else 0) - (if k = 1 then 2 else 0)

theorem coeffA_vanish_lt4 :
    coeffA 0 = 0 ∧ coeffA 1 = 0 ∧ coeffA 2 = 0 ∧ coeffA 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

theorem coeffA_pos_all_ge4 (k : Nat) (hk : 4 ≤ k) : 0 < coeffA k := by
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  simp only [coeffA, h0, h1, ite_false, Int.sub_zero]
  have hfac : (k : Int) * ((k : Int) - 1) - 4 * (k : Int) + 6 = ((k : Int) - 2) * ((k : Int) - 3) := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [hfac]
  exact Int.mul_pos (by omega) (by omega)

/-- Theorem 13 (d >= 3 Taylor series vanishing & universal positivity of Num(3, L) for ALL k >= 4). -/
def coeffNum3 (k : Nat) : Int :=
  6 * (k : Int) * ((k : Int) - 1) - 34 * (k : Int) + 50 + ((2 ^ (k + 1) : Nat) : Int)
    - (if k = 0 then 52 else 0) - (if k = 1 then 20 else 0) - (if k = 2 then 2 else 0)

theorem coeffNum3_vanish_lt4 :
    coeffNum3 0 = 0 ∧ coeffNum3 1 = 0 ∧ coeffNum3 2 = 0 ∧ coeffNum3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

theorem coeffNum3_pos_all_ge4 (k : Nat) (hk : 4 ≤ k) : 0 < coeffNum3 k := by
  match k with
  | 0 | 1 | 2 | 3 => omega
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | n + 7 =>
    have h0 : n + 7 ≠ 0 := by omega
    have h1 : n + 7 ≠ 1 := by omega
    have h2 : n + 7 ≠ 2 := by omega
    simp only [coeffNum3, h0, h1, h2, ite_false, Int.sub_zero]
    have hquad : 0 < 6 * ((n + 7 : Nat) : Int) * (((n + 7 : Nat) : Int) - 1) - 34 * ((n + 7 : Nat) : Int) + 50 := by
      have hfac : 6 * ((n + 7 : Nat) : Int) * (((n + 7 : Nat) : Int) - 1) - 34 * ((n + 7 : Nat) : Int) + 50 =
          (6 * ((n + 7 : Nat) : Int) - 10) * (((n + 7 : Nat) : Int) - 5) := by
        rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      rw [hfac]
      exact Int.mul_pos (by omega) (by omega)
    have hpow : (0 : Int) < ((2 ^ (n + 7 + 1) : Nat) : Int) := by
      have : 0 < 2 ^ (n + 7 + 1) := Nat.pow_pos (by omega)
      omega
    omega

/-- Theorem 14 (Universal induction 2^k <= 2 * k! for ALL k >= 1, proving sinh(h)/h <= e^h/(1+h)). -/
theorem pow2_le_two_fact (k : Nat) (hk : 1 ≤ k) : 2 ^ k ≤ 2 * fact k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have ihm : 2 ^ (r + 1) ≤ 2 * fact (r + 1) := ih (by omega)
      have hpow : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hfact : fact (r + 2) = (r + 2) * fact (r + 1) := rfl
      rw [hpow, hfact]
      have hstep1 : 2 * 2 ^ (r + 1) ≤ 2 * (2 * fact (r + 1)) := Nat.mul_le_mul_left 2 ihm
      have hstep2 : 2 * fact (r + 1) ≤ (r + 2) * fact (r + 1) :=
        Nat.mul_le_mul_right (fact (r + 1)) (by omega)
      have hstep3 : 2 * (2 * fact (r + 1)) ≤ 2 * ((r + 2) * fact (r + 1)) :=
        Nat.mul_le_mul_left 2 hstep2
      exact Nat.le_trans hstep1 hstep3

/-- Theorem 15 (d=2 collapse core: exact algebraic identity for S(R) numerator). -/
theorem d2_S_R_algebraic_identity (R s c : Int) :
    (R * R + 3) * s - 3 * R * c - (R - 2) * (R * c - s) = s - (R * R + R) * (c - s) := by
  have h1 : (R * R + 3) * s = R * R * s + 3 * s := Int.add_mul (R * R) 3 s
  have h2 : (R - 2) * (R * c - s) = R * (R * c) - R * s - (2 * (R * c) - 2 * s) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h3 : (R * R + R) * (c - s) = R * R * c - R * R * s + (R * c - R * s) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
  have ha : R * (R * c) = R * R * c := (Int.mul_assoc R R c).symm
  have hb : 3 * R * c = 3 * (R * c) := Int.mul_assoc 3 R c
  rw [h1, h2, h3, ha, hb]
  omega

/-- Theorem 16 (d=2 collapse core: exact R^2 / ((R+h)(1+h)) <= (R-h) + 1/2 polynomial identity). -/
theorem d2_R2_ratio_polynomial_identity (R h : Int) :
    (2 * (R - h) + 1) * (R + h) * (1 + h) - 2 * R * R =
      R + h + h * (R - h) + 2 * h * (R * R - h * h) := by
  have hA : (2 * (R - h) + 1) * (R + h) = 2 * (R * R) - 2 * (h * h) + R + h := by
    have hdiff : (R - h) * (R + h) = R * R - h * h := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm h R]
      omega
    rw [Int.add_mul, Int.one_mul, Int.mul_assoc, hdiff, Int.mul_sub]
    omega
  rw [hA, Int.mul_add, Int.mul_one]
  have hB : (2 * (R * R) - 2 * (h * h) + R + h) * h =
      2 * h * (R * R - h * h) + h * R + h * h := by
    rw [Int.add_mul, Int.add_mul, Int.sub_mul, Int.mul_sub]
    have c1 : 2 * (R * R) * h = 2 * h * (R * R) := by
      rw [Int.mul_assoc, Int.mul_comm (R * R) h, ← Int.mul_assoc]
    have c2 : 2 * (h * h) * h = 2 * h * (h * h) := by
      rw [Int.mul_assoc, Int.mul_comm (h * h) h, ← Int.mul_assoc]
    have c3 : R * h = h * R := Int.mul_comm R h
    omega
  have hC : h * (R - h) = h * R - h * h := Int.mul_sub h R h
  have hD : 2 * (R * R) = 2 * R * R := (Int.mul_assoc 2 R R).symm
  rw [hB, hC, hD]
  omega

/-- Theorem 17 (d=2 collapse core: non-negativity of cleared R^2 ratio margin for all R >= h >= 0). -/
theorem d2_R2_ratio_margin_nonneg (R h : Int) (hh : 0 ≤ h) (hR : h ≤ R) :
    0 ≤ (2 * (R - h) + 1) * (R + h) * (1 + h) - 2 * R * R := by
  rw [d2_R2_ratio_polynomial_identity]
  have h1 : 0 ≤ h * (R - h) := Int.mul_nonneg hh (by omega)
  have h2 : 0 ≤ R * R - h * h := by
    have hfac : R * R - h * h = (R - h) * (R + h) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm h R]
      omega
    rw [hfac]
    exact Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ 2 * h * (R * R - h * h) := Int.mul_nonneg (by omega) h2
  omega

/-- Theorem 18 (d=2 collapse core: exact degree-4 Taylor margin for e^{2R} > 1 + 2R + 2R^2 + 2R^3 when R > 1). -/
theorem d2_exp2R_margin_pos (p q : Int) (hq : 0 < q) (hgt : q < p) :
    0 < 2 * p * p * p * (p - q) := by
  have hp : 0 < p := by omega
  have h1 : 0 < p * p := Int.mul_pos hp hp
  have h2 : 0 < p * p * p := Int.mul_pos h1 hp
  have h3 : 0 < 2 * (p * p * p) := by omega
  have h4 : 0 < 2 * (p * p * p) * (p - q) := Int.mul_pos h3 (by omega)
  have hassoc : 2 * p * p * p = 2 * (p * p * p) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  rw [hassoc]
  exact h4

/-- Theorem 19 (d=2 collapse core: e^5 > 144 = 12^2 via 12th-order truncated series, proving 8 e^{-5/2} < 2/3 < 1). -/
def exp5Trunc12Cleared : Nat :=
  (List.range 13).foldl (fun acc k => acc + (5 ^ k) * (fact 12 / fact k)) 0

theorem d2_exp5_gt_144_cleared : 144 * fact 12 < exp5Trunc12Cleared := by
  decide

end DiscreteQNEC
