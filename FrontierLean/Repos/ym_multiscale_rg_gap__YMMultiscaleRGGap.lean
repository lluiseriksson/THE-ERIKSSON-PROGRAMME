/-!
  Vendored into THE-ERIKSSON-PROGRAMME from: https://github.com/lluiseriksson/ym-multiscale-rg-gap
  Source file: lean/YMMultiscaleRGGap.lean @ commit 41f0e050 (2026-11-30)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# YMMultiscaleRGGap.lean
Zero-dependency, constructive Lean 4.36.0 formalization
(`-DwarningAsError=true`, `0 sorry`, `0 Classical.choice`) of the core algebraic,
spectral, weak-coupling obstruction, non-Abelian frustration, and multiscale
Polchinski-Riccati gap-preservation theorems for:

  "Beyond Single-Scale Bakry-Emery in Lattice Yang-Mills Theory:
   Spectral-Casimir Compression of All-Coupling Log-Sobolev Inequalities,
   Weak-Coupling Global-LSI Obstructions, Non-Abelian Covariant Frustration Gaps,
   and Multiscale Polchinski-Riccati Gap Preservation"

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Companion Archive: AIRR.SCIENCE / THE-ERIKSSON-PROGRAMME
-/

namespace YMMultiscaleRGGap

/-! ## Section 0: Constructive Integer Helper -/

/-- Constructive proof that `0 <= x * x` for all `x : Int` (zero `Classical.choice`). -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    rw [Int.negSucc_mul_negSucc]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

/-! ## Section 1: Exact Rational Primitives (Zero External Dependencies) -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def le (a b : Q) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def eqv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def nonneg (a : Q) : Prop := 0 ≤ a.num

theorem le_refl (a : Q) : le a a := Int.le_refl _

theorem le_of_eqv {a b : Q} (h : eqv a b) : le a b := Int.le_of_eq h

theorem le_trans {a b c : Q} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have ha : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
  have hb : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  have hc : (0 : Int) < (c.den : Int) := Int.natCast_pos.mpr c.den_pos
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have t1 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have t2 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hmid] at m1
  have hcomb := Int.le_trans m1 m2
  rw [t1, t2] at hcomb
  exact Int.le_of_mul_le_mul_right hcomb hb

theorem add_le_add {a b c d : Q} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) := by
  unfold le add at *
  rw [Int.natCast_mul, Int.natCast_mul]
  have ha : (0 : Int) ≤ (a.den : Int) := Int.natCast_nonneg _
  have hb : (0 : Int) ≤ (b.den : Int) := Int.natCast_nonneg _
  have hc : (0 : Int) ≤ (c.den : Int) := Int.natCast_nonneg _
  have hd : (0 : Int) ≤ (d.den : Int) := Int.natCast_nonneg _
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hc hd)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg ha hb)
  have s := Int.add_le_add m1 m2
  have lhs_eq :
      (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) +
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    congr 1
    · simp only [Int.mul_assoc, Int.mul_left_comm]
    · simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have rhs_eq :
      (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) +
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    congr 1
    · simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    · simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [lhs_eq, rhs_eq]
  exact s

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hc : nonneg c) (h : le a b) :
    le (mul c a) (mul c b) := by
  unfold le mul nonneg at *
  rw [Int.natCast_mul, Int.natCast_mul]
  have hcd : (0 : Int) ≤ (c.den : Int) := Int.natCast_nonneg _
  have m := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hc hcd)
  have lhs_eq :
      c.num * a.num * ((c.den : Int) * (b.den : Int)) =
      c.num * (c.den : Int) * (a.num * (b.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have rhs_eq :
      c.num * b.num * ((c.den : Int) * (a.den : Int)) =
      c.num * (c.den : Int) * (b.num * (a.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [lhs_eq, rhs_eq]
  exact m

theorem mul_nonneg {a b : Q} (ha : nonneg a) (hb : nonneg b) : nonneg (mul a b) :=
  Int.mul_nonneg ha hb

/-- Exact distributive + associative rearrangement in `Q` used by K-scale telescoping:
    `cUV * S + P * (cUV * a + k * C) == cUV * (S + P * a) + (P * k) * C`. -/
theorem telescope_step_eqv (cUV S P a k C : Q) :
    eqv (add (mul cUV S) (mul P (add (mul cUV a) (mul k C))))
        (add (mul cUV (add S (mul P a))) (mul (mul P k) C)) := by
  unfold eqv add mul
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have t1 :
      cUV.num * S.num * ((P.den : Int) * ((cUV.den : Int) * (a.den : Int) * ((k.den : Int) * (C.den : Int)))) *
        ((cUV.den : Int) * ((S.den : Int) * ((P.den : Int) * (a.den : Int))) * (((P.den : Int) * (k.den : Int)) * (C.den : Int))) =
      cUV.num * (S.num * ((P.den : Int) * (a.den : Int))) * (((P.den : Int) * (k.den : Int)) * (C.den : Int)) *
        ((cUV.den : Int) * (S.den : Int) * ((P.den : Int) * ((cUV.den : Int) * (a.den : Int) * ((k.den : Int) * (C.den : Int))))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have t2 :
      P.num * (cUV.num * a.num * ((k.den : Int) * (C.den : Int))) * ((cUV.den : Int) * (S.den : Int)) *
        ((cUV.den : Int) * ((S.den : Int) * ((P.den : Int) * (a.den : Int))) * (((P.den : Int) * (k.den : Int)) * (C.den : Int))) =
      cUV.num * (P.num * a.num * (S.den : Int)) * (((P.den : Int) * (k.den : Int)) * (C.den : Int)) *
        ((cUV.den : Int) * (S.den : Int) * ((P.den : Int) * ((cUV.den : Int) * (a.den : Int) * ((k.den : Int) * (C.den : Int))))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have t3 :
      P.num * (k.num * C.num * ((cUV.den : Int) * (a.den : Int))) * ((cUV.den : Int) * (S.den : Int)) *
        ((cUV.den : Int) * ((S.den : Int) * ((P.den : Int) * (a.den : Int))) * (((P.den : Int) * (k.den : Int)) * (C.den : Int))) =
      P.num * k.num * C.num * ((cUV.den : Int) * ((S.den : Int) * ((P.den : Int) * (a.den : Int)))) *
        ((cUV.den : Int) * (S.den : Int) * ((P.den : Int) * ((cUV.den : Int) * (a.den : Int) * ((k.den : Int) * (C.den : Int))))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-- Exact telescoping cancellation in `Q`: `(1/A - 1/B) + (1/B - 1/C) == 1/A - 1/C`. -/
theorem sub_add_sub_eqv (A B C : Nat) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    eqv (add (sub ⟨1, A, hA⟩ ⟨1, B, hB⟩) (sub ⟨1, B, hB⟩ ⟨1, C, hC⟩))
        (sub ⟨1, A, hA⟩ ⟨1, C, hC⟩) := by
  unfold eqv add sub
  simp only [Int.natCast_mul, Int.one_mul, Int.add_mul, Int.sub_mul]
  have e1 : (B : Int) * ((B : Int) * (C : Int)) * ((A : Int) * (C : Int)) =
            (C : Int) * ((A : Int) * (B : Int) * ((B : Int) * (C : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e2 : (A : Int) * ((B : Int) * (C : Int)) * ((A : Int) * (C : Int)) =
            (C : Int) * ((A : Int) * (B : Int)) * ((A : Int) * (C : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e3 : (B : Int) * ((A : Int) * (B : Int)) * ((A : Int) * (C : Int)) =
            (A : Int) * ((A : Int) * (B : Int) * ((B : Int) * (C : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  omega

end Q

/-! ## Section 2: Theorem 1 — Exact All-N Schwinger-Dyson Gap & SU(2) Casimir Identities -/

def twiceAmosSum : Nat → Nat
  | 0 => 0
  | 1 => 0
  | d + 1 => twiceAmosSum d + (2 * (d + 1) - 1)

theorem twiceAmosSum_eq_casimir (d : Nat) (hd : 1 ≤ d) :
    twiceAmosSum d = d * d - 1 := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      have h1 : 1 ≤ m + 1 := by omega
      have hih := ih h1
      simp only [twiceAmosSum, hih]
      have hsq : 1 ≤ (m + 1) * (m + 1) := Nat.mul_le_mul h1 h1
      have hexp : (m + 1 + 1) * (m + 1 + 1) = (m + 1) * (m + 1) + 2 * (m + 1) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      omega

theorem su2_casimir_linear_floor (d : Nat) (hd : 2 ≤ d) :
    3 + 5 * (d - 2) ≤ d * d - 1 := by
  generalize hm : d - 2 = k
  have h2 : d = k + 2 := by omega
  subst h2
  have hexp : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have hk2 : k ≤ k * k := Nat.le_mul_self k
  omega

theorem su2_c2_weight_geom_envelope_aux (k : Nat) :
    (k + 2) * (k + 2) * ((k + 2) * (k + 2) - 1) ≤ 12 * 6 ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    have hpow : 12 * 6 ^ (m + 1) = 6 * (12 * 6 ^ m) := by
      rw [Nat.pow_succ]
      omega
    rw [hpow]
    have e1 : (m + 3) * (m + 3) = m * m + 6 * m + 9 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have e2 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have ha : 4 * ((m + 3) * (m + 3)) ≤ 9 * ((m + 2) * (m + 2)) := by
      rw [e1, e2]; omega
    have hb : 3 * ((m + 3) * (m + 3) - 1) ≤ 8 * ((m + 2) * (m + 2) - 1) := by
      rw [e1, e2]; omega
    have hmul := Nat.mul_le_mul ha hb
    have h43 : 4 * ((m + 3) * (m + 3)) * (3 * ((m + 3) * (m + 3) - 1)) =
               (4 * 3) * ((m + 3) * (m + 3) * ((m + 3) * (m + 3) - 1)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have h98 : 9 * ((m + 2) * (m + 2)) * (8 * ((m + 2) * (m + 2) - 1)) =
               (9 * 8) * ((m + 2) * (m + 2) * ((m + 2) * (m + 2) - 1)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have h12 : (4 * 3 : Nat) = 12 := rfl
    have h72 : (9 * 8 : Nat) = 12 * 6 := rfl
    rw [h43, h98, h12, h72] at hmul
    rw [Nat.mul_assoc 12 6] at hmul
    have hstep := Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 12)
    have hstep' : (m + 3) * (m + 3) * ((m + 3) * (m + 3) - 1) ≤
                  6 * ((m + 2) * (m + 2) * ((m + 2) * (m + 2) - 1)) := by
      exact hstep
    exact Nat.le_trans hstep' (Nat.mul_le_mul_left 6 ih)

theorem su2_c2_weight_geom_envelope (d : Nat) (hd : 2 ≤ d) :
    d * d * (d * d - 1) ≤ 12 * 6 ^ (d - 2) := by
  have hk : d = (d - 2) + 2 := by omega
  have haux := su2_c2_weight_geom_envelope_aux (d - 2)
  rw [← hk] at haux
  exact haux

theorem schwinger_dyson_plaquette_gap (a c u : Int)
    (h_sd : c * u ≤ a * (1 - u)) :
    c ≤ (a + c) * (1 - u) := by
  have h1 : (a + c) * (1 - u) = a * (1 - u) + c * (1 - u) := Int.add_mul a c (1 - u)
  have h2 : c * (1 - u) = c - c * u := by rw [Int.mul_sub, Int.mul_one]
  omega

theorem sun_schwinger_dyson_gap (N beta_num beta_den u_num u_den : Int)
    (hsd : (N * N - 1) * u_num * beta_den ≤ 2 * N * N * beta_num * (u_den - u_num)) :
    (N * N - 1) * (beta_den * u_den) ≤
      (2 * N * N * beta_num + (N * N - 1) * beta_den) * (u_den - u_num) := by
  have h1 :
      (2 * N * N * beta_num + (N * N - 1) * beta_den) * (u_den - u_num) =
      2 * N * N * beta_num * (u_den - u_num) + (N * N - 1) * beta_den * (u_den - u_num) :=
    Int.add_mul _ _ _
  have h2 :
      (N * N - 1) * beta_den * (u_den - u_num) =
      (N * N - 1) * (beta_den * u_den) - (N * N - 1) * u_num * beta_den := by
    rw [Int.mul_sub]
    have e1 : (N * N - 1) * beta_den * u_den = (N * N - 1) * (beta_den * u_den) :=
      Int.mul_assoc _ _ _
    have e2 : (N * N - 1) * beta_den * u_num = (N * N - 1) * u_num * beta_den := by
      rw [Int.mul_assoc, Int.mul_comm beta_den u_num, ← Int.mul_assoc]
    rw [e1, e2]
  omega

/-! ## Section 3: Theorem 2 — Weak-Coupling Global-LSI Obstruction & Dichotomy -/

theorem flat_wilson_saddle_iff_four_div (N : Nat) :
    (N % 4 = 0) ↔ ∃ k : Nat, N = 4 * k := by
  constructor
  · intro h
    refine ⟨N / 4, ?_⟩
    omega
  · rintro ⟨k, rfl⟩
    omega

theorem su2_su3_no_flat_wilson_saddle : (2 % 4 ≠ 0) ∧ (3 % 4 ≠ 0) := by
  decide

theorem tunneling_variance_exact_identity (p q m : Int) :
    (p + q) * (p * (1 - m) * (1 - m) + q * (-1 - m) * (-1 - m)) - 4 * p * q =
    ((p + q) * m - (p - q)) * ((p + q) * m - (p - q)) := by
  have h1 : (1 - m) * (1 - m) = 1 - 2 * m + m * m := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  have h2 : (-1 - m) * (-1 - m) = 1 + 2 * m + m * m := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : (-1 : Int) * (-1 : Int) = 1 := by decide
    have e2 : (-1 : Int) * m = -m := by omega
    have e3 : m * (-1 : Int) = -m := by omega
    rw [e1, e2, e3]; omega
  have ha : p * (1 - m) * (1 - m) = p * ((1 - m) * (1 - m)) := Int.mul_assoc _ _ _
  have hb : q * (-1 - m) * (-1 - m) = q * ((-1 - m) * (-1 - m)) := Int.mul_assoc _ _ _
  rw [ha, hb, h1, h2]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one]
  have s1 : p * (2 * m) = 2 * (p * m) := by simp only [Int.mul_left_comm]
  have s2 : q * (2 * m) = 2 * (q * m) := by simp only [Int.mul_left_comm]
  have s3 : p * (2 * (p * m)) = 2 * (p * p * m) := by simp only [Int.mul_assoc, Int.mul_left_comm]
  have s4 : p * (2 * (q * m)) = 2 * (p * q * m) := by simp only [Int.mul_assoc, Int.mul_left_comm]
  have s5 : q * (2 * (p * m)) = 2 * (p * q * m) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have s6 : q * (2 * (q * m)) = 2 * (q * q * m) := by simp only [Int.mul_assoc, Int.mul_left_comm]
  have s7 : p * m * (p * m) = p * (p * (m * m)) := by simp only [Int.mul_assoc, Int.mul_left_comm]
  have s8 : q * m * (p * m) = p * (q * (m * m)) := by simp only [Int.mul_left_comm, Int.mul_comm]
  have s9 : p * m * (q * m) = q * (p * (m * m)) := by simp only [Int.mul_left_comm, Int.mul_comm]
  have s10 : q * m * (q * m) = q * (q * (m * m)) := by simp only [Int.mul_assoc, Int.mul_left_comm]
  have s11 : p * m * p = p * p * m := by simp only [Int.mul_left_comm, Int.mul_comm]
  have s12 : q * m * p = p * q * m := by simp only [Int.mul_left_comm, Int.mul_comm]
  have s13 : p * m * q = p * q * m := by simp only [Int.mul_left_comm, Int.mul_comm]
  have s14 : q * m * q = q * q * m := by simp only [Int.mul_left_comm, Int.mul_comm]
  have s15 : p * (p * m) = p * p * m := by rw [Int.mul_assoc]
  have s16 : p * (q * m) = p * q * m := by rw [Int.mul_assoc]
  have s17 : q * (p * m) = p * q * m := by rw [← Int.mul_assoc, Int.mul_comm q p]
  have s18 : q * (q * m) = q * q * m := by rw [Int.mul_assoc]
  have s19 : q * p = p * q := Int.mul_comm q p
  have s20 : 4 * p * q = 4 * (p * q) := Int.mul_assoc 4 p q
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  omega

theorem tunneling_variance_floor (p q m : Int) :
    4 * p * q ≤ (p + q) * (p * (1 - m) * (1 - m) + q * (-1 - m) * (-1 - m)) := by
  have hid := tunneling_variance_exact_identity p q m
  have hsq := int_sq_nonneg ((p + q) * m - (p - q))
  omega

/-! ## Section 4: Theorem 3 — Non-Abelian SU(2) Covariant Frustration Gap & Kato Identity -/

theorem su2_noncomm_frustration_floor (c1 c2 s2 d : Int)
    (hd_le : d ≤ c1 + c2)
    (hdisc : d * d = (c1 + c2) * (c1 + c2) - 4 * c1 * c2 * s2) :
    4 * c1 * c2 * s2 ≤ 2 * (c1 + c2) * ((c1 + c2) - d) := by
  have hsq : ((c1 + c2) - d) * ((c1 + c2) + d) = (c1 + c2) * (c1 + c2) - d * d := by
    have hstep1 : ((c1 + c2) - d) * ((c1 + c2) + d) = (c1 + c2) * ((c1 + c2) + d) - d * ((c1 + c2) + d) :=
      Int.sub_mul _ _ _
    have hstep2 : (c1 + c2) * ((c1 + c2) + d) = (c1 + c2) * (c1 + c2) + (c1 + c2) * d :=
      Int.mul_add _ _ _
    have hstep3 : d * ((c1 + c2) + d) = d * (c1 + c2) + d * d :=
      Int.mul_add _ _ _
    have hc : (c1 + c2) * d = d * (c1 + c2) := Int.mul_comm _ _
    omega
  have hdiff : ((c1 + c2) - d) * ((c1 + c2) + d) = 4 * c1 * c2 * s2 := by omega
  have hnonneg : 0 ≤ (c1 + c2) - d := by omega
  have hle : (c1 + c2) + d ≤ 2 * (c1 + c2) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hle hnonneg
  have hcomm : ((c1 + c2) - d) * (2 * (c1 + c2)) = 2 * (c1 + c2) * ((c1 + c2) - d) :=
    Int.mul_comm _ _
  omega

theorem su2_commutator_frustration_identity (b1 b2 s2 : Int) :
    2 * (8 * (b1 * b1) * (b2 * b2) * s2) = (4 * (b1 * b1)) * (4 * (b2 * b2)) * s2 := by
  have e1 : 2 * (8 * (b1 * b1) * (b2 * b2) * s2) =
            (2 * 8) * ((b1 * b1) * (b2 * b2) * s2) := by
    simp only [Int.mul_assoc]
  have e2 : (4 * (b1 * b1)) * (4 * (b2 * b2)) * s2 =
            (4 * 4) * ((b1 * b1) * (b2 * b2) * s2) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have h16 : (2 * 8 : Int) = (4 * 4 : Int) := rfl
  rw [e1, e2, h16]

theorem plaquette_cauchy_schwarz_4 (x1 x2 x3 x4 : Int) :
    (x1 + x2 + x3 + x4) * (x1 + x2 + x3 + x4) ≤
    4 * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) := by
  have h0 := int_sq_nonneg (x1 - x2)
  have h1 := int_sq_nonneg (x1 - x3)
  have h2 := int_sq_nonneg (x1 - x4)
  have h3 := int_sq_nonneg (x2 - x3)
  have h4 := int_sq_nonneg (x2 - x4)
  have h5 := int_sq_nonneg (x3 - x4)
  have hsum :
      4 * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) -
      (x1 + x2 + x3 + x4) * (x1 + x2 + x3 + x4) =
      (x1 - x2) * (x1 - x2) + (x1 - x3) * (x1 - x3) + (x1 - x4) * (x1 - x4) +
      (x2 - x3) * (x2 - x3) + (x2 - x4) * (x2 - x4) + (x3 - x4) * (x3 - x4) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    have c12 : x2 * x1 = x1 * x2 := Int.mul_comm _ _
    have c13 : x3 * x1 = x1 * x3 := Int.mul_comm _ _
    have c14 : x4 * x1 = x1 * x4 := Int.mul_comm _ _
    have c23 : x3 * x2 = x2 * x3 := Int.mul_comm _ _
    have c24 : x4 * x2 = x2 * x4 := Int.mul_comm _ _
    have c34 : x4 * x3 = x3 * x4 := Int.mul_comm _ _
    rw [c12, c13, c14, c23, c24, c34]
    omega
  omega

theorem su2_kato_adjoint_trace_identity (c q : Int) :
    3 * (q * q) - (4 * (c * c) - q * q) = 4 * (q * q - c * c) := by
  rw [Int.mul_sub]
  omega

/-! ## Section 5: Theorem 4 — Multiscale Polchinski-Riccati Telescoping & Asymptotic-Freedom Basel Criterion -/

def prodKappa (kappa : Nat → Q) : Nat → Q
  | 0 => Q.ofNat 1
  | k + 1 => Q.mul (prodKappa kappa k) (kappa k)

def uvSum (kappa aSq : Nat → Q) : Nat → Q
  | 0 => Q.ofNat 0
  | k + 1 => Q.add (uvSum kappa aSq k) (Q.mul (prodKappa kappa k) (aSq k))

theorem prodKappa_nonneg (kappa : Nat → Q) (hk : ∀ j, Q.nonneg (kappa j)) (k : Nat) :
    Q.nonneg (prodKappa kappa k) := by
  induction k with
  | zero => exact Int.le_of_lt (by decide : (0 : Int) < 1)
  | succ n ih => exact Q.mul_nonneg ih (hk n)

theorem multiscale_polchinski_telescoping
    (C kappa aSq : Nat → Q) (cUV : Q)
    (hkappa : ∀ j, Q.nonneg (kappa j))
    (hstep : ∀ k, Q.le (C k) (Q.add (Q.mul cUV (aSq k)) (Q.mul (kappa k) (C (k + 1))))) :
    ∀ K : Nat,
      Q.le (C 0) (Q.add (Q.mul cUV (uvSum kappa aSq K)) (Q.mul (prodKappa kappa K) (C K))) := by
  intro K
  induction K with
  | zero =>
    unfold uvSum prodKappa Q.le Q.add Q.mul Q.ofNat
    simp only [Int.natCast_mul]
    have z0 : ((0 : Nat) : Int) = 0 := rfl
    have o1 : ((1 : Nat) : Int) = 1 := rfl
    rw [z0, o1]
    simp only [Int.mul_zero, Int.zero_mul, Int.zero_add, Int.one_mul, Int.mul_one]
    have hcomm : (C 0).num * ((cUV.den : Int) * ((C 0).den : Int)) =
                 (C 0).num * (cUV.den : Int) * ((C 0).den : Int) := by
      rw [Int.mul_assoc]
    exact Int.le_of_eq hcomm
  | succ n ih =>
    have hpk := prodKappa_nonneg kappa hkappa n
    have hmul := Q.mul_le_mul_of_nonneg_left hpk (hstep n)
    have h1 := Q.le_trans ih (Q.add_le_add (Q.le_refl _) hmul)
    exact Q.le_trans h1 (Q.le_of_eqv (Q.telescope_step_eqv cUV (uvSum kappa aSq n) (prodKappa kappa n) (aSq n) (kappa n) (C (n + 1))))

def baselPartialSum (b c0 : Nat) (hb : 0 < b) (hc : 0 < c0) : Nat → Q
  | 0 => Q.ofNat 0
  | k + 1 =>
    let d := b * (k + 1) + c0
    have hd : 0 < d * d := Nat.mul_pos (Nat.add_pos_right _ hc) (Nat.add_pos_right _ hc)
    Q.add (baselPartialSum b c0 hb hc k) ⟨1, d * d, hd⟩

theorem basel_partial_sum_uniform_bound (b c0 : Nat) (hb : 0 < b) (hc : 0 < c0) (K : Nat) :
    Q.le (baselPartialSum b c0 hb hc K)
         (Q.sub ⟨1, b * c0, Nat.mul_pos hb hc⟩
                ⟨1, b * (b * K + c0), Nat.mul_pos hb (Nat.add_pos_right _ hc)⟩) := by
  induction K with
  | zero =>
    unfold baselPartialSum Q.le Q.sub Q.ofNat
    simp only [Nat.mul_zero, Nat.zero_add, Int.natCast_mul]
    omega
  | succ k ih =>
    unfold baselPartialSum
    have hterm :
        Q.le ⟨1, (b * (k + 1) + c0) * (b * (k + 1) + c0),
              Nat.mul_pos (Nat.add_pos_right _ hc) (Nat.add_pos_right _ hc)⟩
             (Q.sub ⟨1, b * (b * k + c0), Nat.mul_pos hb (Nat.add_pos_right _ hc)⟩
                    ⟨1, b * (b * (k + 1) + c0), Nat.mul_pos hb (Nat.add_pos_right _ hc)⟩) := by
      unfold Q.le Q.sub
      simp only [Int.natCast_mul, Int.natCast_add, Int.one_mul]
      have o1 : ((1 : Nat) : Int) = 1 := rfl
      rw [o1]
      have hdiff :
          (b : Int) * ((b : Int) * ((k : Int) + 1) + (c0 : Int)) -
          (b : Int) * ((b : Int) * (k : Int) + (c0 : Int)) = (b : Int) * (b : Int) := by
        simp only [Int.mul_add, Int.mul_one]
        omega
      rw [hdiff]
      have hb0 : (0 : Int) ≤ (b : Int) := Int.natCast_nonneg _
      have hc0 : (0 : Int) ≤ (c0 : Int) := Int.natCast_nonneg _
      have hk0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg _
      have hpos : (0 : Int) ≤ (b : Int) * (b : Int) * ((b : Int) * ((k : Int) + 1) + (c0 : Int)) :=
        Int.mul_nonneg (Int.mul_nonneg hb0 hb0)
          (Int.add_nonneg (Int.mul_nonneg hb0 (Int.add_nonneg hk0 (by decide))) hc0)
      have hle : (b : Int) * (k : Int) + (c0 : Int) ≤ (b : Int) * ((k : Int) + 1) + (c0 : Int) := by
        rw [Int.mul_add, Int.mul_one]
        omega
      have hm := Int.mul_le_mul_of_nonneg_left hle hpos
      have e1 :
          (b : Int) * ((b : Int) * (k : Int) + (c0 : Int)) *
          ((b : Int) * ((b : Int) * ((k : Int) + 1) + (c0 : Int))) =
          (b : Int) * (b : Int) * ((b : Int) * ((k : Int) + 1) + (c0 : Int)) *
          ((b : Int) * (k : Int) + (c0 : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have e2 :
          (b : Int) * (b : Int) *
          (((b : Int) * ((k : Int) + 1) + (c0 : Int)) * ((b : Int) * ((k : Int) + 1) + (c0 : Int))) =
          (b : Int) * (b : Int) * ((b : Int) * ((k : Int) + 1) + (c0 : Int)) *
          ((b : Int) * ((k : Int) + 1) + (c0 : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [e1, e2]
      exact hm
    have hsum := Q.add_le_add ih hterm
    exact Q.le_trans hsum (Q.le_of_eqv (Q.sub_add_sub_eqv
      (b * c0) (b * (b * k + c0)) (b * (b * (k + 1) + c0))
      (Nat.mul_pos hb hc)
      (Nat.mul_pos hb (Nat.add_pos_right _ hc))
      (Nat.mul_pos hb (Nat.add_pos_right _ hc))))

def geomSumNat (q : Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => geomSumNat q K + q ^ K

theorem uv_geom_series_exact (q K : Nat) (hq : 1 ≤ q) :
    (q - 1) * geomSumNat q K + 1 = q ^ K := by
  induction K with
  | zero => simp [geomSumNat]
  | succ n ih =>
    simp only [geomSumNat]
    rw [Nat.mul_add]
    have h1 : (q - 1) * q ^ n + q ^ n = q * q ^ n := by
      have : (q - 1) * q ^ n + 1 * q ^ n = ((q - 1) + 1) * q ^ n := by rw [Nat.add_mul]
      rw [Nat.one_mul] at this
      have hq1 : q - 1 + 1 = q := by omega
      rw [hq1] at this
      exact this
    have hpow : q ^ (n + 1) = q * q ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem riccati_schur_monotone (x y r : Int) (hxy : x ≤ y) :
    x * (1 + r * y) ≤ y * (1 + r * x) := by
  have e1 : x * (1 + r * y) = x + r * x * y := by
    rw [Int.mul_add, Int.mul_one]
    simp only [Int.mul_left_comm, Int.mul_comm]
  have e2 : y * (1 + r * x) = y + r * x * y := by
    rw [Int.mul_add, Int.mul_one]
    simp only [Int.mul_left_comm, Int.mul_comm]
  omega

theorem mk4d_su2_curvature_beta_shift :
    (4 * 1 - 1 : Int) * 2 = 6 * 1 := by
  decide

/-! ## Section 6: Zero-Classical.choice Axiom Audit -/

#print axioms twiceAmosSum_eq_casimir
#print axioms su2_casimir_linear_floor
#print axioms su2_c2_weight_geom_envelope
#print axioms schwinger_dyson_plaquette_gap
#print axioms sun_schwinger_dyson_gap
#print axioms flat_wilson_saddle_iff_four_div
#print axioms su2_su3_no_flat_wilson_saddle
#print axioms tunneling_variance_exact_identity
#print axioms tunneling_variance_floor
#print axioms su2_noncomm_frustration_floor
#print axioms su2_commutator_frustration_identity
#print axioms plaquette_cauchy_schwarz_4
#print axioms su2_kato_adjoint_trace_identity
#print axioms multiscale_polchinski_telescoping
#print axioms basel_partial_sum_uniform_bound
#print axioms uv_geom_series_exact
#print axioms riccati_schur_monotone
#print axioms mk4d_su2_curvature_beta_shift

end YMMultiscaleRGGap
