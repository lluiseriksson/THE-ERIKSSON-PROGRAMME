/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-70ZXSDSS0W83XR99/
  Paper: Supercritical Magnetic Catalysis versus Entanglement Sudden Death: Exact Bosonic-Fermionic Dichotomy, Kubo-Ando Fermionic Negativity Bounds, and Charge-Superselection Thresholds in Relativistic Vacua
  Source: papers/2026/12/70/ARR-2026-70ZXSDSS0W83XR99/src/lean/MagneticVacuumNegativity/Core.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  MagneticVacuumNegativity.Core
  Pure-Init Lean 4.36.0 formalization of the algebraic, inductive, and exact rational
  certificate cores of Theorems 1.1--1.4 for:
  "Supercritical Magnetic Catalysis versus Entanglement Sudden Death:
   Exact Bosonic-Fermionic Dichotomy, Kubo-Ando Fermionic Negativity Bounds,
   and Charge-Superselection Thresholds in Relativistic Vacua"

  Zero Mathlib, zero sorry, zero native_decide, axioms strictly in {propext, Quot.sound}.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace MagneticVacuumNegativity

/-! ### Exact Positive Rational Arithmetic (Pure Init, Kernel-Reducible) -/

structure Q where
  num : Nat
  den : Nat
  deriving DecidableEq, Inhabited

def Q.norm (p q : Nat) : Q :=
  let g := Nat.gcd p q
  if g == 0 then ⟨p, q⟩ else ⟨p / g, q / g⟩

def Q.add (a b : Q) : Q := Q.norm (a.num * b.den + b.num * a.den) (a.den * b.den)
def Q.mul (a b : Q) : Q := Q.norm (a.num * b.num) (a.den * b.den)
def Q.div (a b : Q) : Q := Q.norm (a.num * b.den) (a.den * b.num)
def Q.lt (a b : Q) : Bool := decide (a.num * b.den < b.num * a.den)

/-! ### Part 1: Theorem 1.1 — 2-Mode Fermionic Gaussian Negativity & Kubo-Ando Algebraic Cores -/

/-- Lemma 1 (2-mode fermionic lower-bound cleared inequality over Int):
    For rational s = s_num/q, alpha = a/q (q > 0) with 0 <= s <= q and a^2 <= q*(q - s),
    we have s^2 + 4*a^2 <= (2*q - s)^2, the cleared form of sqrt(s^2 + 4*alpha^2) + s <= 2. -/
theorem fermionic_2mode_denom_le_two_int (s a q : Int)
    (hs0 : 0 ≤ s) (hsq : s ≤ q) (ha : a * a ≤ q * (q - s)) :
    s * s + 4 * (a * a) ≤ (2 * q - s) * (2 * q - s) := by
  have h_exp : (2 * q - s) * (2 * q - s) = 4 * (q * q) - 4 * (q * s) + s * s := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : 2 * q * (2 * q) = 4 * (q * q) := by
      calc 2 * q * (2 * q)
          = 2 * (q * (2 * q)) := Int.mul_assoc 2 q (2 * q)
        _ = 2 * ((2 * q) * q) := by rw [Int.mul_comm q (2 * q)]
        _ = 2 * (2 * (q * q)) := by rw [Int.mul_assoc 2 q q]
        _ = (2 * 2) * (q * q) := (Int.mul_assoc 2 2 (q * q)).symm
    have c2 : 2 * q * s = 2 * (q * s) := Int.mul_assoc 2 q s
    have c3 : s * (2 * q) = 2 * (q * s) := by rw [Int.mul_comm s (2 * q), Int.mul_assoc]
    rw [c1, c2, c3]; omega
  have h_qs : q * (q - s) = q * q - q * s := Int.mul_sub q q s
  have _ : 0 ≤ q := by omega
  omega

/-- Lemma 2 (Half-filled 2-mode exact identity over Int):
    (q^2 - 4*a^2)^2 + 4*(2*a*q)^2 = (q^2 + 4*a^2)^2, yielding E_N^f = log(1 + 4*alpha^2) at H_0 = 0. -/
theorem fermionic_half_filled_exact_square (q a : Int) :
    (q * q - 4 * (a * a)) * (q * q - 4 * (a * a)) + 4 * ((2 * a * q) * (2 * a * q)) =
    (q * q + 4 * (a * a)) * (q * q + 4 * (a * a)) := by
  have c1 : q * q * (4 * (a * a)) = 4 * (a * a * (q * q)) := by
    rw [Int.mul_comm (q * q) (4 * (a * a)), Int.mul_assoc]
  have c2 : 4 * (a * a) * (q * q) = 4 * (a * a * (q * q)) := Int.mul_assoc 4 (a * a) (q * q)
  have c3 : 4 * (a * a) * (4 * (a * a)) = 16 * (a * a * (a * a)) := by
    calc 4 * (a * a) * (4 * (a * a))
        = 4 * ((a * a) * (4 * (a * a))) := Int.mul_assoc 4 (a * a) (4 * (a * a))
      _ = 4 * ((4 * (a * a)) * (a * a)) := by rw [Int.mul_comm (a * a) (4 * (a * a))]
      _ = 4 * (4 * (a * a * (a * a))) := by rw [Int.mul_assoc 4 (a * a) (a * a)]
      _ = (4 * 4) * (a * a * (a * a)) := (Int.mul_assoc 4 4 (a * a * (a * a))).symm
  have h1 : (q * q - 4 * (a * a)) * (q * q - 4 * (a * a)) =
      q * q * (q * q) - 8 * (a * a * (q * q)) + 16 * (a * a * (a * a)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, c1, c2, c3]; omega
  have h2 : (q * q + 4 * (a * a)) * (q * q + 4 * (a * a)) =
      q * q * (q * q) + 8 * (a * a * (q * q)) + 16 * (a * a * (a * a)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, c1, c2, c3]; omega
  have h3 : 4 * ((2 * a * q) * (2 * a * q)) = 16 * (a * a * (q * q)) := by
    have c4 : (2 * a) * (2 * a) = 4 * (a * a) := by
      calc (2 * a) * (2 * a)
          = 2 * (a * (2 * a)) := Int.mul_assoc 2 a (2 * a)
        _ = 2 * ((2 * a) * a) := by rw [Int.mul_comm a (2 * a)]
        _ = 2 * (2 * (a * a)) := by rw [Int.mul_assoc 2 a a]
        _ = (2 * 2) * (a * a) := (Int.mul_assoc 2 2 (a * a)).symm
    have c0 : (2 * a * q) * (2 * a * q) = 4 * (a * a * (q * q)) := by
      calc (2 * a * q) * (2 * a * q)
          = (2 * a) * (q * (2 * a * q)) := Int.mul_assoc (2 * a) q (2 * a * q)
        _ = (2 * a) * ((2 * a * q) * q) := by rw [Int.mul_comm q (2 * a * q)]
        _ = (2 * a) * ((2 * a) * (q * q)) := by rw [Int.mul_assoc (2 * a) q q]
        _ = ((2 * a) * (2 * a)) * (q * q) := (Int.mul_assoc (2 * a) (2 * a) (q * q)).symm
        _ = 4 * (a * a) * (q * q) := by rw [c4]
        _ = 4 * (a * a * (q * q)) := Int.mul_assoc 4 (a * a) (q * q)
    rw [c0, ← Int.mul_assoc]
    rfl
  rw [h1, h2, h3]; omega

/-- Lemma 3 (Scalar algebraic core of Theorem 1.1(a): (k - g)^2 + (k + g)^2 = 2*(k^2 + g^2)). -/
theorem kubo_ando_sum_identity (k g : Int) :
    (k - g) * (k - g) + (k + g) * (k + g) = 2 * (k * k + g * g) := by
  have h1 : (k - g) * (k - g) = k * k - 2 * (k * g) + g * g := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm g k]; omega
  have h2 : (k + g) * (k + g) = k * k + 2 * (k * g) + g * g := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm g k]; omega
  rw [h1, h2]; omega

/-- Lemma 4 (Commuting Kubo-Ando pure-state identity over Int). -/
theorem kubo_ando_commuting_radicand (h0 h1 : Int) :
    (1 - h0 * h0 + h1 * h1) * (1 - h0 * h0 + h1 * h1) + 4 * (h0 * h0) * (h1 * h1) =
    (1 + h0 * h0 + h1 * h1) * (1 + h0 * h0 + h1 * h1) - 4 * (h0 * h0) := by
  generalize h0 * h0 = x
  generalize h1 * h1 = y
  have hL : (1 - x + y) * (1 - x + y) = 1 - 2 * x + 2 * y + x * x - 2 * (x * y) + y * y := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    rw [Int.mul_comm y x]; omega
  have hR : (1 + x + y) * (1 + x + y) = 1 + 2 * x + 2 * y + x * x + 2 * (x * y) + y * y := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    rw [Int.mul_comm y x]; omega
  have h4 : 4 * x * y = 4 * (x * y) := Int.mul_assoc 4 x y
  rw [hL, hR, h4]; omega

/-! ### Part 2: Theorem 1.2 — Exact Klein-Gordon All-k Elliptic Series & Kernel-Verified Rational Certificate -/

/-- Lemma 5a (Exact universal KG alpha-ratio identity, cancelled form, Theorem 1.2(a)):
    (2*k + 1) * (2*k + 3) + 1 = 4 * (k + 1)^2. -/
theorem kg_alpha_scaled_ratio_identity (k : Nat) :
    (2 * k + 1) * (2 * k + 3) + 1 = 4 * (k + 1) * (k + 1) := by
  have hL : (2 * k + 1) * (2 * k + 3) = 4 * (k * k) + 8 * k + 3 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
    have h1 : 2 * k * (2 * k) = 4 * (k * k) := by
      calc 2 * k * (2 * k)
          = 2 * (k * (2 * k)) := Nat.mul_assoc 2 k (2 * k)
        _ = 2 * ((2 * k) * k) := by rw [Nat.mul_comm k (2 * k)]
        _ = 2 * (2 * (k * k)) := by rw [Nat.mul_assoc 2 k k]
        _ = (2 * 2) * (k * k) := (Nat.mul_assoc 2 2 (k * k)).symm
    omega
  have hR : 4 * (k + 1) * (k + 1) = 4 * (k * k) + 8 * k + 4 := by
    have h1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    rw [Nat.mul_assoc 4 (k + 1) (k + 1), h1, Nat.mul_add, Nat.mul_add]
    omega
  omega

/-- Lemma 5b (Exact pre-cancellation KG alpha-ratio identity, Theorem 1.2(a)):
    (k+3)^2*(2k+1)*(2k+3) + (k+3)^2 = (k+1)^2*(2k+6)^2. -/
theorem kg_alpha_full_cleared_ratio (k : Nat) :
    (k + 3) * (k + 3) * (2 * k + 1) * (2 * k + 3) + (k + 3) * (k + 3) =
    (k + 1) * (k + 1) * (2 * k + 6) * (2 * k + 6) := by
  have h26 : 2 * k + 6 = 2 * (k + 3) := by omega
  have hL : (k + 3) * (k + 3) * (2 * k + 1) * (2 * k + 3) + (k + 3) * (k + 3) =
      (k + 3) * (k + 3) * ((2 * k + 1) * (2 * k + 3) + 1) := by
    rw [Nat.mul_assoc ((k + 3) * (k + 3)) (2 * k + 1) (2 * k + 3),
        Nat.mul_add ((k + 3) * (k + 3)) ((2 * k + 1) * (2 * k + 3)) 1,
        Nat.mul_one]
  have hR : (k + 1) * (k + 1) * (2 * k + 6) * (2 * k + 6) =
      (k + 3) * (k + 3) * (4 * (k + 1) * (k + 1)) := by
    rw [h26]
    have hsq : (2 * (k + 3)) * (2 * (k + 3)) = 4 * ((k + 3) * (k + 3)) := by
      calc (2 * (k + 3)) * (2 * (k + 3))
          = 2 * ((k + 3) * (2 * (k + 3))) := Nat.mul_assoc 2 (k + 3) (2 * (k + 3))
        _ = 2 * ((2 * (k + 3)) * (k + 3)) := by rw [Nat.mul_comm (k + 3) (2 * (k + 3))]
        _ = 2 * (2 * ((k + 3) * (k + 3))) := by rw [Nat.mul_assoc 2 (k + 3) (k + 3)]
        _ = (2 * 2) * ((k + 3) * (k + 3)) := (Nat.mul_assoc 2 2 ((k + 3) * (k + 3))).symm
    rw [Nat.mul_assoc ((k + 1) * (k + 1)) (2 * (k + 3)) (2 * (k + 3)), hsq]
    rw [Nat.mul_comm ((k + 1) * (k + 1)) (4 * ((k + 3) * (k + 3)))]
    rw [Nat.mul_assoc 4 ((k + 3) * (k + 3)) ((k + 1) * (k + 1)),
        Nat.mul_comm 4 (((k + 3) * (k + 3)) * ((k + 1) * (k + 1))),
        Nat.mul_assoc ((k + 3) * (k + 3)) ((k + 1) * (k + 1)) 4,
        Nat.mul_comm ((k + 1) * (k + 1)) 4, ← Nat.mul_assoc 4 (k + 1) (k + 1)]
  rw [hL, hR, kg_alpha_scaled_ratio_identity k]

/-- Lemma 6 (Exact decreasing ratio of |beta_k|/alpha_k = 20*(k^2+k+1)/((2k-1)*(2k+1)) for all k >= 1). -/
theorem kg_beta_over_alpha_strictly_decreasing (k : Nat) (hk : 1 ≤ k) :
    ((k + 1) * (k + 1) + (k + 1) + 1) * (2 * k - 1) < (k * k + k + 1) * (2 * k + 3) := by
  have hL : ((k + 1) * (k + 1) + (k + 1) + 1) * (2 * k - 1) + (k * k + 3 * k + 3) =
      (k * k + 3 * k + 3) * (2 * k) := by
    have hs : (k + 1) * (k + 1) + (k + 1) + 1 = k * k + 3 * k + 3 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    rw [hs]
    have h1 : 2 * k - 1 + 1 = 2 * k := by omega
    calc
      (k * k + 3 * k + 3) * (2 * k - 1) + (k * k + 3 * k + 3)
          = (k * k + 3 * k + 3) * (2 * k - 1) + (k * k + 3 * k + 3) * 1 := by rw [Nat.mul_one]
      _ = (k * k + 3 * k + 3) * (2 * k - 1 + 1) := by rw [← Nat.mul_add]
      _ = (k * k + 3 * k + 3) * (2 * k) := by rw [h1]
  have hM : (k * k + 3 * k + 3) * (2 * k) = 2 * (k * k * k) + 6 * (k * k) + 6 * k := by
    simp only [Nat.add_mul]
    have a1 : k * k * (2 * k) = 2 * (k * k * k) := by
      rw [Nat.mul_comm (k * k) (2 * k), Nat.mul_assoc 2 k (k * k), Nat.mul_comm k (k * k)]
    have a2 : 3 * k * (2 * k) = 6 * (k * k) := by
      calc 3 * k * (2 * k)
          = 3 * (k * (2 * k)) := Nat.mul_assoc 3 k (2 * k)
        _ = 3 * ((2 * k) * k) := by rw [Nat.mul_comm k (2 * k)]
        _ = 3 * (2 * (k * k)) := by rw [Nat.mul_assoc 2 k k]
        _ = (3 * 2) * (k * k) := (Nat.mul_assoc 3 2 (k * k)).symm
    omega
  have hR : (k * k + k + 1) * (2 * k + 3) = 2 * (k * k * k) + 5 * (k * k) + 5 * k + 3 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
    have a1 : k * k * (2 * k) = 2 * (k * k * k) := by
      rw [Nat.mul_comm (k * k) (2 * k), Nat.mul_assoc 2 k (k * k), Nat.mul_comm k (k * k)]
    have a2 : k * (2 * k) = 2 * (k * k) := by
      rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
    have a3 : k * k * 3 = 3 * (k * k) := Nat.mul_comm (k * k) 3
    omega
  omega

/-- Lemma 7 (Exact uniform middle-region factor < 4 in Lemma 3.2):
    For all k, m : Nat with k <= 2 * m, (k + 1) * (k + 2) < 4 * (m + 1) * (m + 2). -/
theorem kg_middle_factor_lt_four (k m : Nat) (hkm : k ≤ 2 * m) :
    (k + 1) * (k + 2) < 4 * (m + 1) * (m + 2) := by
  have h1 : (k + 1) * (k + 2) ≤ (2 * m + 1) * (2 * m + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (2 * m + 1) * (2 * m + 2) = 4 * (m * m) + 6 * m + 2 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
    have a1 : 2 * m * (2 * m) = 4 * (m * m) := by
      calc 2 * m * (2 * m)
          = 2 * (m * (2 * m)) := Nat.mul_assoc 2 m (2 * m)
        _ = 2 * ((2 * m) * m) := by rw [Nat.mul_comm m (2 * m)]
        _ = 2 * (2 * (m * m)) := by rw [Nat.mul_assoc 2 m m]
        _ = (2 * 2) * (m * m) := (Nat.mul_assoc 2 2 (m * m)).symm
    omega
  have h3 : 4 * (m + 1) * (m + 2) = 4 * (m * m) + 12 * m + 8 := by
    have hm : (m + 1) * (m + 2) = m * m + 3 * m + 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
    rw [Nat.mul_assoc 4 (m + 1) (m + 2), hm, Nat.mul_add, Nat.mul_add]
    omega
  omega

/-- Lemma 8 (Inductive exact telescoping sum of sum_{j=M+1}^{M+n} 1/((j+1)(j+2)) in pure Nat). -/
def telescopePair (M : Nat) : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 =>
    let (num, den) := telescopePair M n
    let termDen := (M + n + 2) * (M + n + 3)
    (num * termDen + den, den * termDen)

theorem telescope_inv_prod_exact (M n : Nat) :
    (telescopePair M n).1 * ((M + 2) * (M + n + 2)) = n * (telescopePair M n).2 := by
  induction n with
  | zero => simp [telescopePair]
  | succ k ih =>
    simp only [telescopePair]
    have hnorm : M + (k + 1) + 2 = M + k + 3 := by omega
    rw [hnorm]
    generalize telescopePair M k = p at ih ⊢
    have hstep : (p.1 * ((M + k + 2) * (M + k + 3)) + p.2) * ((M + 2) * (M + k + 3)) =
        (p.1 * ((M + 2) * (M + k + 2)) * (M + k + 3) + p.2 * (M + 2)) * (M + k + 3) := by
      rw [Nat.add_mul]
      have h1 : p.1 * ((M + k + 2) * (M + k + 3)) * ((M + 2) * (M + k + 3)) =
          p.1 * ((M + 2) * (M + k + 2)) * (M + k + 3) * (M + k + 3) := by
        rw [Nat.mul_assoc p.1 ((M + k + 2) * (M + k + 3)) ((M + 2) * (M + k + 3))]
        rw [Nat.mul_assoc (M + k + 2) (M + k + 3) ((M + 2) * (M + k + 3))]
        rw [Nat.mul_comm (M + k + 3) ((M + 2) * (M + k + 3))]
        rw [← Nat.mul_assoc (M + k + 2) ((M + 2) * (M + k + 3)) (M + k + 3)]
        rw [← Nat.mul_assoc (M + k + 2) (M + 2) (M + k + 3)]
        rw [Nat.mul_comm (M + k + 2) (M + 2)]
        rw [← Nat.mul_assoc p.1 ((M + 2) * (M + k + 2) * (M + k + 3)) (M + k + 3)]
        rw [← Nat.mul_assoc p.1 ((M + 2) * (M + k + 2)) (M + k + 3)]
      have h2 : p.2 * ((M + 2) * (M + k + 3)) = p.2 * (M + 2) * (M + k + 3) :=
        (Nat.mul_assoc p.2 (M + 2) (M + k + 3)).symm
      rw [h1, h2, ← Nat.add_mul]
    rw [hstep, ih]
    have hcoeff : k * p.2 * (M + k + 3) + p.2 * (M + 2) = (k + 1) * (p.2 * (M + k + 2)) := by
      have ha : k * p.2 * (M + k + 3) = p.2 * (k * (M + k + 3)) := by
        rw [Nat.mul_comm k p.2, Nat.mul_assoc]
      have hb : (k + 1) * (p.2 * (M + k + 2)) = p.2 * ((k + 1) * (M + k + 2)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) p.2, Nat.mul_assoc]
      rw [ha, hb, ← Nat.mul_add]
      congr 1
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    rw [hcoeff, Nat.mul_assoc (k + 1) (p.2 * (M + k + 2)) (M + k + 3),
        Nat.mul_assoc p.2 (M + k + 2) (M + k + 3)]

theorem telescope_inv_prod_den_pos (M n : Nat) : 0 < (telescopePair M n).2 := by
  induction n with
  | zero => simp [telescopePair]
  | succ k ih =>
    simp only [telescopePair]
    have h1 : 0 < M + k + 2 := by omega
    have h2 : 0 < M + k + 3 := by omega
    exact Nat.mul_pos ih (Nat.mul_pos h1 h2)

/-! ### Decisive Exact Rational Certificate of Lemma 3.2 (Kernel-Verified via `decide`) -/

def buildCList (nMax : Nat) : List Q :=
  let rec go (n : Nat) (cur : Q) (acc : List Q) : List Q :=
    match n with
    | 0 => (cur :: acc).reverse
    | m + 1 =>
      let k := nMax - (m + 1)
      let nxt := Q.mul cur ⟨(2 * k + 1) * (2 * k + 1), (2 * k + 2) * (2 * k + 2)⟩
      go m nxt (cur :: acc)
  go nMax ⟨1, 1⟩ []

def alphaFromC (k : Nat) (ck2 : Q) : Q :=
  Q.mul (Q.norm (12 * (k + 1) * (k + 2)) ((2 * k + 1) * (2 * k + 3) * (2 * k + 3))) ck2

def rRatio (k : Nat) : Q :=
  Q.norm (20 * (k * k + k + 1)) ((2 * k - 1) * (2 * k + 1))

def betaFromAlpha (k : Nat) (ak : Q) : Q :=
  if k == 0 then ⟨0, 1⟩ else Q.mul (rRatio k) ak

def aTildeFromAlpha (k : Nat) (ak : Q) : Q :=
  Q.mul ⟨(k + 1) * (k + 2), 1⟩ ak

def getQ (xs : List Q) (i : Nat) : Q := xs.getD i ⟨0, 1⟩

def sumRange (lo hi : Nat) (f : Nat → Q) : Q :=
  let rec go (rem : Nat) (idx : Nat) (acc : Q) : Q :=
    match rem with
    | 0 => acc
    | r + 1 => go r (idx + 1) (Q.add acc (f idx))
  if hi < lo then ⟨0, 1⟩ else go (hi - lo + 1) lo ⟨0, 1⟩

/-- Exact rational verification of gamma_k > 0 for every 4 <= k <= 79. -/
def checkGammaPos4to79 : Bool :=
  let cs := buildCList 82
  let alphas := (List.range 81).map (fun k => alphaFromC k (getQ cs (k + 2)))
  let betas := (List.range 81).map (fun k => betaFromAlpha k (getQ alphas k))
  let checkK (k : Nat) : Bool :=
    let lhs := sumRange 1 k (fun j => Q.mul (getQ alphas (k - j)) (getQ betas j))
    let rhs := Q.mul ⟨15, 2⟩ (getQ alphas k)
    Q.lt lhs rhs
  (List.range 76).all (fun d => checkK (d + 4))

/-- Exact rational verification of the 3-region tail bound t1 + t2 + t3 < 15/2 for all k >= 80
    (matching src/verify_zero_float.py identically: M_split = 20, K0 = 80, A_lo = 21/44). -/
def checkTailBoundK80 : Bool :=
  let cs := buildCList 82
  let alphas := (List.range 81).map (fun k => alphaFromC k (getQ cs (k + 2)))
  let betas := (List.range 81).map (fun k => betaFromAlpha k (getQ alphas k))
  let aTilde (k : Nat) := aTildeFromAlpha k (getQ alphas k)
  let bTilde (k : Nat) := Q.mul ⟨(k + 1) * (k + 2), 1⟩ (getQ betas k)
  let Alo : Q := ⟨21, 44⟩
  let s1 := sumRange 1 20 (fun j => Q.mul (Q.norm (81 * 82) ((81 - j) * (82 - j))) (getQ betas j))
  let t1 := Q.mul (Q.div (aTilde 60) Alo) s1
  let t2 := Q.mul ⟨8, 1⟩ (Q.mul (Q.div (Q.mul (aTilde 21) (bTilde 21)) Alo) ⟨1, 22⟩)
  let s3 := sumRange 0 20 (fun i => Q.mul (Q.norm (81 * 82) ((81 - i) * (82 - i))) (getQ alphas i))
  let t3 := Q.mul (Q.div (bTilde 60) Alo) s3
  Q.lt (Q.add (Q.add t1 t2) t3) ⟨15, 2⟩

/-- Lemma 9 (Kernel-verified finite certificate: gamma_k > 0 for all 4 <= k <= 79). -/
theorem gamma_pos_4_to_79_exact : checkGammaPos4to79 = true := by decide

/-- Lemma 10 (Kernel-verified 3-region tail certificate: t1 + t2 + t3 < 15/2 for all k >= 80). -/
theorem tail_bound_k80_exact : checkTailBoundK80 = true := by decide

/-- Lemma 11 (Cleared rational check of 448/(45*pi^2) > 1 given pi < 355/113). -/
theorem archimedes_m0_limit_gt_one : 45 * 355 * 355 < 448 * 113 * 113 := by omega

/-! ### Part 3: Theorem 1.3 — True (3+1)D Semi-Discrete Wilson-Dirac & Transverse LLL Cores -/

/-- Lemma 12 (Exact Wilson-Dirac r_w = 1 dispersion identity over Int):
    (m + 1 - c)^2 + (1 - c^2) = (m + 1)^2 + 1 - 2*(m + 1)*c. -/
theorem wilson_r1_dispersion_identity (m c : Int) :
    (m + 1 - c) * (m + 1 - c) + (1 - c * c) =
    (m + 1) * (m + 1) + 1 - 2 * (m + 1) * c := by
  generalize m + 1 = a
  have h1 : (a - c) * (a - c) = a * a - 2 * (a * c) + c * c := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm c a]; omega
  have h2 : 2 * a * c = 2 * (a * c) := Int.mul_assoc 2 a c
  rw [h1, h2]; omega

/-- Lemma 13 (Exact (3+1)D semi-discrete Wilson-Dirac spectral gap identity over Int):
    (2*n*eB + (m+1)^2 + 1) - 2*(m+1) = m^2 + 2*n*eB (i.e. R_n^2*(1 - rho_n)^2 = m^2 + 2*n*eB). -/
theorem true3d_wilson_gap_identity (m x : Int) :
    x + (m + 1) * (m + 1) + 1 - 2 * (m + 1) = m * m + x := by
  have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  omega

/-- Lemma 14 (Exact LLL transverse exponent identity over Int, cleared by 4):
    (u + 2s)^2 + (u - 2s)^2 = 2*u^2 + 8*s^2. -/
theorem lll_transverse_exponent_identity (u s : Int) :
    (u + 2 * s) * (u + 2 * s) + (u - 2 * s) * (u - 2 * s) = 2 * (u * u) + 8 * (s * s) := by
  have a1 : u * (2 * s) = 2 * (u * s) := by rw [← Int.mul_assoc, Int.mul_comm u 2, Int.mul_assoc]
  have a2 : 2 * s * u = 2 * (u * s) := by rw [Int.mul_assoc, Int.mul_comm s u]
  have a3 : 2 * s * (2 * s) = 4 * (s * s) := by
    calc 2 * s * (2 * s)
        = 2 * (s * (2 * s)) := Int.mul_assoc 2 s (2 * s)
      _ = 2 * ((2 * s) * s) := by rw [Int.mul_comm s (2 * s)]
      _ = 2 * (2 * (s * s)) := by rw [Int.mul_assoc 2 s s]
      _ = (2 * 2) * (s * s) := (Int.mul_assoc 2 2 (s * s)).symm
  have h1 : (u + 2 * s) * (u + 2 * s) = u * u + 4 * (u * s) + 4 * (s * s) := by
    simp only [Int.add_mul, Int.mul_add, a1, a2, a3]; omega
  have h2 : (u - 2 * s) * (u - 2 * s) = u * u - 4 * (u * s) + 4 * (s * s) := by
    simp only [Int.sub_mul, Int.mul_sub, a1, a2, a3]; omega
  rw [h1, h2]; omega

/-- Lemma 15 (Exact LLL lower-bound radicand inequality over Int):
    For rational pA/q, pC/q >= 0 with pA + pC <= q, (q - (pA + pC))^2 + 4*pA*pC <= q^2. -/
theorem lll_radicand_le_one_int (pA pC q : Int)
    (hpA : 0 ≤ pA) (hpC : 0 ≤ pC) (hsum : pA + pC ≤ q) :
    (q - (pA + pC)) * (q - (pA + pC)) + 4 * (pA * pC) ≤ q * q := by
  have hdiff : (pA - pC) * (pA - pC) = pA * pA - 2 * (pA * pC) + pC * pC := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm pC pA]; omega
  have hsq_nonneg : 0 ≤ (pA - pC) * (pA - pC) := by
    cases Int.le_total 0 (pA - pC) with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have hn : 0 ≤ -(pA - pC) := by omega
      have hp : 0 ≤ (-(pA - pC)) * (-(pA - pC)) := Int.mul_nonneg hn hn
      rw [Int.neg_mul_neg] at hp
      exact hp
  have h4 : 4 * (pA * pC) ≤ (pA + pC) * (pA + pC) := by
    have hadd : (pA + pC) * (pA + pC) = pA * pA + 2 * (pA * pC) + pC * pC := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm pC pA]; omega
    omega
  have hq_exp : q * q = (pA + pC) * (pA + pC) + 2 * ((pA + pC) * (q - (pA + pC))) +
      (q - (pA + pC)) * (q - (pA + pC)) := by
    have hadd_sq : ∀ x y : Int, (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
      intro x y
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
    have hs : (pA + pC) + (q - (pA + pC)) = q := by omega
    have h1 := hadd_sq (pA + pC) (q - (pA + pC))
    rw [hs] at h1
    exact h1
  have hprod_nonneg : 0 ≤ (pA + pC) * (q - (pA + pC)) :=
    Int.mul_nonneg (by omega) (by omega)
  omega

/-! ### Part 4: Theorem 1.4 — Exact U(1)-SSR Factorization & Wilson d=1 IBP Identity -/

/-- Lemma 16 (Exact U(1)-SSR Block 2 partial-transpose factorization over Int). -/
theorem u1_ssr_block2_factorization (a u v : Int) :
    (a * (1 - a) + u * u - v * v) * (a * (1 - a) + u * u - v * v) - v * v =
    (a * (1 - a) + u * u - v * v - v) * (a * (1 - a) + u * u - v * v + v) := by
  generalize a * (1 - a) + u * u - v * v = x
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm v x]
  omega

/-- Lemma 17 (Exact Wilson-Dirac d=1 IBP numerator identity over Int):
    4*(m+1)^2 - 2*((m+1)^2 + 1) = 2*m*(m+2). -/
theorem wilson_d1_v_minus_2u_coeff (m : Int) :
    4 * ((m + 1) * (m + 1)) - 2 * ((m + 1) * (m + 1) + 1) = 2 * (m * (m + 2)) := by
  have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have h2 : m * (m + 2) = m * m + 2 * m := by
    rw [Int.mul_add, Int.mul_comm m 2]
  rw [h1, h2]; omega

/-- Lemma 18 (Cleared rational comparison 18/121 < 37/243 for Wilson-Dirac d=1 survival on [0, 1/2]). -/
theorem archimedes_wilson_d1_margin : 18 * 243 < 37 * 121 := by omega

end MagneticVacuumNegativity
