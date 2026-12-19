/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-4KD82E50BB93288A/
  Paper: Resolution of Vishnyakova's Conjecture on Real Zeros of Truncated Jacobi Theta Series, Mod-4 Axial Zeros, Modular Asymptotics, and the Critical Exponent beta_c = 1
  Source: papers/2026/12/4K/ARR-2026-4KD82E50BB93288A/src/lean/Main.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Lean 4.36.0 (Init-only) formalization of the core algebraic, combinatorial,
  and threshold lemmas for:
    "Resolution of Vishnyakova's Conjecture on Real Zeros of Truncated Jacobi
     Theta Series, Mod-4 Axial Zero Classification, Modular Asymptotics,
     and the Critical Exponent beta_c = 1"

  Author: Lluis Eriksson
  Constructive Init-only proofs; axioms strictly inside {propext, Quot.sound}.
-/

namespace Vishnyakova

/-- Alternating partial sum `sum_{k=0}^n (-1)^k a_k`. -/
def sumAlt (a : Nat → Int) : Nat → Int
  | 0 => a 0
  | n + 1 => sumAlt a n + (if (n + 1) % 2 = 0 then a (n + 1) else -(a (n + 1)))

/-- Period-4 axial partial sum `sum_{k=0}^n s_k a_k`, where `s_k = +1` for `k % 4 < 2` and `-1` otherwise. -/
def sumMod4 (a : Nat → Int) : Nat → Int
  | 0 => a 0
  | n + 1 => sumMod4 a n + (if (n + 1) % 4 < 2 then a (n + 1) else -(a (n + 1)))

/-- Step identity for `sumAlt` advancing by 2 from an even index. -/
theorem sumAlt_even_step (a : Nat → Int) (m : Nat) :
    sumAlt a (2 * (m + 1)) = sumAlt a (2 * m) + (a (2 * m + 2) - a (2 * m + 1)) := by
  have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h1, sumAlt, sumAlt]
  have hp2 : (2 * m + 1 + 1) % 2 = 0 := by omega
  have heq : 2 * m + 1 + 1 = 2 * m + 2 := by omega
  simp [hp2, heq]
  omega

/-- Step identity for `sumAlt` advancing by 2 from an odd index. -/
theorem sumAlt_odd_step (a : Nat → Int) (m : Nat) :
    sumAlt a (2 * (m + 1) + 1) = sumAlt a (2 * m + 1) - (a (2 * m + 3) - a (2 * m + 2)) := by
  have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
  have h2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
  rw [h1, sumAlt, h2, sumAlt]
  have hp1 : (2 * m + 1 + 1) % 2 = 0 := by omega
  have heq2 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
  have heq3 : 2 * m + 1 + 1 + 1 = 2 * m + 3 := by omega
  simp [hp1, heq2, heq3]
  omega

/-- Theorem 1 (Even-n increasing head): if `a 0 > 0` and `a (2j+1) <= a (2j+2)`, then `sumAlt a (2m) > 0`. -/
theorem even_increasing_pos (a : Nat → Int) (m : Nat)
    (h0 : a 0 > 0)
    (hinc : ∀ j : Nat, j < m → a (2 * j + 1) ≤ a (2 * j + 2)) :
    sumAlt a (2 * m) > 0 := by
  induction m with
  | zero =>
    simpa [sumAlt] using h0
  | succ m ih =>
    rw [sumAlt_even_step]
    have hprev : sumAlt a (2 * m) > 0 := ih (fun j hj => hinc j (by omega))
    have hlast : a (2 * m + 1) ≤ a (2 * m + 2) := hinc m (by omega)
    omega

/-- Theorem 1 (Odd-n increasing head): if `a (2j) < a (2j+1)` for all `j <= m`, then `sumAlt a (2m+1) < 0`. -/
theorem odd_increasing_neg (a : Nat → Int) (m : Nat)
    (hinc : ∀ j : Nat, j ≤ m → a (2 * j) < a (2 * j + 1)) :
    sumAlt a (2 * m + 1) < 0 := by
  induction m with
  | zero =>
    have h01 : a 0 < a 1 := hinc 0 (by omega)
    simp [sumAlt]
    omega
  | succ m ih =>
    rw [sumAlt_odd_step]
    have hprev : sumAlt a (2 * m + 1) < 0 := ih (fun j hj => hinc j (by omega))
    have hlast : a (2 * m + 2) < a (2 * m + 3) := hinc (m + 1) (by omega)
    omega

/-- Helper: alternating partial sum of a decreasing prefix ending at an odd index is nonnegative. -/
theorem odd_decreasing_nonneg (a : Nat → Int) (j : Nat)
    (hdec : ∀ r : Nat, r ≤ j → a (2 * r + 1) ≤ a (2 * r)) :
    sumAlt a (2 * j + 1) ≥ 0 := by
  induction j with
  | zero =>
    have h01 : a 1 ≤ a 0 := hdec 0 (by omega)
    simp [sumAlt]
    omega
  | succ j ih =>
    rw [sumAlt_odd_step]
    have hprev : sumAlt a (2 * j + 1) ≥ 0 := ih (fun r hr => hdec r (by omega))
    have hlast : a (2 * j + 3) ≤ a (2 * j + 2) := hdec (j + 1) (by omega)
    omega

/-- Helper: adding increasing pairs `(a_{2r} - a_{2r-1}) >= 0` from `2*s` up to `2*m` preserves `> 0`. -/
theorem even_tail_increasing_add (a : Nat → Int) (s m : Nat) (hsm : s ≤ m)
    (hstart : sumAlt a (2 * s) > 0)
    (hinc : ∀ r : Nat, s ≤ r → r < m → a (2 * r + 1) ≤ a (2 * r + 2)) :
    sumAlt a (2 * m) > 0 := by
  induction m with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0
    exact hstart
  | succ m ih =>
    by_cases hle : s ≤ m
    · rw [sumAlt_even_step]
      have hprev : sumAlt a (2 * m) > 0 :=
        ih hle (fun r hr1 hr2 => hinc r hr1 (by omega))
      have hlast : a (2 * m + 1) ≤ a (2 * m + 2) := hinc m hle (by omega)
      omega
    · have heq : s = m + 1 := by omega
      subst heq
      exact hstart

/-- Theorem 4 (`beta < 0` V-shaped valley lemma):
    For any V-shaped sequence `a` with valley at ANY index `K <= 2*m` (even OR odd),
    if `a K > 0` and (when `K` is odd) `a (K + 1) > 0`, then `sumAlt a (2 * m) > 0`. -/
theorem even_valley_pos (a : Nat → Int) (m K : Nat)
    (hKm : K ≤ 2 * m)
    (hposK : a K > 0)
    (hposK1 : K % 2 = 1 → a (K + 1) > 0)
    (hdec : ∀ k : Nat, k < K → a (k + 1) ≤ a k)
    (hinc : ∀ k : Nat, K ≤ k → k < 2 * m → a k ≤ a (k + 1)) :
    sumAlt a (2 * m) > 0 := by
  by_cases hpar : K % 2 = 0
  · generalize hj_def : K / 2 = j
    have hK : K = 2 * j := by omega
    have hjm : j ≤ m := by omega
    have hstart : sumAlt a (2 * j) > 0 := by
      cases j with
      | zero =>
        have hK0 : K = 0 := by omega
        subst hK0
        simpa [sumAlt] using hposK
      | succ j' =>
        have hstep : 2 * (j' + 1) = (2 * j' + 1) + 1 := by omega
        rw [hstep, sumAlt]
        have hp : (2 * j' + 1 + 1) % 2 = 0 := by omega
        simp [hp]
        have hpref : sumAlt a (2 * j' + 1) ≥ 0 :=
          odd_decreasing_nonneg a j' (fun r hr => hdec (2 * r) (by omega))
        have haK : a (2 * j' + 1 + 1) > 0 := by
          have hidx : 2 * j' + 1 + 1 = K := by omega
          rw [hidx]
          exact hposK
        omega
    exact even_tail_increasing_add a j m hjm hstart (fun r hr1 hr2 => hinc (2 * r + 1) (by omega) (by omega))
  · generalize hj_def : K / 2 = j
    have hK : K = 2 * j + 1 := by omega
    have hj1m : j + 1 ≤ m := by omega
    have hstart : sumAlt a (2 * (j + 1)) > 0 := by
      have hstep : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [hstep, sumAlt]
      have hp : (2 * j + 1 + 1) % 2 = 0 := by omega
      simp [hp]
      have hpref : sumAlt a (2 * j + 1) ≥ 0 :=
        odd_decreasing_nonneg a j (fun r hr => hdec (2 * r) (by omega))
      have haK1 : a (2 * j + 1 + 1) > 0 := by
        have hidx : 2 * j + 1 + 1 = K + 1 := by omega
        rw [hidx]
        exact hposK1 (by omega)
      omega
    exact even_tail_increasing_add a (j + 1) m hj1m hstart (fun r hr1 hr2 => hinc (2 * r + 1) (by omega) (by omega))

/-- Exact value `q_{2m}(1) = 2m + 1`. -/
theorem q_even_at_one (m : Nat) :
    sumAlt (fun k => (2 * k + 1 : Int)) (2 * m) = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumAlt_even_step, ih]
    omega

/-- Exact value `q_{2m+1}(1) = -(2m + 2)`. -/
theorem q_odd_at_one (m : Nat) :
    sumAlt (fun k => (2 * k + 1 : Int)) (2 * m + 1) = -(2 * m + 2) := by
  have h : sumAlt (fun k => (2 * k + 1 : Int)) (2 * m + 1) =
           sumAlt (fun k => (2 * k + 1 : Int)) (2 * m) - (2 * (2 * m + 1) + 1 : Int) := by
    rw [sumAlt]
    simp
    omega
  rw [h, q_even_at_one]
  omega

/-- Constructive quadratic expansion helper in `Nat`. -/
private theorem nat_expand_lin (a b c d x : Nat) :
    (a * x + b) * (c * x + d) = (a * c) * (x * x) + (a * d + b * c) * x + b * d := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h1 : a * x * (c * x) = (a * c) * (x * x) := by ac_rfl
  have h2 : a * x * d = (a * d) * x := by ac_rfl
  have h3 : b * (c * x) = (b * c) * x := by ac_rfl
  have h4 : (a * d + b * c) * x = (a * d) * x + (b * c) * x := Nat.add_mul _ _ _
  rw [h1, h2, h3, h4]
  omega

/-- Exact equivalence between `(-1)^(k(k+3)/2)` and the period-4 sign pattern `(+, +, -, -)`. -/
theorem mod4_sign_matches_formula (k : Nat) :
    ((k * (k + 3) / 2) % 2 = 0) ↔ (k % 4 < 2) := by
  generalize hq : k / 4 = q
  generalize hr : k % 4 = r
  have hk : k = 4 * q + r := by omega
  have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hrc with rfl | rfl | rfl | rfl
  · have hmul : k * (k + 3) = 16 * (q * q) + 12 * q := by
      rw [hk]
      have := nat_expand_lin 4 0 4 3 q
      omega
    constructor <;> intro _ <;> omega
  · have hmul : k * (k + 3) = 16 * (q * q) + 20 * q + 4 := by
      rw [hk]
      have := nat_expand_lin 4 1 4 4 q
      have h3 : 4 * q + 1 + 3 = 4 * q + 4 := by omega
      rw [h3]
      omega
    constructor <;> intro _ <;> omega
  · have hmul : k * (k + 3) = 16 * (q * q) + 28 * q + 10 := by
      rw [hk]
      have := nat_expand_lin 4 2 4 5 q
      have h3 : 4 * q + 2 + 3 = 4 * q + 5 := by omega
      rw [h3]
      omega
    constructor <;> intro _ <;> omega
  · have hmul : k * (k + 3) = 16 * (q * q) + 36 * q + 18 := by
      rw [hk]
      have := nat_expand_lin 4 3 4 6 q
      have h3 : 4 * q + 3 + 3 = 4 * q + 6 := by omega
      rw [h3]
      omega
    constructor <;> intro _ <;> omega

/-- Exact 4-step recurrence for `sumMod4 (fun k => 2k+1)` at `u = 1`. -/
theorem r_4m_step (m : Nat) :
    sumMod4 (fun k => (2 * k + 1 : Int)) (4 * (m + 1)) =
    sumMod4 (fun k => (2 * k + 1 : Int)) (4 * m) := by
  have h1 : 4 * (m + 1) = (((4 * m + 1) + 1) + 1) + 1 := by omega
  rw [h1, sumMod4, sumMod4, sumMod4, sumMod4]
  have m2 : ¬ ((4 * m + 1 + 1) % 4 < 2) := by omega
  have m3 : ¬ ((4 * m + 1 + 1 + 1) % 4 < 2) := by omega
  have m4 : (4 * m + 1 + 1 + 1 + 1) % 4 < 2 := by omega
  simp [m2, m3, m4]
  omega

/-- Exact values of `r_n(1) = q_n(-1)` for all four residue classes modulo 4. -/
theorem r_4m_at_one (m : Nat) :
    sumMod4 (fun k => (2 * k + 1 : Int)) (4 * m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [r_4m_step, ih]

theorem r_4m1_at_one (m : Nat) :
    sumMod4 (fun k => (2 * k + 1 : Int)) (4 * m + 1) = 8 * m + 4 := by
  rw [sumMod4, r_4m_at_one]
  simp
  omega

theorem r_4m2_at_one (m : Nat) :
    sumMod4 (fun k => (2 * k + 1 : Int)) (4 * m + 2) = -1 := by
  have h : 4 * m + 2 = (4 * m + 1) + 1 := by omega
  rw [h, sumMod4, r_4m1_at_one]
  have hm : ¬ ((4 * m + 1 + 1) % 4 < 2) := by omega
  simp [hm]
  omega

theorem r_4m3_at_one (m : Nat) :
    sumMod4 (fun k => (2 * k + 1 : Int)) (4 * m + 3) = -(8 * m + 8) := by
  have h : 4 * m + 3 = (4 * m + 2) + 1 := by omega
  rw [h, sumMod4, r_4m2_at_one]
  have hm : ¬ ((4 * m + 2 + 1) % 4 < 2) := by omega
  simp [hm]
  omega

/-- Theorem 1 Region B algebraic inequalities (all odd n >= 3). -/
theorem regionB_td_bound (n : Nat) :
    2 * (3 * n + 4) * (n + 1) < 3 * (n + 2) * (2 * n + 3) := by
  have h1 := nat_expand_lin 3 4 1 1 n
  have h2 := nat_expand_lin 1 2 2 3 n
  have h1' : 2 * (3 * n + 4) * (n + 1) = 2 * ((3 * n + 4) * (1 * n + 1)) := by
    have : 1 * n = n := Nat.one_mul n
    rw [this, Nat.mul_assoc]
  have h2' : 3 * (n + 2) * (2 * n + 3) = 3 * ((1 * n + 2) * (2 * n + 3)) := by
    have : 1 * n = n := Nat.one_mul n
    rw [this, Nat.mul_assoc]
  omega

theorem regionB_tail_cancel (n : Int) :
    (2 * n + 3) * (n * n + n + 2) - (2 * n + 5) * (n * n) = 7 * n + 6 := by
  have h1 : (2 * n + 3) * (n * n + n + 2) =
      2 * n * (n * n) + 2 * (n * n) + 2 * n * 2 + 3 * (n * n) + 3 * n + 3 * 2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have ha : 2 * n * n = 2 * (n * n) := Int.mul_assoc 2 n n
    rw [ha]
    omega
  have h2 : (2 * n + 5) * (n * n) = 2 * n * (n * n) + 5 * (n * n) := Int.add_mul _ _ _
  omega

theorem regionB_ratio_bound (n : Nat) (hn : 1 ≤ n) :
    6 * (n * n + n + 2) < (7 * n + 6) * (n + 1) := by
  have h1 := nat_expand_lin 7 6 1 1 n
  have h1' : (7 * n + 6) * (n + 1) = (7 * n + 6) * (1 * n + 1) := by
    rw [Nat.one_mul]
  have hsq : n * n ≥ n := Nat.le_mul_self n
  omega

theorem regionB_exp_margin (n : Nat) (hn : 3 ≤ n) :
    7 < 5 * (n + 1) := by
  omega

/-- Theorem 3 (`n = 4m+3`) Region B algebraic cancellation identity. -/
theorem mod4_3_tail_cancel (n : Int) :
    (2 * n + 3) * (n * n + 2 * n + 5) - (2 * n + 7) * (n * n) = 16 * n + 15 := by
  have h1 : (2 * n + 3) * (n * n + 2 * n + 5) =
      2 * n * (n * n) + 4 * (n * n) + 2 * n * 5 + 3 * (n * n) + 3 * (2 * n) + 3 * 5 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have ha : 2 * n * (2 * n) = 4 * (n * n) := by
      have : 2 * n * (2 * n) = (2 * 2) * (n * n) := by ac_rfl
      simpa using this
    rw [ha]
    omega
  have h2 : (2 * n + 7) * (n * n) = 2 * n * (n * n) + 7 * (n * n) := Int.add_mul _ _ _
  omega

/-- Strict monotonicity of the derivative tail ratio `(2k+3)(k+2)/((2k+1)k)` for all `k >= 1`. -/
theorem deriv_ratio_strict_decr (k : Nat) (hk : 1 ≤ k) :
    (2 * k + 5) * (k + 3) * ((2 * k + 1) * k) < (2 * k + 3) * (k + 2) * ((2 * k + 3) * (k + 1)) := by
  have ha : (2 * k + 5) * (2 * k + 1) < (2 * k + 3) * (2 * k + 3) := by
    have h1 := nat_expand_lin 2 5 2 1 k
    have h2 := nat_expand_lin 2 3 2 3 k
    omega
  have hb : (k + 3) * k < (k + 2) * (k + 1) := by
    have h1 : (k + 3) * k = k * k + 3 * k := Nat.add_mul k 3 k
    have h2 := nat_expand_lin 1 2 1 1 k
    have h2' : (k + 2) * (k + 1) = (1 * k + 2) * (1 * k + 1) := by
      rw [Nat.one_mul]
    omega
  have hpos1 : 0 < (2 * k + 3) * (2 * k + 3) := by omega
  have hpos2 : 0 < (k + 3) * k := by
    have : 1 ≤ k * k := Nat.mul_le_mul hk hk
    have : (k + 3) * k = k * k + 3 * k := Nat.add_mul k 3 k
    omega
  have hre1 : (2 * k + 5) * (k + 3) * ((2 * k + 1) * k) =
      ((2 * k + 5) * (2 * k + 1)) * ((k + 3) * k) := by
    ac_rfl
  have hre2 : (2 * k + 3) * (k + 2) * ((2 * k + 3) * (k + 1)) =
      ((2 * k + 3) * (2 * k + 3)) * ((k + 2) * (k + 1)) := by
    ac_rfl
  rw [hre1, hre2]
  exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ha hpos2) (Nat.mul_lt_mul_of_pos_left hb hpos1)

/-- Theorem 3 Peano cutoff inequalities (exact cleared-denominator Nat proofs). -/
theorem peano_cutoff_deriv (n : Nat) (hn : 12 ≤ n) :
    736 * n + 7000 < 183 * (n * n) := by
  have hsq : 12 * n ≤ n * n := Nat.mul_le_mul_right n hn
  omega

theorem peano_cutoff_value (n : Nat) (hn : 16 ≤ n) :
    28800 * n + 741000 < 6816 * (n * n) := by
  have hsq : 16 * n ≤ n * n := Nat.mul_le_mul_right n hn
  omega

/-- Theorem 4 supercritical `beta = 2` witness arithmetic. -/
theorem supercritical_beta2_witness :
    ((729 : Int) - 2 * 729 + 200 = -529) ∧ (392 < 18225) := by
  constructor <;> omega

/-- Lemma 4.1 exact second-difference identity:
    `Delta_{k+1} - Delta_k = (2k+5)(c - b) - (2k+1)(b - a)`
    where `Delta_k = (2k+3) b - (2k+1) a` and `Delta_{k+1} = (2k+5) c - (2k+3) b`. -/
theorem lemma4_1_second_diff (k a b c : Int) :
    ((2 * k + 5) * c - (2 * k + 3) * b) - ((2 * k + 3) * b - (2 * k + 1) * a) =
    (2 * k + 5) * (c - b) - (2 * k + 1) * (b - a) := by
  have h1 : (2 * k + 5) * (c - b) = (2 * k + 5) * c - (2 * k + 5) * b := Int.mul_sub _ _ _
  have h2 : (2 * k + 1) * (b - a) = (2 * k + 1) * b - (2 * k + 1) * a := Int.mul_sub _ _ _
  have h3 : (2 * k + 5) * b + (2 * k + 1) * b = 2 * ((2 * k + 3) * b) := by
    rw [← Int.add_mul]
    have hc : (2 * k + 5) + (2 * k + 1) = 2 * (2 * k + 3) := by omega
    rw [hc, Int.mul_assoc]
  omega

end Vishnyakova
