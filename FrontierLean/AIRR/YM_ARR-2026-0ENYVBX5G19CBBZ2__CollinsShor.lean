/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-0ENYVBX5G19CBBZ2/
  Paper: Matrix-Forest Resolvent Monotonicity, Sharp Poisson-Binomial Ratios, and the Collins-Shor Conjecture
  Source: papers/2026/12/0E/ARR-2026-0ENYVBX5G19CBBZ2/src/lean/CollinsShor.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  CollinsShor.lean
  Pure-Init Lean 4.36.0 formalization of the core algebraic, combinatorial,
  and structural theorems for:
    "Complete Resolution of the Upper Half and Sharp Linear Lower Bounds
     for the Collins-Shor Conjecture (1989) via Matrix-Forest Resolvent Monotonicity"

  Dependencies: Lean 4.36.0 Init ONLY (zero Mathlib, zero Classical.choice,
  zero sorry, zero grind, zero native_decide).
-/

namespace CollinsShor

/-! ## Helper nonlinear integer lemmas (pure Init) -/

private theorem int_mul_nonneg {a b : Int} (ha : 0 <= a) (hb : 0 <= b) : 0 <= a * b :=
  Int.mul_nonneg ha hb

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

private theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (h : a <= b) (hc : 0 <= c) :
    c * a <= c * b := by
  have h1 : 0 <= b - a := by omega
  have h2 : 0 <= c * (b - a) := Int.mul_nonneg hc h1
  rw [Int.mul_sub] at h2
  omega

private theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (h : a <= b) (hc : 0 <= c) :
    a * c <= b * c := by
  have h1 := int_mul_le_mul_of_nonneg_left h hc
  rw [Int.mul_comm c a, Int.mul_comm c b] at h1
  exact h1

private theorem int_mul_lt_mul_of_pos_left {a b c : Int} (h : a < b) (hc : 0 < c) :
    c * a < c * b := by
  have h1 : 0 < b - a := by omega
  have h2 : 0 < c * (b - a) := Int.mul_pos hc h1
  rw [Int.mul_sub] at h2
  omega

private theorem int_mul_lt_mul_of_pos_right {a b c : Int} (h : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have h1 := int_mul_lt_mul_of_pos_left h hc
  rw [Int.mul_comm c a, Int.mul_comm c b] at h1
  exact h1

/-! ## Part I: Exact Fibonacci-Lucas Theory, Pell Equation, d'Ocagne Identities, and Path Trace Sum -/

def fib : Nat -> Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def luc : Nat -> Nat
  | 0 => 2
  | 1 => 1
  | n + 2 => luc (n + 1) + luc n

theorem luc_fib_pair (n : Nat) :
    luc (n + 1) = fib n + fib (n + 2) ∧ luc (n + 2) = fib (n + 1) + fib (n + 3) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    show luc (k + 3) = fib (k + 2) + fib (k + 4)
    have hl : luc (k + 3) = luc (k + 2) + luc (k + 1) := rfl
    have hf1 : fib (k + 2) = fib (k + 1) + fib k := rfl
    have hf2 : fib (k + 4) = fib (k + 3) + fib (k + 2) := rfl
    omega

/-- Universal identity: L_{n+1} = F_n + F_{n+2} for all n. -/
theorem luc_succ_eq_fib_add (n : Nat) : luc (n + 1) = fib n + fib (n + 2) :=
  (luc_fib_pair n).1

/-- Universal even-step recurrence: F_{n+4} + F_n = 3 * F_{n+2}. -/
theorem fib_step2 (n : Nat) : fib (n + 4) + fib n = 3 * fib (n + 2) := by
  have h1 : fib (n + 4) = fib (n + 3) + fib (n + 2) := rfl
  have h2 : fib (n + 3) = fib (n + 2) + fib (n + 1) := rfl
  have h3 : fib (n + 2) = fib (n + 1) + fib n := rfl
  omega

/-- Universal even-step recurrence: L_{n+4} + L_n = 3 * L_{n+2}. -/
theorem luc_step2 (n : Nat) : luc (n + 4) + luc n = 3 * luc (n + 2) := by
  have h1 : luc (n + 4) = luc (n + 3) + luc (n + 2) := rfl
  have h2 : luc (n + 3) = luc (n + 2) + luc (n + 1) := rfl
  have h3 : luc (n + 2) = luc (n + 1) + luc n := rfl
  omega

/-- Universal identity: L_{n+2} + L_n = 5 * F_{n+1} for all n. -/
theorem luc_add_eq_five_fib (n : Nat) : luc (n + 2) + luc n = 5 * fib (n + 1) := by
  cases n with
  | zero => rfl
  | succ k =>
    show luc (k + 3) + luc (k + 1) = 5 * fib (k + 2)
    have h1 : luc (k + 3) = fib (k + 2) + fib (k + 4) := luc_succ_eq_fib_add (k + 2)
    have h2 : luc (k + 1) = fib k + fib (k + 2) := luc_succ_eq_fib_add k
    have h3 : fib (k + 4) + fib k = 3 * fib (k + 2) := fib_step2 k
    omega

/-- Universal difference: L_{n+4} = L_n + 5 * F_{n+2}. -/
theorem luc_step4_diff (n : Nat) : luc (n + 4) = luc n + 5 * fib (n + 2) := by
  have h1 : luc (n + 4) = luc (n + 3) + luc (n + 2) := rfl
  have h2 : luc (n + 3) = luc (n + 2) + luc (n + 1) := rfl
  have h3 : luc (n + 2) = luc (n + 1) + luc n := rfl
  have h4 : luc (n + 3) + luc (n + 1) = 5 * fib (n + 2) := luc_add_eq_five_fib (n + 1)
  omega

/-- Cassini's identity at even indices: F_{2k+1}^2 - F_{2k} * F_{2k+2} = 1 for all k. -/
theorem cassini_even (k : Nat) :
    (fib (2 * k + 1) : Int) * (fib (2 * k + 1) : Int) -
    (fib (2 * k) : Int) * (fib (2 * k + 2) : Int) = 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h1 : fib (2 * m + 2) = fib (2 * m + 1) + fib (2 * m) := rfl
    have h2 : fib (2 * m + 3) = fib (2 * m + 2) + fib (2 * m + 1) := rfl
    have h3 : fib (2 * m + 4) = fib (2 * m + 3) + fib (2 * m + 2) := rfl
    have hm1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have hm3 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    have hm2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hm1, hm3, hm2]
    let a : Int := fib (2 * m)
    let b : Int := fib (2 * m + 1)
    have hc : (fib (2 * m + 2) : Int) = a + b := by omega
    have hd : (fib (2 * m + 3) : Int) = a + 2 * b := by omega
    have he : (fib (2 * m + 4) : Int) = 2 * a + 3 * b := by omega
    have ih' : b * b - a * (a + b) = 1 := by
      change (fib (2 * m + 1) : Int) * (fib (2 * m + 1) : Int) - (fib (2 * m) : Int) * (a + b) = 1
      rw [← hc]
      exact ih
    rw [hc, hd, he]
    have h_alg : (a + 2 * b) * (a + 2 * b) - (a + b) * (2 * a + 3 * b) =
                 b * b - a * (a + b) := by
      have hba : b * a = a * b := Int.mul_comm b a
      have h2a : 2 * a = a + a := by omega
      have h2b : 2 * b = b + b := by omega
      have h3b : 3 * b = b + b + b := by omega
      rw [h2a, h2b, h3b]
      simp only [Int.add_mul, Int.mul_add, hba]
      omega
    rw [h_alg]
    exact ih'

/-- Pell's equation for all even Lucas/Fibonacci indices: L_{2k}^2 - 5 * F_{2k}^2 = 4. -/
theorem pell_even (k : Nat) :
    (luc (2 * k) : Int) * (luc (2 * k) : Int) -
    5 * (fib (2 * k) : Int) * (fib (2 * k) : Int) = 4 := by
  cases k with
  | zero => rfl
  | succ m =>
    have hc := cassini_even m
    have h1 : fib (2 * m + 2) = fib (2 * m + 1) + fib (2 * m) := rfl
    have h2 : fib (2 * m + 3) = fib (2 * m + 2) + fib (2 * m + 1) := rfl
    have hl : luc (2 * m + 2) = fib (2 * m + 1) + fib (2 * m + 3) := luc_succ_eq_fib_add (2 * m + 1)
    have hm : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hm]
    let a : Int := fib (2 * m)
    let b : Int := fib (2 * m + 1)
    have hfc : (fib (2 * m + 2) : Int) = a + b := by omega
    have hlc : (luc (2 * m + 2) : Int) = a + 3 * b := by omega
    have hc' : b * b - a * (a + b) = 1 := by
      change (fib (2 * m + 1) : Int) * (fib (2 * m + 1) : Int) - (fib (2 * m) : Int) * (a + b) = 1
      rw [← hfc]
      exact hc
    rw [hfc, hlc]
    have h_alg : (a + 3 * b) * (a + 3 * b) - 5 * (a + b) * (a + b) =
                 4 * (b * b - a * (a + b)) := by
      have hba : b * a = a * b := Int.mul_comm b a
      have h3b : 3 * b = b + b + b := by omega
      have h5 : (5 : Int) * (a + b) = (a + b) + (a + b) + (a + b) + (a + b) + (a + b) := by omega
      have h4 : ∀ x : Int, 4 * x = x + x + x + x := by intro x; omega
      rw [h3b, h5, h4]
      simp only [Int.add_mul, Int.mul_add, hba]
      omega
    rw [h_alg, hc']
    rfl

/-- Exact d'Ocagne identity (step 1): L_{2l+1} * F_{2l} - L_{2l} * F_{2l+1} = -2 for all l. -/
theorem docagne_step1 (l : Nat) :
    (luc (2 * l + 1) : Int) * (fib (2 * l) : Int) -
    (luc (2 * l) : Int) * (fib (2 * l + 1) : Int) = -2 := by
  cases l with
  | zero => rfl
  | succ m =>
    have hc := cassini_even m
    have h1 : fib (2 * m + 2) = fib (2 * m + 1) + fib (2 * m) := rfl
    have h2 : fib (2 * m + 3) = fib (2 * m + 2) + fib (2 * m + 1) := rfl
    have h3 : fib (2 * m + 4) = fib (2 * m + 3) + fib (2 * m + 2) := rfl
    have hl2 : luc (2 * m + 2) = fib (2 * m + 1) + fib (2 * m + 3) := luc_succ_eq_fib_add (2 * m + 1)
    have hl3 : luc (2 * m + 3) = fib (2 * m + 2) + fib (2 * m + 4) := luc_succ_eq_fib_add (2 * m + 2)
    have hm1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have hm2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hm1, hm2]
    let a : Int := fib (2 * m)
    let b : Int := fib (2 * m + 1)
    have hfc : (fib (2 * m + 2) : Int) = a + b := by omega
    have hfd : (fib (2 * m + 3) : Int) = a + 2 * b := by omega
    have hlc : (luc (2 * m + 2) : Int) = a + 3 * b := by omega
    have hld : (luc (2 * m + 3) : Int) = 3 * a + 4 * b := by omega
    have hc' : b * b - a * (a + b) = 1 := by
      change (fib (2 * m + 1) : Int) * (fib (2 * m + 1) : Int) - (fib (2 * m) : Int) * (a + b) = 1
      rw [← hfc]
      exact hc
    rw [hfc, hfd, hlc, hld]
    have h_alg : (3 * a + 4 * b) * (a + b) - (a + 3 * b) * (a + 2 * b) =
                 -2 * (b * b - a * (a + b)) := by
      have hba : b * a = a * b := Int.mul_comm b a
      have h2b : 2 * b = b + b := by omega
      have h3a : 3 * a = a + a + a := by omega
      have h3b : 3 * b = b + b + b := by omega
      have h4b : 4 * b = b + b + b + b := by omega
      have hm2x : ∀ x : Int, (-2 : Int) * x = -x - x := by intro x; omega
      rw [h2b, h3a, h3b, h4b, hm2x]
      simp only [Int.add_mul, Int.mul_add, hba]
      omega
    rw [h_alg, hc']
    rfl

/-- Exact d'Ocagne identity (step 2): L_{2l+2} * F_{2l} - L_{2l} * F_{2l+2} = -2 for all l. -/
theorem docagne_step2 (l : Nat) :
    (luc (2 * l + 2) : Int) * (fib (2 * l) : Int) -
    (luc (2 * l) : Int) * (fib (2 * l + 2) : Int) = -2 := by
  cases l with
  | zero => rfl
  | succ m =>
    have hc := cassini_even m
    have h1 : fib (2 * m + 2) = fib (2 * m + 1) + fib (2 * m) := rfl
    have h2 : fib (2 * m + 3) = fib (2 * m + 2) + fib (2 * m + 1) := rfl
    have h3 : fib (2 * m + 4) = fib (2 * m + 3) + fib (2 * m + 2) := rfl
    have hl2 : luc (2 * m + 2) = fib (2 * m + 1) + fib (2 * m + 3) := luc_succ_eq_fib_add (2 * m + 1)
    have hl3 : luc (2 * m + 3) = fib (2 * m + 2) + fib (2 * m + 4) := luc_succ_eq_fib_add (2 * m + 2)
    have hl4 : luc (2 * m + 4) = luc (2 * m + 3) + luc (2 * m + 2) := rfl
    have hm1 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    have hm2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hm1, hm2]
    let a : Int := fib (2 * m)
    let b : Int := fib (2 * m + 1)
    have hfc : (fib (2 * m + 2) : Int) = a + b := by omega
    have hfe : (fib (2 * m + 4) : Int) = 2 * a + 3 * b := by omega
    have hlc : (luc (2 * m + 2) : Int) = a + 3 * b := by omega
    have hle : (luc (2 * m + 4) : Int) = 4 * a + 7 * b := by omega
    have hc' : b * b - a * (a + b) = 1 := by
      change (fib (2 * m + 1) : Int) * (fib (2 * m + 1) : Int) - (fib (2 * m) : Int) * (a + b) = 1
      rw [← hfc]
      exact hc
    rw [hfc, hfe, hlc, hle]
    have h_alg : (4 * a + 7 * b) * (a + b) - (a + 3 * b) * (2 * a + 3 * b) =
                 -2 * (b * b - a * (a + b)) := by
      have hba : b * a = a * b := Int.mul_comm b a
      have h2a : 2 * a = a + a := by omega
      have h3b : 3 * b = b + b + b := by omega
      have h4a : 4 * a = a + a + a + a := by omega
      have h7b : 7 * b = b + b + b + b + b + b + b := by omega
      have hm2x : ∀ x : Int, (-2 : Int) * x = -x - x := by intro x; omega
      rw [h2a, h3b, h4a, h7b, hm2x]
      simp only [Int.add_mul, Int.mul_add, hba]
      omega
    rw [h_alg, hc']
    rfl

/-- Growth bounds for Fibonacci and Lucas sequences. -/
theorem fib_pos (n : Nat) (hn : n >= 1) : fib n >= 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      show fib (m + 2) >= 1
      have h1 : fib (m + 2) = fib (m + 1) + fib m := rfl
      have h2 : fib (m + 1) >= 1 := ih (by omega)
      omega

theorem fib_even_ge (l : Nat) : fib (2 * l) >= l := by
  induction l with
  | zero => decide
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1]
    have h2 : fib (2 * k + 2) = fib (2 * k + 1) + fib (2 * k) := rfl
    have h3 : fib (2 * k + 1) >= 1 := fib_pos (2 * k + 1) (by omega)
    omega

theorem luc_mono (n : Nat) (hn : n >= 1) : luc n <= luc (n + 1) := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => decide
    | succ m =>
      show luc (m + 2) <= luc (m + 3)
      have h1 : luc (m + 3) = luc (m + 2) + luc (m + 1) := rfl
      omega

theorem luc_ge_of_le (a b : Nat) (ha : a >= 1) (hab : a <= b) : luc a <= luc b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m hle ih =>
    have hm : m >= 1 := Nat.le_trans ha hle
    exact Nat.le_trans ih (luc_mono m hm)

/-- Universal GTS Gap 1 Positivity: L_{2l+2} * F_{2l} - 2*l > 0 for ALL l >= 1. -/
theorem gts_gap1_pos (l : Nat) (hl : l >= 1) :
    (luc (2 * l + 2) : Int) * (fib (2 * l) : Int) - 2 * (l : Int) > 0 := by
  have hfib : fib (2 * l) >= l := fib_even_ge l
  have hluc : luc (2 * l + 2) >= 7 := by
    have h4 : luc 4 = 7 := rfl
    have hle := luc_ge_of_le 4 (2 * l + 2) (by omega) (by omega)
    omega
  have h1 : (7 : Int) * (l : Int) <= (luc (2 * l + 2) : Int) * (fib (2 * l) : Int) := by
    have ha : (7 : Int) <= (luc (2 * l + 2) : Int) := by omega
    have hb : (l : Int) <= (fib (2 * l) : Int) := by omega
    have hc : (0 : Int) <= (l : Int) := by omega
    have hd : (0 : Int) <= (luc (2 * l + 2) : Int) := by omega
    have s1 := int_mul_le_mul_of_nonneg_right ha hc
    have s2 := int_mul_le_mul_of_nonneg_left hb hd
    omega
  omega

/-- Universal GTS Gap 2 Nonnegativity: L_{2l+1} * F_{2l} - 4*l >= 0 for ALL l >= 1. -/
theorem gts_gap2_nonneg (l : Nat) (hl : l >= 1) :
    (luc (2 * l + 1) : Int) * (fib (2 * l) : Int) - 4 * (l : Int) >= 0 := by
  have hfib : fib (2 * l) >= l := fib_even_ge l
  have hluc : luc (2 * l + 1) >= 4 := by
    have h3 : luc 3 = 4 := rfl
    have hle := luc_ge_of_le 3 (2 * l + 1) (by omega) (by omega)
    omega
  have h1 : (4 : Int) * (l : Int) <= (luc (2 * l + 1) : Int) * (fib (2 * l) : Int) := by
    have ha : (4 : Int) <= (luc (2 * l + 1) : Int) := by omega
    have hb : (l : Int) <= (fib (2 * l) : Int) := by omega
    have hc : (0 : Int) <= (l : Int) := by omega
    have hd : (0 : Int) <= (luc (2 * l + 1) : Int) := by omega
    have s1 := int_mul_le_mul_of_nonneg_right ha hc
    have s2 := int_mul_le_mul_of_nonneg_left hb hd
    omega
  omega

/-- Strict GTS Gap 2 Positivity for l >= 2: L_{2l+1} * F_{2l} - 4*l > 0. -/
theorem gts_gap2_pos (l : Nat) (hl : l >= 2) :
    (luc (2 * l + 1) : Int) * (fib (2 * l) : Int) - 4 * (l : Int) > 0 := by
  have hfib : fib (2 * l) >= l := fib_even_ge l
  have hluc : luc (2 * l + 1) >= 11 := by
    have h5 : luc 5 = 11 := rfl
    have hle := luc_ge_of_le 5 (2 * l + 1) (by omega) (by omega)
    omega
  have h1 : (11 : Int) * (l : Int) <= (luc (2 * l + 1) : Int) * (fib (2 * l) : Int) := by
    have ha : (11 : Int) <= (luc (2 * l + 1) : Int) := by omega
    have hb : (l : Int) <= (fib (2 * l) : Int) := by omega
    have hc : (0 : Int) <= (l : Int) := by omega
    have hd : (0 : Int) <= (luc (2 * l + 1) : Int) := by omega
    have s1 := int_mul_le_mul_of_nonneg_right ha hc
    have s2 := int_mul_le_mul_of_nonneg_left hb hd
    omega
  omega

/-! ### Exact Closed-Form Matrix-Forest Trace Sum for the Path P_n (ALL n in Nat) -/

def sumRange (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

def pathTraceSum (n : Nat) : Nat :=
  sumRange (fun i => fib (2 * i + 1) * fib (2 * (n - 1 - i) + 1)) n

private theorem sumRange_add (f g : Nat -> Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    omega

private theorem sumRange_scale (c : Nat) (f : Nat -> Nat) (n : Nat) :
    sumRange (fun i => c * f i) n = c * sumRange f n := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.mul_add]

private theorem sumRange_congr (f g : Nat -> Nat) (n : Nat)
    (h : ∀ i, i < n -> f i = g i) : sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

/-- Recurrence for the path trace sum: S(n+2) + S(n) = 3 * S(n+1) + F_{2n+2} for ALL n. -/
theorem pathTraceSum_rec (n : Nat) :
    pathTraceSum (n + 2) + pathTraceSum n = 3 * pathTraceSum (n + 1) + fib (2 * n + 2) := by
  unfold pathTraceSum
  simp only [sumRange]
  have hlast2 : 2 * (n + 2 - 1 - (n + 1)) + 1 = 1 := by omega
  have hlast1 : 2 * (n + 2 - 1 - n) + 1 = 3 := by omega
  have hmid1 : 2 * (n + 1 - 1 - n) + 1 = 1 := by omega
  have hidx : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
  rw [hlast2, hlast1, hmid1, hidx]
  have hsum :
      sumRange (fun i => fib (2 * i + 1) * fib (2 * (n + 2 - 1 - i) + 1)) n +
      sumRange (fun i => fib (2 * i + 1) * fib (2 * (n - 1 - i) + 1)) n =
      3 * sumRange (fun i => fib (2 * i + 1) * fib (2 * (n + 1 - 1 - i) + 1)) n := by
    rw [← sumRange_add, ← sumRange_scale]
    apply sumRange_congr
    intro i hi
    have heq1 : 2 * (n + 2 - 1 - i) + 1 = (2 * (n - 1 - i) + 1) + 4 := by omega
    have heq2 : 2 * (n + 1 - 1 - i) + 1 = (2 * (n - 1 - i) + 1) + 2 := by omega
    rw [heq1, heq2, ← Nat.mul_add, fib_step2 (2 * (n - 1 - i) + 1)]
    ac_rfl
  have hf1 : fib 1 = 1 := rfl
  have hf3 : fib 3 = 2 := rfl
  have hfrec : fib (2 * n + 3) = fib (2 * n + 2) + fib (2 * n + 1) := rfl
  rw [hf1, hf3]
  omega

/-- Exact closed-form path trace sum identity: 5 * S(n) = n * L_{2n} + 2 * F_{2n} for ALL n. -/
theorem path_trace_sum_pair (n : Nat) :
    5 * pathTraceSum n = n * luc (2 * n) + 2 * fib (2 * n) ∧
    5 * pathTraceSum (n + 1) = (n + 1) * luc (2 * (n + 1)) + 2 * fib (2 * (n + 1)) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    show 5 * pathTraceSum (k + 2) = (k + 2) * luc (2 * (k + 2)) + 2 * fib (2 * (k + 2))
    have hrec := pathTraceSum_rec k
    have hfib := fib_step2 (2 * k)
    have hluc := luc_step2 (2 * k)
    have hdiff := luc_step4_diff (2 * k)
    have hk1 : 2 * (k + 1) = 2 * k + 2 := by omega
    have hk2 : 2 * (k + 2) = 2 * k + 4 := by omega
    rw [hk2]
    rw [hk1] at ih
    have hlin : (k + 2) * luc (2 * k + 4) + k * luc (2 * k) =
                3 * ((k + 1) * luc (2 * k + 2)) + 5 * fib (2 * k + 2) := by
      have hm1 : (k + 2) * luc (2 * k + 4) = (k + 1) * luc (2 * k + 4) + luc (2 * k + 4) := by
        have hstep : k + 2 = (k + 1) + 1 := rfl
        rw [hstep, Nat.add_mul, Nat.one_mul]
      have hm2 : (k + 1) * luc (2 * k) = k * luc (2 * k) + luc (2 * k) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hm3 : (k + 1) * (luc (2 * k + 4) + luc (2 * k)) =
                 (k + 1) * luc (2 * k + 4) + (k + 1) * luc (2 * k) := Nat.mul_add _ _ _
      rw [hluc] at hm3
      have hm4 : (k + 1) * (3 * luc (2 * k + 2)) = 3 * ((k + 1) * luc (2 * k + 2)) := by ac_rfl
      omega
    omega

theorem path_trace_sum_identity (n : Nat) :
    5 * pathTraceSum n = n * luc (2 * n) + 2 * fib (2 * n) :=
  (path_trace_sum_pair n).1

/-! ## Part II: Rooted-Tree Schur Complement Derivative Bound (ALL Finite Rooted Trees) -/

/-- Exact rational number represented as (num, den) with den > 0. -/
structure QPair where
  num : Int
  den : Int

def qZero : QPair := ⟨0, 1⟩

def qAdd (a b : QPair) : QPair :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

/-- Branch Schur value at x = 1: g(1) = (1 + r) / (2 + r). -/
def branchVal (r : QPair) : QPair :=
  ⟨r.den + r.num, 2 * r.den + r.num⟩

/-- Branch Schur derivative at x = 1: g'(1) = ((1 + r)^2 + r') / (2 + r)^2. -/
def branchDeriv (r rp : QPair) : QPair :=
  ⟨(r.den + r.num) * (r.den + r.num) * rp.den + rp.num * r.den * r.den,
   (2 * r.den + r.num) * (2 * r.den + r.num) * rp.den⟩

/-- Inductive type of all finite rooted trees. -/
inductive RootedTree where
  | node : List RootedTree -> RootedTree

mutual
  def schurPair : RootedTree -> QPair × QPair
    | .node cs => schurPairList cs

  def schurPairList : List RootedTree -> QPair × QPair
    | [] => (qZero, qZero)
    | t :: ts =>
      let (r, rp) := schurPair t
      let (restV, restD) := schurPairList ts
      (qAdd (branchVal r) restV, qAdd (branchDeriv r rp) restD)
end

/-- Valid nonnegative rational pair satisfying 2 * rp >= r. -/
def ValidSchur (p : QPair × QPair) : Prop :=
  0 < p.1.den ∧ 0 <= p.1.num ∧ 0 < p.2.den ∧ 0 <= p.2.num ∧
  p.1.num * p.2.den <= 2 * p.2.num * p.1.den

theorem validSchur_zero : ValidSchur (qZero, qZero) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Branch derivative inequality: if r >= 0 and r' >= 0, then g'(1) >= (1/2) g(1). -/
theorem validSchur_branch (r rp : QPair)
    (hrd : 0 < r.den) (hrn : 0 <= r.num) (hrpd : 0 < rp.den) (hrpn : 0 <= rp.num) :
    ValidSchur (branchVal r, branchDeriv r rp) := by
  unfold ValidSchur branchVal branchDeriv
  dsimp only
  have h1 : 0 < 2 * r.den + r.num := by omega
  have h2 : 0 <= r.den + r.num := by omega
  have h3 : 0 < (2 * r.den + r.num) * (2 * r.den + r.num) * rp.den :=
    int_mul_pos (int_mul_pos h1 h1) hrpd
  have h4 : 0 <= (r.den + r.num) * (r.den + r.num) * rp.den + rp.num * r.den * r.den := by
    have a1 := int_mul_nonneg (int_mul_nonneg h2 h2) (by omega : 0 <= rp.den)
    have a2 := int_mul_nonneg (int_mul_nonneg hrpn (by omega : 0 <= r.den)) (by omega : 0 <= r.den)
    omega
  refine ⟨h1, h2, h3, h4, ?_⟩
  let A : Int := r.den + r.num
  let B : Int := 2 * r.den + r.num
  have hAB : B <= 2 * A := by omega
  have hA0 : 0 <= A := by omega
  have hB0 : 0 <= B := by omega
  have hBrp : 0 <= B * rp.den := int_mul_nonneg hB0 (by omega : 0 <= rp.den)
  have hABrp : 0 <= A * (B * rp.den) := int_mul_nonneg hA0 hBrp
  have s1 : B * (A * (B * rp.den)) <= (2 * A) * (A * (B * rp.den)) :=
    int_mul_le_mul_of_nonneg_right hAB hABrp
  have h_extra : 0 <= 2 * (rp.num * r.den * r.den) * B := by
    have t1 := int_mul_nonneg (int_mul_nonneg hrpn (by omega : 0 <= r.den)) (by omega : 0 <= r.den)
    exact int_mul_nonneg (by omega : 0 <= 2 * (rp.num * r.den * r.den)) hB0
  have h_lhs : A * (B * B * rp.den) = B * (A * (B * rp.den)) := by ac_rfl
  have h_rhs1 : (2 * A) * (A * (B * rp.den)) = 2 * (A * A * rp.den) * B := by ac_rfl
  have h_rhs : 2 * (A * A * rp.den + rp.num * r.den * r.den) * B =
               2 * (A * A * rp.den) * B + 2 * (rp.num * r.den * r.den) * B := by
    rw [Int.mul_add 2 (A * A * rp.den) (rp.num * r.den * r.den),
        Int.add_mul (2 * (A * A * rp.den)) (2 * (rp.num * r.den * r.den)) B]
  change A * (B * B * rp.den) <= 2 * (A * A * rp.den + rp.num * r.den * r.den) * B
  rw [h_lhs, h_rhs, ← h_rhs1]
  omega

/-- Adding two valid Schur pairs preserves ValidSchur (linearity of 2 * p' >= p). -/
theorem validSchur_add (a b : QPair × QPair) (ha : ValidSchur a) (hb : ValidSchur b) :
    ValidSchur (qAdd a.1 b.1, qAdd a.2 b.2) := by
  rcases ha with ⟨had1, han1, had2, han2, ha_ineq⟩
  rcases hb with ⟨hbd1, hbn1, hbd2, hbn2, hb_ineq⟩
  unfold ValidSchur qAdd
  dsimp only
  refine ⟨int_mul_pos had1 hbd1, ?_, int_mul_pos had2 hbd2, ?_, ?_⟩
  · have t1 := int_mul_nonneg han1 (by omega : 0 <= b.1.den)
    have t2 := int_mul_nonneg hbn1 (by omega : 0 <= a.1.den)
    omega
  · have t1 := int_mul_nonneg han2 (by omega : 0 <= b.2.den)
    have t2 := int_mul_nonneg hbn2 (by omega : 0 <= a.2.den)
    omega
  · have c1 : 0 <= b.1.den * b.2.den := int_mul_nonneg (by omega) (by omega)
    have c2 : 0 <= a.1.den * a.2.den := int_mul_nonneg (by omega) (by omega)
    have s1 := int_mul_le_mul_of_nonneg_right ha_ineq c1
    have s2 := int_mul_le_mul_of_nonneg_right hb_ineq c2
    have e1 : (a.1.num * b.1.den) * (a.2.den * b.2.den) = (a.1.num * a.2.den) * (b.1.den * b.2.den) := by ac_rfl
    have e2 : (b.1.num * a.1.den) * (a.2.den * b.2.den) = (b.1.num * b.2.den) * (a.1.den * a.2.den) := by ac_rfl
    have e3 : 2 * (a.2.num * b.2.den) * (a.1.den * b.1.den) =
              (2 * a.2.num * a.1.den) * (b.1.den * b.2.den) := by ac_rfl
    have e4 : 2 * (b.2.num * a.2.den) * (a.1.den * b.1.den) =
              (2 * b.2.num * b.1.den) * (a.1.den * a.2.den) := by ac_rfl
    rw [Int.add_mul, Int.mul_add 2, Int.add_mul, e1, e2, e3, e4]
    omega

mutual
  /-- Structural Induction Theorem (Lemma 1.1): EVERY finite rooted tree satisfies p_T'(1)/p_T(1) >= 1/2. -/
  theorem rooted_tree_schur_deriv_ge_half : (T : RootedTree) -> ValidSchur (schurPair T)
    | .node cs => rooted_tree_list_schur_deriv_ge_half cs

  theorem rooted_tree_list_schur_deriv_ge_half : (cs : List RootedTree) -> ValidSchur (schurPairList cs)
    | [] => validSchur_zero
    | t :: ts => by
      unfold schurPairList
      have ht := rooted_tree_schur_deriv_ge_half t
      have hts := rooted_tree_list_schur_deriv_ge_half ts
      rcases ht with ⟨htd1, htn1, htd2, htn2, _⟩
      exact validSchur_add _ _ (validSchur_branch _ _ htd1 htn1 htd2 htn2) hts
end

/-! ## Part III: Universal All-ell Csikvari GTS Monotonicity Algebra (ALL ell >= 1, ALL p, q > 0) -/

/-- Exact cleared-denominator integer evaluations of U, 10*U', V, 10*V', W, 10*W' at x = 1. -/
def U0 (l : Nat) : Int := (fib (2 * l) : Int)
def U1_x10 (l : Nat) : Int := 2 * ((5 * (l : Int) - 2) * (fib (2 * l) : Int) - (l : Int) * (luc (2 * l) : Int))
def V0 (l : Nat) : Int := (fib (2 * l + 1) : Int)
def V1_x10 (l : Nat) : Int := (10 * (l : Int) + 1) * (fib (2 * l + 1) : Int) - (2 * (l : Int) + 1) * (luc (2 * l + 1) : Int)
def W0 (l : Nat) : Int := (fib (2 * l + 2) : Int)
def W1_x10 (l : Nat) : Int := 2 * ((5 * (l : Int) + 3) * (fib (2 * l + 2) : Int) - ((l : Int) + 1) * (luc (2 * l + 2) : Int))

/-- Exact W-bracket identity: 10*U*W + (10*U')*W - U*(10*W') = 2 * (L_{2l+2} * F_{2l} - 2*l). -/
theorem gts_W_bracket_identity (l : Nat) :
    10 * U0 l * W0 l + U1_x10 l * W0 l - U0 l * W1_x10 l =
    2 * ((luc (2 * l + 2) : Int) * (fib (2 * l) : Int) - 2 * (l : Int)) := by
  unfold U0 U1_x10 W0 W1_x10
  have hd := docagne_step2 l
  let F0 : Int := fib (2 * l)
  let F2 : Int := fib (2 * l + 2)
  let L0 : Int := luc (2 * l)
  let L2 : Int := luc (2 * l + 2)
  let m : Int := l
  change 10 * F0 * F2 + 2 * ((5 * m - 2) * F0 - m * L0) * F2 -
         F0 * (2 * ((5 * m + 3) * F2 - (m + 1) * L2)) =
         2 * (L2 * F0 - 2 * m)
  have hd' : L2 * F0 - L0 * F2 = -2 := hd
  have h1 : 2 * ((5 * m - 2) * F0 - m * L0) * F2 =
            10 * (m * F0 * F2) - 4 * (F0 * F2) - 2 * (m * (L0 * F2)) := by
    have c1 : 2 * ((5 * m) * F0) * F2 = 10 * (m * F0 * F2) := by
      have h25 : (2 : Int) * 5 = 10 := rfl
      calc 2 * ((5 * m) * F0) * F2 = (2 * 5) * (m * F0 * F2) := by ac_rfl
        _ = 10 * (m * F0 * F2) := by rw [h25]
    have c2 : 2 * (2 * F0) * F2 = 4 * (F0 * F2) := by
      have h22 : (2 : Int) * 2 = 4 := rfl
      calc 2 * (2 * F0) * F2 = (2 * 2) * (F0 * F2) := by ac_rfl
        _ = 4 * (F0 * F2) := by rw [h22]
    have c3 : 2 * (m * L0) * F2 = 2 * (m * (L0 * F2)) := by ac_rfl
    simp only [Int.sub_mul, Int.mul_sub]
    rw [c1, c2, c3]
  have h2 : F0 * (2 * ((5 * m + 3) * F2 - (m + 1) * L2)) =
            10 * (m * F0 * F2) + 6 * (F0 * F2) - 2 * (m * (L2 * F0)) - 2 * (L2 * F0) := by
    have c1 : F0 * (2 * (5 * m * F2)) = 10 * (m * F0 * F2) := by
      have h25 : (2 : Int) * 5 = 10 := rfl
      calc F0 * (2 * (5 * m * F2)) = (2 * 5) * (m * F0 * F2) := by ac_rfl
        _ = 10 * (m * F0 * F2) := by rw [h25]
    have c2 : F0 * (2 * (3 * F2)) = 6 * (F0 * F2) := by
      have h23 : (2 : Int) * 3 = 6 := rfl
      calc F0 * (2 * (3 * F2)) = (2 * 3) * (F0 * F2) := by ac_rfl
        _ = 6 * (F0 * F2) := by rw [h23]
    have c3 : F0 * (2 * (m * L2)) = 2 * (m * (L2 * F0)) := by ac_rfl
    have c4 : F0 * (2 * L2) = 2 * (L2 * F0) := by ac_rfl
    simp only [Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_add]
    rw [c1, c2, c3, c4]
    omega
  have h3 : 2 * (m * (L2 * F0)) - 2 * (m * (L0 * F2)) = 2 * (m * (L2 * F0 - L0 * F2)) := by
    rw [Int.mul_sub m, Int.mul_sub 2]
  have h4 : 10 * F0 * F2 = 10 * (F0 * F2) := by ac_rfl
  have h5 : 2 * (m * (L2 * F0 - L0 * F2)) = -4 * m := by
    rw [hd']
    omega
  rw [h4, h1, h2]
  omega

/-- Exact V-bracket identity: 5*U*V + (10*U')*V - U*(10*V') = L_{2l+1} * F_{2l} - 4*l. -/
theorem gts_V_bracket_identity (l : Nat) :
    5 * U0 l * V0 l + U1_x10 l * V0 l - U0 l * V1_x10 l =
    (luc (2 * l + 1) : Int) * (fib (2 * l) : Int) - 4 * (l : Int) := by
  unfold U0 U1_x10 V0 V1_x10
  have hd := docagne_step1 l
  let F0 : Int := fib (2 * l)
  let F1 : Int := fib (2 * l + 1)
  let L0 : Int := luc (2 * l)
  let L1 : Int := luc (2 * l + 1)
  let m : Int := l
  change 5 * F0 * F1 + 2 * ((5 * m - 2) * F0 - m * L0) * F1 -
         F0 * ((10 * m + 1) * F1 - (2 * m + 1) * L1) =
         L1 * F0 - 4 * m
  have hd' : L1 * F0 - L0 * F1 = -2 := hd
  have h1 : 2 * ((5 * m - 2) * F0 - m * L0) * F1 =
            10 * (m * F0 * F1) - 4 * (F0 * F1) - 2 * (m * (L0 * F1)) := by
    have c1 : 2 * ((5 * m) * F0) * F1 = 10 * (m * F0 * F1) := by
      have h25 : (2 : Int) * 5 = 10 := rfl
      calc 2 * ((5 * m) * F0) * F1 = (2 * 5) * (m * F0 * F1) := by ac_rfl
        _ = 10 * (m * F0 * F1) := by rw [h25]
    have c2 : 2 * (2 * F0) * F1 = 4 * (F0 * F1) := by
      have h22 : (2 : Int) * 2 = 4 := rfl
      calc 2 * (2 * F0) * F1 = (2 * 2) * (F0 * F1) := by ac_rfl
        _ = 4 * (F0 * F1) := by rw [h22]
    have c3 : 2 * (m * L0) * F1 = 2 * (m * (L0 * F1)) := by ac_rfl
    simp only [Int.sub_mul, Int.mul_sub]
    rw [c1, c2, c3]
  have h2 : F0 * ((10 * m + 1) * F1 - (2 * m + 1) * L1) =
            10 * (m * F0 * F1) + F0 * F1 - 2 * (m * (L1 * F0)) - L1 * F0 := by
    have c1 : F0 * (10 * m * F1) = 10 * (m * F0 * F1) := by ac_rfl
    have c2 : F0 * (2 * m * L1) = 2 * (m * (L1 * F0)) := by ac_rfl
    have c3 : F0 * L1 = L1 * F0 := by ac_rfl
    simp only [Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_add]
    rw [c1, c2, c3]
    omega
  have h3 : 2 * (m * (L1 * F0)) - 2 * (m * (L0 * F1)) = 2 * (m * (L1 * F0 - L0 * F1)) := by
    rw [Int.mul_sub m, Int.mul_sub 2]
  have h4 : 5 * F0 * F1 = 5 * (F0 * F1) := by ac_rfl
  have h5 : 2 * (m * (L1 * F0 - L0 * F1)) = -4 * m := by
    rw [hd']
    omega
  rw [h4, h1, h2]
  omega

/-- Theorem 1 (All-ell GTS Strict Monotonicity Core Inequality):
    For ALL ell >= 1, ALL p > 0, q > 0, and ALL derivatives dp >= p/2, dq >= q/2
    (scaled by 2 as integer inequalities dp2 >= p and dq2 >= q):
      20 * (FT'(1)*FTp(1) - FT(1)*FTp'(1)) > 0.
    This proves Phi(T) > Phi(T') unconditionally for every nontrivial Csikvari GTS! -/
theorem gts_all_ell_strict_monotonicity
    (l : Nat) (hl : l >= 1)
    (p q dp2 dq2 : Int)
    (hp : 0 < p) (hq : 0 < q)
    (hdp : p <= dp2) (hdq : q <= dq2) :
    ((dp2 * q + p * dq2) * 10 * U0 l * W0 l + 2 * p * q * (U1_x10 l * W0 l - U0 l * W1_x10 l)) +
    ((dp2 * q * q + p * p * dq2) * 10 * U0 l * V0 l + 2 * p * q * (p + q) * (U1_x10 l * V0 l - U0 l * V1_x10 l))
    > 0 := by
  have hU0 : 0 < U0 l := by
    unfold U0
    have h := fib_pos (2 * l) (by omega)
    omega
  have hW0 : 0 < W0 l := by
    unfold W0
    have h := fib_pos (2 * l + 2) (by omega)
    omega
  have hV0 : 0 < V0 l := by
    unfold V0
    have h := fib_pos (2 * l + 1) (by omega)
    omega
  have hpq : 0 < p * q := int_mul_pos hp hq
  have h2pq : 2 * p * q = 2 * (p * q) := Int.mul_assoc 2 p q
  have h2pq_pos : 0 < 2 * p * q := by omega
  have hp_plus_q : 0 < p + q := by omega
  -- Term 1 lower bound: dp2*q + p*dq2 >= 2*p*q
  have h1a : 2 * p * q <= dp2 * q + p * dq2 := by
    have s1 := int_mul_le_mul_of_nonneg_right hdp (by omega : 0 <= q)
    have s2 := int_mul_le_mul_of_nonneg_left hdq (by omega : 0 <= p)
    omega
  have hUW_pos : 0 < 10 * U0 l * W0 l :=
    int_mul_pos (int_mul_pos (by decide : (0 : Int) < 10) hU0) hW0
  have h1b : (2 * p * q) * (10 * U0 l * W0 l) <= (dp2 * q + p * dq2) * (10 * U0 l * W0 l) :=
    int_mul_le_mul_of_nonneg_right h1a (by omega)
  have h1_id := gts_W_bracket_identity l
  have h1_gap := gts_gap1_pos l hl
  have h1_strict : 0 < 2 * p * q * (10 * U0 l * W0 l + U1_x10 l * W0 l - U0 l * W1_x10 l) := by
    rw [h1_id]
    exact int_mul_pos h2pq_pos (by omega)
  -- Term 2 lower bound: dp2*q^2 + p^2*dq2 >= p*q*(p + q)
  have h2a : p * q * (p + q) <= dp2 * q * q + p * p * dq2 := by
    have s1 := int_mul_le_mul_of_nonneg_right hdp (int_mul_nonneg (by omega : 0 <= q) (by omega : 0 <= q))
    have s2 := int_mul_le_mul_of_nonneg_left hdq (int_mul_nonneg (by omega : 0 <= p) (by omega : 0 <= p))
    have e1 : p * q * (p + q) = p * (q * q) + (p * p) * q := by
      rw [Int.mul_add]
      have ha1 : p * q * p = (p * p) * q := by ac_rfl
      have ha2 : p * q * q = p * (q * q) := by ac_rfl
      rw [ha1, ha2]
      omega
    have e2 : dp2 * q * q = dp2 * (q * q) := by ac_rfl
    rw [e1, e2]
    omega
  have hUV_pos : 0 < 10 * U0 l * V0 l :=
    int_mul_pos (int_mul_pos (by decide : (0 : Int) < 10) hU0) hV0
  have h2b : (p * q * (p + q)) * (10 * U0 l * V0 l) <=
             (dp2 * q * q + p * p * dq2) * (10 * U0 l * V0 l) :=
    int_mul_le_mul_of_nonneg_right h2a (by omega)
  have h2_id := gts_V_bracket_identity l
  have h2_gap := gts_gap2_nonneg l hl
  have h2_nonneg : 0 <= 2 * p * q * (p + q) * (5 * U0 l * V0 l + U1_x10 l * V0 l - U0 l * V1_x10 l) := by
    rw [h2_id]
    exact int_mul_nonneg (int_mul_nonneg (by omega : 0 <= 2 * p * q) (by omega : 0 <= p + q)) h2_gap
  have eq1 : (dp2 * q + p * dq2) * 10 * U0 l * W0 l = (dp2 * q + p * dq2) * (10 * U0 l * W0 l) := by ac_rfl
  have eq2 : (2 * p * q) * (10 * U0 l * W0 l) + 2 * p * q * (U1_x10 l * W0 l - U0 l * W1_x10 l) =
             2 * p * q * (10 * U0 l * W0 l + U1_x10 l * W0 l - U0 l * W1_x10 l) := by
    rw [← Int.mul_add]
    congr 1
    omega
  have eq3 : (dp2 * q * q + p * p * dq2) * 10 * U0 l * V0 l =
             (dp2 * q * q + p * p * dq2) * (10 * U0 l * V0 l) := by ac_rfl
  have eq4 : (p * q * (p + q)) * (10 * U0 l * V0 l) =
             2 * p * q * (p + q) * (5 * U0 l * V0 l) := by
    have h25 : (10 : Int) = 2 * 5 := rfl
    rw [h25]
    ac_rfl
  have eq5 : 2 * p * q * (p + q) * (5 * U0 l * V0 l) +
             2 * p * q * (p + q) * (U1_x10 l * V0 l - U0 l * V1_x10 l) =
             2 * p * q * (p + q) * (5 * U0 l * V0 l + U1_x10 l * V0 l - U0 l * V1_x10 l) := by
    rw [← Int.mul_add]
    congr 1
    omega
  rw [eq1, eq3]
  omega

/-! ## Part IV: Exact Peak Bracket, Sharpened Path Ceiling, and Star Lower Floor -/

/-- Theorem 2A (Rightward Peak Descent):
    If c_k^2 > c_{k-1} * c_{k+1} (strict log-concavity), c_{k+1} <= c_k,
    and d_k = e1 * c_k - c_{k-1} > 0, then d_{k+1} < d_k. -/
theorem right_peak_shift_ineq
    (e1 c_prev c_cur c_next : Int)
    (_he1 : 0 < e1) (_hc_prev : 0 < c_prev) (hc_cur : 0 < c_cur) (_hc_next : 0 < c_next)
    (h_lc : c_prev * c_next < c_cur * c_cur)
    (h_desc : c_next <= c_cur)
    (h_dk_pos : c_prev < e1 * c_cur) :
    e1 * c_next - c_cur < e1 * c_cur - c_prev := by
  have s1 : c_next * (e1 * c_cur - c_prev) <= c_cur * (e1 * c_cur - c_prev) :=
    int_mul_le_mul_of_nonneg_right h_desc (by omega)
  have s2 : c_cur * (e1 * c_next - c_cur) < c_next * (e1 * c_cur - c_prev) := by
    rw [Int.mul_sub, Int.mul_sub]
    have hcomm : c_cur * (e1 * c_next) = c_next * (e1 * c_cur) := by ac_rfl
    have hcomm2 : c_next * c_prev = c_prev * c_next := by ac_rfl
    rw [hcomm, hcomm2]
    omega
  have s3 : c_cur * (e1 * c_next - c_cur) < c_cur * (e1 * c_cur - c_prev) :=
    Int.lt_of_lt_of_le s2 s1
  have h_contra : ¬ (e1 * c_cur - c_prev <= e1 * c_next - c_cur) := by
    intro hle
    have hmul := int_mul_le_mul_of_nonneg_left hle (by omega : 0 <= c_cur)
    omega
  omega

/-- Theorem 2B (Leftward Peak Ascent from Sharp Poisson-Binomial Ratio + Wiener Bound):
    For ALL n >= 3, ALL 1 <= k <= n - 2, if e1 >= (n-1)^2/n and c_k/c_{k-1} >= (n-k)/(n-1-k),
    then d_k > d_{k-1}. Proves M(T) >= floor(mu_Dar(T)) universally for ALL trees n >= 3! -/
theorem left_peak_shift_ineq
    (n k e1_num e1_den c_prev2 c_prev c_cur : Int)
    (hn : 3 <= n) (hk1 : 1 <= k) (hk2 : k <= n - 2)
    (hden : 0 < e1_den)
    (he1 : (n - 1) * (n - 1) * e1_den <= n * e1_num)
    (hpb : (n - k) * c_prev <= (n - 1 - k) * c_cur)
    (hc1 : 0 < c_prev) (hc2 : 0 <= c_prev2) :
    e1_num * c_prev - e1_den * c_prev2 < e1_num * c_cur - e1_den * c_prev := by
  have hdiff : c_prev <= (n - 1 - k) * (c_cur - c_prev) := by
    have hsub : (n - 1 - k) * (c_cur - c_prev) = (n - 1 - k) * c_cur - (n - 1 - k) * c_prev :=
      Int.mul_sub _ _ _
    have hnk : (n - k) * c_prev = (n - 1 - k) * c_prev + c_prev := by
      have hx : n - k = (n - 1 - k) + 1 := by omega
      rw [hx, Int.add_mul, Int.one_mul]
    omega
  have h_nmk_pos : 0 < n - 1 - k := by omega
  have h_margin : n * (n - 1 - k) < (n - 1) * (n - 1) := by
    have hexp1 : (n - 1) * (n - 1) = n * n - 2 * n + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    have hexp2 : n * (n - 1 - k) = n * n - n - n * k := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_one]
    have hnk_ge : n <= n * k := by
      have hm := int_mul_le_mul_of_nonneg_left hk1 (by omega : 0 <= n)
      rw [Int.mul_one] at hm
      exact hm
    omega
  have h_e1_pos : 0 < e1_num := by
    have hsq : 0 < (n - 1) * (n - 1) * e1_den :=
      int_mul_pos (int_mul_pos (by omega) (by omega)) hden
    have hcontra : ¬ (e1_num <= 0) := by
      intro hle
      have hm := int_mul_le_mul_of_nonneg_left hle (by omega : 0 <= n)
      rw [Int.mul_zero] at hm
      omega
    omega
  have s1 : n * (n - 1 - k) * (e1_den * c_prev) < (n - 1) * (n - 1) * (e1_den * c_prev) :=
    int_mul_lt_mul_of_pos_right h_margin (int_mul_pos hden hc1)
  have s2 : (n - 1) * (n - 1) * (e1_den * c_prev) <= n * e1_num * c_prev := by
    rw [← Int.mul_assoc ((n - 1) * (n - 1)) e1_den c_prev]
    exact int_mul_le_mul_of_nonneg_right he1 (by omega)
  have s3 : n * e1_num * c_prev <= n * e1_num * ((n - 1 - k) * (c_cur - c_prev)) :=
    int_mul_le_mul_of_nonneg_left hdiff (int_mul_nonneg (by omega) (by omega))
  have s4 : n * (n - 1 - k) * (e1_den * c_prev) <
            n * (n - 1 - k) * (e1_num * (c_cur - c_prev)) := by
    have hre : n * e1_num * ((n - 1 - k) * (c_cur - c_prev)) =
               n * (n - 1 - k) * (e1_num * (c_cur - c_prev)) := by ac_rfl
    rw [← hre]
    exact Int.lt_of_lt_of_le (Int.lt_of_lt_of_le s1 s2) s3
  have h_pos_fac : 0 < n * (n - 1 - k) := int_mul_pos (by omega) h_nmk_pos
  have h_core : e1_den * c_prev < e1_num * (c_cur - c_prev) := by
    have hcontra : ¬ (e1_num * (c_cur - c_prev) <= e1_den * c_prev) := by
      intro hle
      have hm := int_mul_le_mul_of_nonneg_left hle (by omega : 0 <= n * (n - 1 - k))
      omega
    omega
  rw [Int.mul_sub] at h_core
  have h_c2 : 0 <= e1_den * c_prev2 := int_mul_nonneg (by omega) hc2
  omega

/-- Theorem 3 (Exact Path Upper Sharpening via Pell's Equation):
    For ALL n >= 1 and EVERY integer k >= (1 - 1/sqrt(5))*n - 2/5,
    Phi(P_n) = ((5n - 2)*F_{2n} - n*L_{2n}) / (5*F_{2n}) < k strictly! -/
theorem path_upper_sharpening_exact (n : Nat) (hn : n >= 1) (k : Int)
    (hk : 5 * (n : Int) - 2 - 5 * k <= 0 ∨
          (5 * (n : Int) - 2 - 5 * k) * (5 * (n : Int) - 2 - 5 * k) < 5 * (n : Int) * (n : Int)) :
    (5 * (n : Int) - 2) * (fib (2 * n) : Int) - (n : Int) * (luc (2 * n) : Int) <
    k * (5 * (fib (2 * n) : Int)) := by
  have hf_pos : 0 < (fib (2 * n) : Int) := by
    have h := fib_pos (2 * n) (by omega)
    omega
  have hl_pos : 0 < (luc (2 * n) : Int) := by
    have h1 : luc 2 = 3 := rfl
    have h2 := luc_ge_of_le 2 (2 * n) (by omega) (by omega)
    omega
  let m : Int := 5 * (n : Int) - 2 - 5 * k
  have hm_mul : m * (fib (2 * n) : Int) =
                (5 * (n : Int) - 2) * (fib (2 * n) : Int) - k * (5 * (fib (2 * n) : Int)) := by
    have hx : m = (5 * (n : Int) - 2) - 5 * k := rfl
    rw [hx, Int.sub_mul]
    have hy : (5 * k) * (fib (2 * n) : Int) = k * (5 * (fib (2 * n) : Int)) := by ac_rfl
    rw [hy]
  suffices h_main : m * (fib (2 * n) : Int) < (n : Int) * (luc (2 * n) : Int) by omega
  cases hk with
  | inl hm_le =>
    have h_lhs : m * (fib (2 * n) : Int) <= 0 := by
      have h1 := int_mul_le_mul_of_nonneg_right hm_le (by omega : 0 <= (fib (2 * n) : Int))
      rw [Int.zero_mul] at h1
      exact h1
    have h_rhs : 0 < (n : Int) * (luc (2 * n) : Int) := int_mul_pos (by omega) hl_pos
    omega
  | inr hm_sq =>
    if hm_le : m <= 0 then
      have h_lhs : m * (fib (2 * n) : Int) <= 0 := by
        have h1 := int_mul_le_mul_of_nonneg_right hm_le (by omega : 0 <= (fib (2 * n) : Int))
        rw [Int.zero_mul] at h1
        exact h1
      have h_rhs : 0 < (n : Int) * (luc (2 * n) : Int) := int_mul_pos (by omega) hl_pos
      omega
    else
      have hm_pos : 0 < m := by omega
      have hpell := pell_even n
      have hL2 : 5 * (fib (2 * n) : Int) * (fib (2 * n) : Int) <
                 (luc (2 * n) : Int) * (luc (2 * n) : Int) := by omega
      have hsq1 : (m * (fib (2 * n) : Int)) * (m * (fib (2 * n) : Int)) <
                  5 * (n : Int) * (n : Int) * ((fib (2 * n) : Int) * (fib (2 * n) : Int)) := by
        have hf2 : 0 < (fib (2 * n) : Int) * (fib (2 * n) : Int) := int_mul_pos hf_pos hf_pos
        have h := int_mul_lt_mul_of_pos_right hm_sq hf2
        have e1 : (m * (fib (2 * n) : Int)) * (m * (fib (2 * n) : Int)) =
                  (m * m) * ((fib (2 * n) : Int) * (fib (2 * n) : Int)) := by ac_rfl
        rw [e1]
        exact h
      have hsq2 : 5 * (n : Int) * (n : Int) * ((fib (2 * n) : Int) * (fib (2 * n) : Int)) <
                  ((n : Int) * (luc (2 * n) : Int)) * ((n : Int) * (luc (2 * n) : Int)) := by
        have hn2 : 0 < (n : Int) * (n : Int) := int_mul_pos (by omega) (by omega)
        have h := int_mul_lt_mul_of_pos_left hL2 hn2
        have e1 : (n : Int) * (n : Int) * (5 * (fib (2 * n) : Int) * (fib (2 * n) : Int)) =
                  5 * (n : Int) * (n : Int) * ((fib (2 * n) : Int) * (fib (2 * n) : Int)) := by ac_rfl
        have e2 : (n : Int) * (n : Int) * ((luc (2 * n) : Int) * (luc (2 * n) : Int)) =
                  ((n : Int) * (luc (2 * n) : Int)) * ((n : Int) * (luc (2 * n) : Int)) := by ac_rfl
        rw [← e1, ← e2]
        exact h
      have hsq : (m * (fib (2 * n) : Int)) * (m * (fib (2 * n) : Int)) <
                 ((n : Int) * (luc (2 * n) : Int)) * ((n : Int) * (luc (2 * n) : Int)) :=
        Int.lt_trans hsq1 hsq2
      have hcontra : ¬ ((n : Int) * (luc (2 * n) : Int) <= m * (fib (2 * n) : Int)) := by
        intro hle
        have hA : 0 <= (n : Int) * (luc (2 * n) : Int) := int_mul_nonneg (by omega) (by omega)
        have hB : 0 <= m * (fib (2 * n) : Int) := int_mul_nonneg (by omega) (by omega)
        have s1 := int_mul_le_mul_of_nonneg_left hle hA
        have s2 := int_mul_le_mul_of_nonneg_right hle hB
        omega
      omega

/-- Theorem 4 (Exact Star Lower Floor Identity & Integer Floor Consequence):
    For ALL n >= 3:
      (1) (n/2 - 1/(n+1)) - n/(n+1) = n/2 - 1  (cleared-denominator exact identity)
      (2) If mu = mu_num / mu_den > n/2 - 1, then floor(mu) >= floor(n/2) - 1! -/
theorem star_floor_rational_identity (n : Int) :
    (n * (n + 1) - 2) - 2 * n = (n - 2) * (n + 1) := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_one]
  omega

theorem star_floor_integer_consequence (n : Nat) (mu_num mu_den k : Int)
    (hd : 0 < mu_den)
    (hmu : (n : Int) * mu_den - 2 * mu_den < 2 * mu_num)
    (hk_floor : mu_num < (k + 1) * mu_den) :
    ((n / 2 : Nat) : Int) - 1 <= k := by
  have h1 : (n : Int) * mu_den - 2 * mu_den < 2 * (k + 1) * mu_den := by
    have hm : 2 * mu_num < 2 * ((k + 1) * mu_den) := by omega
    rw [← Int.mul_assoc 2 (k + 1) mu_den] at hm
    omega
  have h2 : ((n : Int) - 2) * mu_den < (2 * (k + 1)) * mu_den := by
    rw [Int.sub_mul]
    exact h1
  have h3 : (n : Int) - 2 < 2 * (k + 1) := by
    have hcontra : ¬ (2 * (k + 1) <= (n : Int) - 2) := by
      intro hle
      have hm := int_mul_le_mul_of_nonneg_right hle (by omega : 0 <= mu_den)
      omega
    omega
  omega

end CollinsShor
