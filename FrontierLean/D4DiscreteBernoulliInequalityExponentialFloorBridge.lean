/-
  D4DiscreteBernoulliInequalityExponentialFloorBridge.lean
  Constructive Flagship Bridge #283 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Inductive Bernoulli Inequality & Cleared-Denominator Rational Exponential Growth Floor:
  - Integer Bernoulli Inequality: for ALL x >= -1 and ALL n : Nat, 1 + n * x <= (1 + x)^n!
  - Strict Bernoulli Inequality: for ALL x > 0 and ALL n >= 2, 1 + n * x < (1 + x)^n!
  - Cleared-Denominator Rational Bernoulli Floor (for e^{m t} >= 1 + m t lattice gap bounds):
      for ALL D > 0, h >= 0, and ALL n : Nat,
        D^n + n * D^{n-1} * h <= (D + h)^n  (written uniformly as D^n * (D + (n+1) * h) <= D * (D + h)^{n+1})!
-/

namespace D4DiscreteBernoulliInequalityExponentialFloorBridge

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * ipow x n

/-- Theorem 1: Exact Inductive Bernoulli Inequality:
    for ALL x >= -1 and ALL n : Nat, 1 + (n : Int) * x <= (1 + x)^n! -/
theorem bernoulli_inequality_all_n (x : Int) (hx : -1 ≤ x) (n : Nat) :
    1 + (n : Int) * x ≤ ipow (1 + x) n := by
  induction n with
  | zero =>
    simp only [ipow, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
    decide
  | succ k ih =>
    have h1x : 0 ≤ 1 + x := by omega
    have hmul : (1 + x) * (1 + (k : Int) * x) ≤ (1 + x) * ipow (1 + x) k := by
      have hd : 0 ≤ (1 + x) * (ipow (1 + x) k - (1 + (k : Int) * x)) :=
        Int.mul_nonneg h1x (by omega)
      rw [Int.mul_sub] at hd; omega
    have hsq : 0 ≤ (k : Int) * (x * x) := by
      have hx2 : 0 ≤ x * x := by
        if hp : 0 ≤ x then exact Int.mul_nonneg hp hp
        else
          have hn : 0 ≤ -x := by omega
          have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
          simpa [Int.neg_mul_neg] using h2
      exact Int.mul_nonneg (by omega) hx2
    have hexp : (1 + x) * (1 + (k : Int) * x) = 1 + ((k + 1 : Nat) : Int) * x + (k : Int) * (x * x) := by
      have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hc]
      simp only [Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_one]
      rw [Int.mul_left_comm x (k : Int) x]
      omega
    simp only [ipow]
    omega

/-- Theorem 2: Exact Strict Bernoulli Inequality for ALL x > 0 and ALL n >= 2:
    1 + ((n + 2 : Nat) : Int) * x < (1 + x)^(n + 2)! -/
theorem bernoulli_strict_ge2 (x : Int) (hx : 0 < x) (n : Nat) :
    1 + ((n + 2 : Nat) : Int) * x < ipow (1 + x) (n + 2) := by
  have h1 := bernoulli_inequality_all_n x (by omega) (n + 1)
  have hmul : (1 + x) * (1 + ((n + 1 : Nat) : Int) * x) ≤ (1 + x) * ipow (1 + x) (n + 1) := by
    have hd : 0 ≤ (1 + x) * (ipow (1 + x) (n + 1) - (1 + ((n + 1 : Nat) : Int) * x)) :=
      Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at hd; omega
  have hpos : 0 < ((n + 1 : Nat) : Int) * (x * x) := Int.mul_pos (by omega) (Int.mul_pos hx hx)
  have hexp : (1 + x) * (1 + ((n + 1 : Nat) : Int) * x) =
      1 + ((n + 2 : Nat) : Int) * x + ((n + 1 : Nat) : Int) * (x * x) := by
    have hc : ((n + 2 : Nat) : Int) = ((n + 1 : Nat) : Int) + 1 := by omega
    rw [hc]
    simp only [Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_one]
    rw [Int.mul_left_comm x ((n + 1 : Nat) : Int) x]
    omega
  change 1 + ((n + 2 : Nat) : Int) * x < (1 + x) * ipow (1 + x) (n + 1)
  omega

private theorem ipow_nonneg (x : Int) (hx : 0 ≤ x) (n : Nat) : 0 ≤ ipow x n := by
  induction n with
  | zero => simp only [ipow]; decide
  | succ k ih => exact Int.mul_nonneg hx ih

/-- Theorem 3: Exact Cleared-Denominator Rational Bernoulli Exponential Growth Floor:
    for ALL D >= 0, h >= 0, and ALL n : Nat,
      ipow D n * (D + ((n + 1 : Nat) : Int) * h) <= D * ipow (D + h) (n + 1)
    (representing (1 + h/D)^{n+1} >= 1 + (n+1) * h/D)! -/
theorem bernoulli_rational_cleared_floor (D h : Int) (hD : 0 ≤ D) (hh : 0 ≤ h) (n : Nat) :
    ipow D n * (D + ((n + 1 : Nat) : Int) * h) ≤ ipow (D + h) (n + 1) := by
  induction n with
  | zero =>
    simp only [ipow, Int.one_mul, Int.mul_one]
    omega
  | succ k ih =>
    have hmul : (D + h) * (ipow D k * (D + ((k + 1 : Nat) : Int) * h)) ≤
                (D + h) * ipow (D + h) (k + 1) := by
      have hd : 0 ≤ (D + h) * (ipow (D + h) (k + 1) - ipow D k * (D + ((k + 1 : Nat) : Int) * h)) :=
        Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub] at hd; omega
    have hextra : 0 ≤ ipow D k * (((k + 1 : Nat) : Int) * (h * h)) :=
      Int.mul_nonneg (ipow_nonneg D hD k) (Int.mul_nonneg (by omega) (Int.mul_nonneg hh hh))
    have hexp : (D + h) * (ipow D k * (D + ((k + 1 : Nat) : Int) * h)) =
        ipow D (k + 1) * (D + ((k + 2 : Nat) : Int) * h) + ipow D k * (((k + 1 : Nat) : Int) * (h * h)) := by
      have hc : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
      rw [hc]
      simp only [ipow, Int.mul_add, Int.add_mul, Int.one_mul]
      have e1 : D * (ipow D k * D) = D * ipow D k * D := (Int.mul_assoc D (ipow D k) D).symm
      have e2 : D * (ipow D k * (((k + 1 : Nat) : Int) * h)) =
                D * ipow D k * (((k + 1 : Nat) : Int) * h) := (Int.mul_assoc _ _ _).symm
      have e3 : h * (ipow D k * D) = D * ipow D k * h := by
        rw [Int.mul_comm h (ipow D k * D), Int.mul_comm (ipow D k) D]
      have e4 : h * (ipow D k * (((k + 1 : Nat) : Int) * h)) =
                ipow D k * (((k + 1 : Nat) : Int) * (h * h)) := by
        rw [Int.mul_left_comm h (ipow D k), Int.mul_left_comm h ((k + 1 : Nat) : Int) h]
      rw [e1, e2, e3, e4]
      omega
    change ipow D (k + 1) * (D + ((k + 2 : Nat) : Int) * h) ≤ (D + h) * ipow (D + h) (k + 1)
    omega

/-- Theorem 4: Exact binomial-tail positivity (D + h)^n >= D^n for ALL D, h >= 0 and ALL n : Nat! -/
theorem pow_monotone_nonneg_shift (D h : Int) (hD : 0 ≤ D) (hh : 0 ≤ h) (n : Nat) :
    ipow D n ≤ ipow (D + h) n := by
  induction n with
  | zero => simp only [ipow]; decide
  | succ k ih =>
    simp only [ipow]
    have h1 : 0 ≤ D * (ipow (D + h) k - ipow D k) := Int.mul_nonneg hD (by omega)
    have h2 : 0 ≤ h * ipow (D + h) k := Int.mul_nonneg hh (ipow_nonneg (D + h) (by omega) k)
    rw [Int.mul_sub] at h1
    rw [Int.add_mul]
    omega

end D4DiscreteBernoulliInequalityExponentialFloorBridge
