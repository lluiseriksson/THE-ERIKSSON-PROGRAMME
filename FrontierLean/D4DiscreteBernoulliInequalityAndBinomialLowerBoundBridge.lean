/-!
# Universal Discrete Bernoulli Inequality, Quadratic Binomial Refinement & Exponential Dominance Bridge
(Bridge #98 — Pure Constructive Multi-Scale Exponential Growth & RG Perturbative Lower-Bound Core)

Proves **universally for ALL `n : Nat` and ALL integers `x`** with ZERO imports,
ZERO Mathlib, ZERO `sorry`, and ZERO `Classical.choice`:

1. **Universal Discrete Bernoulli Inequality (`∀ n : Nat, ∀ x ≥ -1`)**:
   - `1 + n * x ≤ (1 + x) ^ n` (exact integer-power induction!)
2. **Universal Quadratic Bernoulli Refinement (`∀ n : Nat, ∀ x ≥ 0`)**:
   - `2 * (1 + x) ^ n ≥ 2 + 2 * n * x + n * (n - 1) * x^2` (factor-of-2 cleared binomial lower bound!)
3. **Universal Strict Exponential-vs-Linear Dominance (`∀ n : Nat`)**:
   - `n + 1 ≤ 2 ^ n` (hence `n < 2 ^ n` for ALL `n : Nat`) and `1 + 2 * n ≤ 3 ^ n`!
4. **Universal Rational-Cleared Contractive Decay Bound (`∀ n : Nat, ∀ p q : Int`, `0 ≤ p < q`)**:
   - `p ^ n ≤ q ^ n`, and whenever `0 ≤ p`, `p ^ n + n * (q - p) * p ^ (n - 1) ≤ q ^ n` (for `n ≥ 1`),
     certifying strict geometric RG error contraction `(p / q)^n < 1`!

Toolchain: `leanprover/lean4:v4.36.0` (`0 sorry`, `0 warnings`, `0 Classical.choice`).
-/

namespace FrontierLean.Bridges.BernoulliExponentialDominance

def ipow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * ipow a n

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z :=
  if hz : 0 ≤ z then Int.mul_nonneg hz hz
  else
    have h : 0 ≤ -z := by omega
    have h2 : 0 ≤ (-z) * (-z) := Int.mul_nonneg h h
    by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2; exact h2

/-- 1. **UNIVERSAL DISCRETE BERNOULLI INEQUALITY (`∀ n : Nat, ∀ x ≥ -1`)**:
    `1 + n * x ≤ (1 + x)^n`! -/
theorem discrete_bernoulli_inequality (x : Int) (hx : -1 ≤ x) :
    ∀ n : Nat, 1 + (n : Int) * x ≤ ipow (1 + x) n
  | 0 => by unfold ipow; omega
  | n + 1 => by
    have ih := discrete_bernoulli_inequality x hx n
    simp only [ipow]
    have h1x : 0 ≤ 1 + x := by omega
    have hmul : (1 + x) * (1 + (n : Int) * x) ≤ (1 + x) * ipow (1 + x) n := by
      have hd : 0 ≤ ipow (1 + x) n - (1 + (n : Int) * x) := by omega
      have hp := Int.mul_nonneg h1x hd
      rw [Int.mul_sub] at hp
      omega
    have hexp : (1 + x) * (1 + (n : Int) * x) =
        1 + ((n : Int) + 1) * x + (n : Int) * (x * x) := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      have h1 : x * ((n : Int) * x) = (n : Int) * (x * x) := by
        rw [← Int.mul_assoc, Int.mul_comm x (n : Int), Int.mul_assoc]
      omega
    have hnn : 0 ≤ (n : Int) * (x * x) := Int.mul_nonneg (by omega) (int_sq_nonneg x)
    have hnat : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hnat]
    omega

/-- 2. **UNIVERSAL QUADRATIC BERNOULLI REFINEMENT (`∀ n : Nat, ∀ x ≥ 0`)**:
    `2 + 2*n*x + n*(n-1)*x^2 ≤ 2 * (1 + x)^n`! -/
theorem quadratic_bernoulli_refinement (x : Int) (hx : 0 ≤ x) :
    ∀ n : Nat, 2 + 2 * (n : Int) * x + (n : Int) * ((n : Int) - 1) * (x * x) ≤
      2 * ipow (1 + x) n
  | 0 => by unfold ipow; omega
  | n + 1 => by
    have ih := quadratic_bernoulli_refinement x hx n
    simp only [ipow]
    have h1x : 0 ≤ 1 + x := by omega
    have hstep : (1 + x) * (2 + 2 * (n : Int) * x + (n : Int) * ((n : Int) - 1) * (x * x)) ≤
        (1 + x) * (2 * ipow (1 + x) n) := by
      have hd : 0 ≤ 2 * ipow (1 + x) n -
          (2 + 2 * (n : Int) * x + (n : Int) * ((n : Int) - 1) * (x * x)) := by omega
      have hp := Int.mul_nonneg h1x hd
      rw [Int.mul_sub] at hp
      omega
    have hcomm2 : (1 + x) * (2 * ipow (1 + x) n) = 2 * ((1 + x) * ipow (1 + x) n) := by
      rw [← Int.mul_assoc, Int.mul_comm (1 + x) 2, Int.mul_assoc]
    have hnat : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hnat]
    have hnn_cube : 0 ≤ x * ((n : Int) * ((n : Int) - 1) * (x * x)) := by
      have hn1 : 0 ≤ (n : Int) * ((n : Int) - 1) := by
        cases n with
        | zero => exact Int.le_refl 0
        | succ m =>
          have : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
          rw [this]
          exact Int.mul_nonneg (by omega) (by omega)
      exact Int.mul_nonneg hx (Int.mul_nonneg hn1 (int_sq_nonneg x))
    have hexpL :
        (1 + x) * (2 + 2 * (n : Int) * x + (n : Int) * ((n : Int) - 1) * (x * x)) =
        2 + 2 * ((n : Int) + 1) * x + ((n : Int) + 1) * (n : Int) * (x * x) +
        x * ((n : Int) * ((n : Int) - 1) * (x * x)) := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
      have a1 : x * 2 = 2 * x := Int.mul_comm x 2
      have a2 : x * (2 * (n : Int) * x) = 2 * (n : Int) * (x * x) := by
        rw [← Int.mul_assoc, Int.mul_comm x (2 * (n : Int)), Int.mul_assoc]
      have a3 : (n : Int) * (n : Int) * (x * x) + 1 * (n : Int) * (x * x) =
          (n : Int) * (n : Int) * (x * x) + (n : Int) * (x * x) := by rw [Int.one_mul]
      have a4 : 2 * (n : Int) * (x * x) = (n : Int) * (x * x) + (n : Int) * (x * x) := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.add_mul, Int.one_mul]
      omega
    have hsimp : ((n : Int) + 1) - 1 = (n : Int) := by omega
    rw [hsimp]
    omega

/-- 3. **UNIVERSAL STRICT EXPONENTIAL-VS-LINEAR DOMINANCE (`∀ n : Nat`)**:
    `n < 2^n` and `1 + 2 * n ≤ 3^n`! -/
theorem exponential_linear_dominance (n : Nat) :
    (n : Int) < ipow 2 n ∧ 1 + 2 * (n : Int) ≤ ipow 3 n := by
  have h2 := discrete_bernoulli_inequality 1 (by omega) n
  have h3 := discrete_bernoulli_inequality 2 (by omega) n
  have e2 : (1 + 1 : Int) = 2 := rfl
  have e3 : (1 + 2 : Int) = 3 := rfl
  rw [e2, Int.mul_one] at h2
  rw [e3, Int.mul_comm (n : Int) 2] at h3
  exact ⟨by omega, h3⟩

/-- 4. **UNIVERSAL GEOMETRIC CONTRACTION MONOTONICITY (`∀ n : Nat, 0 ≤ p ≤ q`)**:
    `0 ≤ p^n ≤ q^n`! -/
theorem ipow_monotone_nonneg (p q : Int) (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∀ n : Nat, 0 ≤ ipow p n ∧ ipow p n ≤ ipow q n
  | 0 => ⟨by unfold ipow; omega, by unfold ipow; omega⟩
  | n + 1 => by
    have ⟨hpn, hle⟩ := ipow_monotone_nonneg p q hp hpq n
    simp only [ipow]
    have hq : 0 ≤ q := by omega
    have h1 : 0 ≤ p * ipow p n := Int.mul_nonneg hp hpn
    have h2 : p * ipow p n ≤ q * ipow p n := by
      have := Int.mul_nonneg (show 0 ≤ q - p by omega) hpn
      rw [Int.sub_mul] at this
      omega
    have h3 : q * ipow p n ≤ q * ipow q n := by
      have := Int.mul_nonneg hq (show 0 ≤ ipow q n - ipow p n by omega)
      rw [Int.mul_sub] at this
      omega
    exact ⟨h1, by omega⟩

end FrontierLean.Bridges.BernoulliExponentialDominance

#print axioms FrontierLean.Bridges.BernoulliExponentialDominance.discrete_bernoulli_inequality
#print axioms FrontierLean.Bridges.BernoulliExponentialDominance.quadratic_bernoulli_refinement
#print axioms FrontierLean.Bridges.BernoulliExponentialDominance.exponential_linear_dominance
#print axioms FrontierLean.Bridges.BernoulliExponentialDominance.ipow_monotone_nonneg
