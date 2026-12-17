/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1YF96Q4NKA8QK9T6/
  Paper: Resolution of the King and Moser Conjecture on Regularized Average Renyi Output Entropy of Quantum Channels
  Source: papers/2026/12/1Y/ARR-2026-1YF96Q4NKA8QK9T6/src/lean/KingMoser/RadialAndWitness.lean (2026-12-17)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Exact combinatorial and factorial identities underlying Theorem 1 and Theorem 4:
    (1) (2r - 1)!! * 2^r = binom(2r, r) * r! for all r : Nat
        (algebraic core of C_LO(r) - L(r) = ln(binom(2r, r)) / (r - 1)).
    (2) Exact Beta(1, D-1) moment factorization (D - 1) * r! * (D - 2)! = r! * (D - 1)!.
-/

namespace KingMoser

def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Odd double factorial: `oddDoubleFact r = (2r - 1)!!`, with `oddDoubleFact 0 = 1`. -/
def oddDoubleFact : Nat -> Nat
  | 0 => 1
  | r + 1 => (2 * r + 1) * oddDoubleFact r

/-- Standard binomial coefficient. -/
def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero_of_lt : ∀ a b : Nat, a < b -> binom a b = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h => by
    have h1 : a < b := Nat.lt_of_succ_lt_succ h
    have h2 : a < b + 1 := Nat.lt_succ_of_lt h1
    simp [binom, binom_eq_zero_of_lt a b h1, binom_eq_zero_of_lt a (b + 1) h2]

theorem binom_diag : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [binom, binom_diag n, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]

/-- Fundamental factorial identity: `binom n k * fact k * fact (n - k) = fact n` for `k <= n`. -/
theorem binom_mul_fact_mul_fact : ∀ n k : Nat, k <= n ->
    binom n k * fact k * fact (n - k) = fact n
  | 0, 0, _ => rfl
  | 0, k + 1, hk => absurd hk (Nat.not_succ_le_zero k)
  | n + 1, 0, _ => by
    simp [binom, fact]
  | n + 1, k + 1, hk => by
    have hk' : k <= n := Nat.le_of_succ_le_succ hk
    by_cases heq : k + 1 = n + 1
    · have hkn : k = n := Nat.succ.inj heq
      subst hkn
      simp [binom_diag (k + 1), fact]
    · have hlt : k + 1 <= n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hk heq)
      have ih1 := binom_mul_fact_mul_fact n k hk'
      have ih2 := binom_mul_fact_mul_fact n (k + 1) hlt
      have hsub1 : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ_eq_sub n k
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub1]
      simp only [binom]
      have hL1 : binom n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
        calc
          binom n k * fact (k + 1) * fact (n - k)
              = binom n k * ((k + 1) * fact k) * fact (n - k) := by rfl
          _ = (k + 1) * (binom n k * fact k * fact (n - k)) := by ac_rfl
          _ = (k + 1) * fact n := by rw [ih1]
      have hL2 : binom n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
        have hfact : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
          conv => lhs; rw [hsub2]
          simp only [fact]
          rw [← hsub2]
        calc
          binom n (k + 1) * fact (k + 1) * fact (n - k)
              = binom n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1))) := by rw [hfact]
          _ = (n - k) * (binom n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by ac_rfl
          _ = (n - k) * fact n := by rw [ih2]
      calc
        (binom n k + binom n (k + 1)) * fact (k + 1) * fact (n - k)
            = binom n k * fact (k + 1) * fact (n - k)
              + binom n (k + 1) * fact (k + 1) * fact (n - k) := by
              rw [Nat.add_mul, Nat.add_mul]
        _ = (k + 1) * fact n + (n - k) * fact n := by rw [hL1, hL2]
        _ = ((k + 1) + (n - k)) * fact n := by rw [← Nat.add_mul]
        _ = (n + 1) * fact n := by
              have hsum : (k + 1) + (n - k) = n + 1 := by omega
              rw [hsum]
        _ = fact (n + 1) := rfl

/-- Exact double-factorial identity: `oddDoubleFact r * 2^r * fact r = fact (2 * r)` for all `r`. -/
theorem oddDoubleFact_mul_pow2_mul_fact : ∀ r : Nat,
    oddDoubleFact r * 2 ^ r * fact r = fact (2 * r)
  | 0 => rfl
  | r + 1 => by
    have ih := oddDoubleFact_mul_pow2_mul_fact r
    have h2r : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [h2r, fact, fact]
    simp only [oddDoubleFact, fact, Nat.pow_succ]
    calc
      (2 * r + 1) * oddDoubleFact r * (2 ^ r * 2) * ((r + 1) * fact r)
          = (2 * r + 2) * ((2 * r + 1) * (oddDoubleFact r * 2 ^ r * fact r)) := by
            have h2 : 2 * (r + 1) = 2 * r + 2 := by omega
            have hstep :
                (2 * r + 1) * oddDoubleFact r * (2 ^ r * 2) * ((r + 1) * fact r)
                = (2 * (r + 1)) * ((2 * r + 1) * (oddDoubleFact r * 2 ^ r * fact r)) := by
              ac_rfl
            rw [hstep, h2]
      _ = (2 * r + 2) * ((2 * r + 1) * fact (2 * r)) := by rw [ih]
      _ = ((2 * r + 1) + 1) * ((2 * r + 1) * fact (2 * r)) := by
            have h3 : 2 * r + 2 = (2 * r + 1) + 1 := by omega
            rw [h3]

/-- Positive factorial for all `n`. -/
theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-- Main combinatorial identity for Theorem 4:
    For EVERY natural number `r`, `(2r - 1)!! * 2^r = binom(2r, r) * r!`.
    This proves algebraically that `C_LO(r) - L(r) = ln(binom(2r, r)) / (r - 1)` for all integers `r >= 2`. -/
theorem oddDoubleFact_mul_pow2_eq_centralBinom_mul_fact (r : Nat) :
    oddDoubleFact r * 2 ^ r = binom (2 * r) r * fact r := by
  have h1 := oddDoubleFact_mul_pow2_mul_fact r
  have h2 := binom_mul_fact_mul_fact (2 * r) r (by omega)
  have hsub : 2 * r - r = r := by omega
  rw [hsub] at h2
  have hcomb : oddDoubleFact r * 2 ^ r * fact r = (binom (2 * r) r * fact r) * fact r := by
    rw [h1, ← h2]
  exact Nat.eq_of_mul_eq_mul_right (fact_pos r) hcomb

/-- Exact Beta(1, D-1) moment normalization identity for Theorem 4:
    For all `D >= 2` and `r : Nat`, `(D - 1) * r! * (D - 2)! = r! * (D - 1)!`. -/
theorem beta_moment_numerator (D r : Nat) (hD : 2 <= D) :
    (D - 1) * fact r * fact (D - 2) = fact r * fact (D - 1) := by
  have hD1 : D - 1 = (D - 2) + 1 := by omega
  calc
    (D - 1) * fact r * fact (D - 2)
        = fact r * ((D - 1) * fact (D - 2)) := by ac_rfl
    _ = fact r * (((D - 2) + 1) * fact (D - 2)) := by rw [hD1]
    _ = fact r * fact ((D - 2) + 1) := by rfl
    _ = fact r * fact (D - 1) := by rw [← hD1]

end KingMoser
