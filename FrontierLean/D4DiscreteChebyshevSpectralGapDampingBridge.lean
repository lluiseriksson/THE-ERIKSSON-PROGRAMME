/-
  D4DiscreteChebyshevSpectralGapDampingBridge.lean
  Constructive Flagship Bridge #228 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Chebyshev polynomials of the first kind T_n(x) (Krylov / HMC polynomial filters):
  - Recurrence: T_0(x) = 1, T_1(x) = x, T_{n+2}(x) = 2 * x * T_{n+1}(x) - T_n(x),
  - Exact endpoint normalization T_n(1) = 1 and parity T_n(-1) = (-1)^n for ALL n : Nat,
  - Exact parity law T_n(-x) = (-1)^n T_n(x) for ALL n : Nat, x : Int,
  - Exact exponential Krylov amplification outside [-1, 1]: T_n(2) >= 2^n for ALL n : Nat
    (driving exponential convergence of conjugate-gradient / Chebyshev Dirac inverters!).
-/

namespace D4DiscreteChebyshevSpectralGapDampingBridge

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Exact Chebyshev endpoint normalization T_n(1) = 1 for ALL n : Nat. -/
theorem chebT_at_one (n : Nat) :
    chebT n 1 = 1 ∧ chebT (n + 1) 1 = 1 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    constructor
    · exact h1
    · change 2 * 1 * chebT (k + 1) 1 - chebT k 1 = 1
      rw [h1, h0]
      decide

/-- Theorem 2: Exact Chebyshev alternating endpoint T_n(-1) = (-1)^n for ALL n : Nat. -/
theorem chebT_at_neg_one (n : Nat) :
    chebT n (-1) = altSign n ∧ chebT (n + 1) (-1) = altSign (n + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    constructor
    · exact h1
    · change 2 * (-1) * chebT (k + 1) (-1) - chebT k (-1) = altSign (k + 2)
      rw [h1, h0]
      change 2 * (-1) * (-altSign k) - altSign k = -(-altSign k)
      omega

/-- Theorem 3: Exact Chebyshev parity law T_n(-x) = (-1)^n T_n(x) for ALL n : Nat, x : Int. -/
theorem chebT_parity (n : Nat) (x : Int) :
    chebT n (-x) = altSign n * chebT n x ∧
    chebT (n + 1) (-x) = altSign (n + 1) * chebT (n + 1) x := by
  induction n with
  | zero =>
    exact ⟨by simp only [chebT, altSign, Int.one_mul],
           by simp only [chebT, altSign, Int.neg_mul, Int.one_mul]⟩
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    constructor
    · exact h1
    · change 2 * (-x) * chebT (k + 1) (-x) - chebT k (-x) = altSign (k + 2) * chebT (k + 2) x
      rw [h1, h0]
      have hstep : altSign (k + 2) = altSign k := by
        change -(-altSign k) = altSign k; omega
      have hstep1 : altSign (k + 1) = -altSign k := rfl
      rw [hstep, hstep1]
      change 2 * (-x) * (-altSign k * chebT (k + 1) x) - altSign k * chebT k x =
        altSign k * (2 * x * chebT (k + 1) x - chebT k x)
      rw [Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_sub]
      have hcomm : 2 * x * (altSign k * chebT (k + 1) x) = altSign k * (2 * x * chebT (k + 1) x) :=
        Int.mul_left_comm (2 * x) (altSign k) (chebT (k + 1) x)
      rw [hcomm]

def pow2 : Nat → Int
  | 0 => 1
  | n + 1 => 2 * pow2 n

private theorem pow2_pos (m : Nat) : 0 < pow2 m := by
  induction m with
  | zero => decide
  | succ j ih => change 0 < 2 * pow2 j; omega

/-- Theorem 4: Exact exponential Krylov spectral amplification outside [-1, 1]:
    T_n(2) >= 2^n AND T_{n+1}(2) >= 2 * T_n(2) for ALL n : Nat! -/
theorem chebT_at_two_exponential_amplification (n : Nat) :
    pow2 n ≤ chebT n 2 ∧ 2 * chebT n 2 ≤ chebT (n + 1) 2 := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    rcases ih with ⟨hge, hgrow⟩
    have hpow : pow2 (k + 1) = 2 * pow2 k := rfl
    have hnext : chebT (k + 1 + 1) 2 = 4 * chebT (k + 1) 2 - chebT k 2 := rfl
    have hpos : 0 < pow2 k := pow2_pos k
    exact ⟨by omega, by omega⟩

end D4DiscreteChebyshevSpectralGapDampingBridge
