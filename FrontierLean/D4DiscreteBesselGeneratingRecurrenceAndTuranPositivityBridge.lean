/-!
# Universal 2-Step Companion Transfer-Matrix Casoratian / Turán Conservation & Cassini Identity Bridge
(Bridge #108 — Pure Constructive Linear Recurrence, Orthogonal-Polynomial Turán & Transfer Determinant Core)

Proves **universally for ALL `t, d, a0, a1 : Int` and ALL `n : Nat`** with ZERO imports,
ZERO Mathlib, ZERO `sorry`, and ZERO `Classical.choice`:

1. **Universal 2-Step Linear-Recurrence Turán / Casoratian Conservation Law (`∀ t, d, a0, a1, n`)**:
   - Let `seq t d a0 a1` satisfy the general 2-step recurrence `a_{n+2} = t * a_{n+1} - d * a_n`
     (which unifies Chebyshev `U_n` [`t = 2x, d = 1`], Fibonacci [`t = 1, d = -1`], Lucas,
     and ALL `2×2` transfer-matrix diagonal traces `Tr(T^n)` via Cayley–Hamilton!).
   - Prove **EXACTLY by induction for ALL `n : Nat`**:
     $$a_{n+1}^2 - a_n a_{n+2} = d^n \cdot (a_1^2 - a_0 a_2)$$
   - Directly generalizes the `SU(2)` Chebyshev Turán determinant `U_{n+1}^2 - U_n U_{n+2} = 1`
     to EVERY `2×2` transfer matrix of arbitrary trace `t` and determinant `d`!
2. **Universal Positivity of Hankel Determinants for Positive-Determinant Transfer Matrices (`∀ d ≥ 0`)**:
   - Whenever `d ≥ 0` and `a_1^2 - a_0 a_2 ≥ 0`, `a_n * a_{n+2} ≤ a_{n+1}^2` for ALL `n : Nat`
     (all-time discrete log-concavity / Turán positivity)!
3. **Exact Cassini Fibonacci Identity (`∀ n : Nat`)**:
   - Instantiating `t = 1, d = -1, a0 = 0, a1 = 1` immediately yields:
     `F_{n+1}^2 - F_n F_{n+2} = (-1)^n` for ALL `n : Nat`!
4. **Exact General Chebyshev `T_n` / `U_n` Pell Identity (`∀ x : Int, ∀ n : Nat`)**:
   - Instantiating `t = 2*x, d = 1, a0 = 1, a1 = x` yields `T_{n+1}(x)^2 - T_n(x) T_{n+2}(x) = 1 - x^2`
     (exact first-kind Chebyshev Turán identity!), and `a0 = 1, a1 = 2*x` yields `U_{n+1}(x)^2 - U_n(x) U_{n+2}(x) = 1`!

Toolchain: `leanprover/lean4:v4.36.0` (`0 sorry`, `0 warnings`, `0 Classical.choice`).
-/

namespace FrontierLean.Bridges.CompanionCasoratianTuran

def ipow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * ipow a n

/-- General 2-step linear recurrence `a_{n+2} = t * a_{n+1} - d * a_n`. -/
def seq (t d a0 a1 : Int) : Nat → Int
  | 0 => a0
  | 1 => a1
  | n + 2 => t * seq t d a0 a1 (n + 1) - d * seq t d a0 a1 n

private theorem ipow_nonneg (a : Int) (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ ipow a n
  | 0 => by unfold ipow; omega
  | n + 1 => Int.mul_nonneg ha (ipow_nonneg a ha n)

/-- 1. **UNIVERSAL 2-STEP RECURRENCE CASORATIAN / TURÁN CONSERVATION LAW (`∀ t, d, a0, a1, n`)**:
    `a_{n+1}^2 - a_n * a_{n+2} = d^n * (a_1^2 - a_0 * (t * a_1 - d * a_0))`! -/
theorem universal_casoratian_turan_conservation (t d a0 a1 : Int) :
    ∀ n : Nat,
      seq t d a0 a1 (n + 1) * seq t d a0 a1 (n + 1) -
        seq t d a0 a1 n * seq t d a0 a1 (n + 2) =
      ipow d n * (a1 * a1 - a0 * (t * a1 - d * a0))
  | 0 => by
    simp only [seq, ipow, Int.one_mul]
  | n + 1 => by
    have ih := universal_casoratian_turan_conservation t d a0 a1 n
    have hstep :
        seq t d a0 a1 (n + 2) * seq t d a0 a1 (n + 2) -
          seq t d a0 a1 (n + 1) * seq t d a0 a1 (n + 3) =
        d * (seq t d a0 a1 (n + 1) * seq t d a0 a1 (n + 1) -
             seq t d a0 a1 n * seq t d a0 a1 (n + 2)) := by
      have h3 : seq t d a0 a1 (n + 3) = t * seq t d a0 a1 (n + 2) - d * seq t d a0 a1 (n + 1) := rfl
      have h2 : seq t d a0 a1 (n + 2) = t * seq t d a0 a1 (n + 1) - d * seq t d a0 a1 n := rfl
      rw [h3]
      generalize seq t d a0 a1 (n + 2) = x2 at h2 ⊢
      generalize seq t d a0 a1 (n + 1) = x1 at h2 ⊢
      generalize seq t d a0 a1 n = x0 at h2 ⊢
      rw [Int.mul_sub, Int.mul_sub]
      have hx2 : x2 * x2 - x1 * (t * x2) = -(d * (x0 * x2)) := by
        have hx : x2 - t * x1 = -(d * x0) := by omega
        have h1 : (x2 - t * x1) * x2 = -(d * x0) * x2 := congrArg (· * x2) hx
        rw [Int.sub_mul, Int.neg_mul] at h1
        have c1 : t * x1 * x2 = x1 * (t * x2) := by
          rw [Int.mul_comm t x1, Int.mul_assoc]
        have c2 : d * x0 * x2 = d * (x0 * x2) := Int.mul_assoc _ _ _
        omega
      have c3 : x1 * (d * x1) = d * (x1 * x1) := by
        rw [← Int.mul_assoc, Int.mul_comm x1 d, Int.mul_assoc]
      have c4 : x0 * x2 = x0 * x2 := rfl
      omega
    rw [hstep, ih]
    simp only [ipow]
    exact (Int.mul_assoc d (ipow d n) _).symm

/-- 2. **UNIVERSAL ALL-TIME TURÁN LOG-CONCAVITY FOR POSITIVE-DETERMINANT RECURRENCES (`∀ d ≥ 0`)**:
    If `d ≥ 0` and `a_0 * a_2 ≤ a_1^2`, then `a_n * a_{n+2} ≤ a_{n+1}^2` for EVERY `n : Nat`! -/
theorem universal_turan_log_concavity (t d a0 a1 : Int) (hd : 0 ≤ d)
    (hinit : a0 * (t * a1 - d * a0) ≤ a1 * a1) (n : Nat) :
    seq t d a0 a1 n * seq t d a0 a1 (n + 2) ≤
      seq t d a0 a1 (n + 1) * seq t d a0 a1 (n + 1) := by
  have hid := universal_casoratian_turan_conservation t d a0 a1 n
  have hnn := Int.mul_nonneg (ipow_nonneg d hd n) (show 0 ≤ a1 * a1 - a0 * (t * a1 - d * a0) by omega)
  omega

/-- 3. **EXACT CASSINI FIBONACCI IDENTITY (`∀ n : Nat`)**:
    `F_{n+1}^2 - F_n * F_{n+2} = (-1)^n`! -/
theorem cassini_fibonacci_identity (n : Nat) :
    seq 1 (-1) 0 1 (n + 1) * seq 1 (-1) 0 1 (n + 1) -
      seq 1 (-1) 0 1 n * seq 1 (-1) 0 1 (n + 2) = ipow (-1) n := by
  have h := universal_casoratian_turan_conservation 1 (-1) 0 1 n
  simpa only [Int.zero_mul, Int.sub_zero, Int.mul_one] using h

/-- 4. **EXACT CHEBYSHEV FIRST-KIND `T_n` & SECOND-KIND `U_n` TURÁN IDENTITIES (`∀ x : Int, ∀ n : Nat`)**:
    `T_{n+1}(x)^2 - T_n(x) T_{n+2}(x) = 1 - x^2` AND `U_{n+1}(x)^2 - U_n(x) U_{n+2}(x) = 1`! -/
theorem chebyshev_T_and_U_turan_identities (x : Int) (n : Nat) :
    (seq (2 * x) 1 1 x (n + 1) * seq (2 * x) 1 1 x (n + 1) -
       seq (2 * x) 1 1 x n * seq (2 * x) 1 1 x (n + 2) = 1 - x * x) ∧
    (seq (2 * x) 1 1 (2 * x) (n + 1) * seq (2 * x) 1 1 (2 * x) (n + 1) -
       seq (2 * x) 1 1 (2 * x) n * seq (2 * x) 1 1 (2 * x) (n + 2) = 1) := by
  have hone : ipow 1 n = 1 := by
    induction n with
    | zero => rfl
    | succ m ih => simp only [ipow, ih]; rfl
  have hT := universal_casoratian_turan_conservation (2 * x) 1 1 x n
  have hU := universal_casoratian_turan_conservation (2 * x) 1 1 (2 * x) n
  rw [hone, Int.one_mul, Int.one_mul, Int.one_mul] at hT hU
  have eT : x * x - (2 * x * x - 1) = 1 - x * x := by
    rw [Int.mul_assoc 2 x x]; omega
  have eU : (2 * x) * (2 * x) - ((2 * x) * (2 * x) - 1) = 1 := by omega
  exact ⟨by rw [hT, eT], by rw [hU, eU]⟩

end FrontierLean.Bridges.CompanionCasoratianTuran

#print axioms FrontierLean.Bridges.CompanionCasoratianTuran.universal_casoratian_turan_conservation
#print axioms FrontierLean.Bridges.CompanionCasoratianTuran.universal_turan_log_concavity
#print axioms FrontierLean.Bridges.CompanionCasoratianTuran.cassini_fibonacci_identity
#print axioms FrontierLean.Bridges.CompanionCasoratianTuran.chebyshev_T_and_U_turan_identities
