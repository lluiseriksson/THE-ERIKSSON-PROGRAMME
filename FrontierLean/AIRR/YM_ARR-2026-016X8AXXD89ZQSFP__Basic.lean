/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-016X8AXXD89ZQSFP/
  Paper: Exact Minimax Theory of Physical KMS and Bisognano-Wichmann Analytic Continuation: Conformal Zolotarev Persistence, Modular-Nuclearity Phase Transitions, and Discrete-Lattice Thresholds
  Source: papers/2026/12/01/ARR-2026-016X8AXXD89ZQSFP/lean/KMSMinimax12/Basic.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  KMSMinimax12.Basic
  Pure-Init (zero Mathlib, zero Classical.choice) foundational combinatorics and
  integer/natural-number helpers for M4 Paper #12.
-/

namespace KMSMinimax12

/-- Pure-Init binomial coefficient C(n, k). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ n k : Nat, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp [choose, choose_eq_zero_of_lt n k (by omega), choose_eq_zero_of_lt n (k + 1) (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [choose, ih, choose_eq_zero_of_lt n (n + 1) (by omega)]

/-- Sum over k = 0..n of f(k) in Nat. -/
def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => f 0
  | m + 1 => sumNat m f + f (m + 1)

/-- Sum over k = 0..n of f(k) in Int. -/
def sumInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => f 0
  | m + 1 => sumInt m f + f (m + 1)

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun k => f k + g k) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat, ih]
    omega

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun k => f k + g k) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun k => c * f k) = c * sumInt n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt, ih, Int.mul_add]

theorem sumInt_le_sumInt (n : Nat) (f g : Nat → Int) (h : ∀ k, k ≤ n → f k ≤ g k) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [sumInt]
    have h1 := ih (fun k hk => h k (Nat.le_trans hk (Nat.le_succ m)))
    have h2 := h (m + 1) (Nat.le_refl (m + 1))
    omega

end KMSMinimax12
