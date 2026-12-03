/-
  D4DiscreteDiscreteDiscreteFibonacciQMatrixPowerCassiniAllNBridge.lean
  Constructive Flagship Bridge #556 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n 2x2 Fibonacci Transfer-Matrix Q = [[1, 1], [1, 0]] Power & Cassini Determinant Law:
  - Exact matrix power theorem: Q^{n+1} = [[F_{n+2}, F_{n+1}], [F_{n+1}, F_n]]  ∀ n ∈ N!
  - Exact determinant multiplicativity: det(Q^{n+1}) = (-1)^{n+1}  ∀ n ∈ N!
  - Exact Cassini identity as 2-line determinant corollary:
      F_{n+2} * F_n - F_{n+1}^2 = (-1)^{n+1}  ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteFibonacciQMatrixPowerCassiniAllNBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

def mQ : M2 := ⟨1, 1, 1, 0⟩
def mId : M2 := ⟨1, 0, 0, 1⟩
def mDet (X : M2) : Int := X.a * X.d - X.b * X.c
def mMul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def qPow : Nat → M2
  | 0 => mId
  | n + 1 => mMul (qPow n) mQ

/-- Theorem 1: Universal transfer-matrix power law Q^{n+1} = [[F_{n+2}, F_{n+1}], [F_{n+1}, F_n]] ∀ n ∈ N! -/
theorem fibonacci_q_matrix_power_all_n (n : Nat) :
    qPow (n + 1) = ⟨fib (n + 2), fib (n + 1), fib (n + 1), fib n⟩ := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hp : qPow (m + 2) = mMul (qPow (m + 1)) mQ := rfl
    have h1 : m + 1 + 1 = m + 2 := by omega
    have h2 : m + 1 + 2 = m + 3 := by omega
    have hf3 : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
    have hf2 : fib (m + 2) = fib (m + 1) + fib m := rfl
    rw [h1, h2, hp, ih]
    simp only [mMul, mQ, hf3, hf2]
    congr 1 <;> grind

/-- Theorem 2: Universal determinant law det(Q^n) = (-1)^n ∀ n ∈ N! -/
theorem fibonacci_q_matrix_det_all_n (n : Nat) :
    mDet (qPow n) = altSign n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hp : qPow (m + 1) = mMul (qPow m) mQ := rfl
    have hd : ∀ X Y : M2, mDet (mMul X Y) = mDet X * mDet Y := by
      intro X Y; cases X; cases Y; simp only [mDet, mMul]; grind
    have hs : altSign (m + 1) = -altSign m := rfl
    rw [hp, hd, ih, hs]
    simp only [mDet, mQ]; grind

/-- Theorem 3: Universal Cassini identity F_{n+2} F_n - F_{n+1}^2 = (-1)^{n+1} ∀ n ∈ N! -/
theorem cassini_identity_from_q_matrix_all_n (n : Nat) :
    fib (n + 2) * fib n - fib (n + 1) * fib (n + 1) = altSign (n + 1) := by
  have h1 := fibonacci_q_matrix_det_all_n (n + 1)
  rw [fibonacci_q_matrix_power_all_n n] at h1
  simpa only [mDet] using h1

end D4DiscreteDiscreteDiscreteFibonacciQMatrixPowerCassiniAllNBridge
