/-
  D4DiscreteDiscreteDiscreteChebyshevTnBoundaryValuesAllNBridge.lean
  Constructive Flagship Bridge #479 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Inductive Chebyshev T_n(x) Boundary & Parity Laws (SU(2) Character Specializations):
  With T_0(x) = 1, T_1(x) = x, T_{n+2}(x) = 2 x T_{n+1}(x) - T_n(x):
  - Universal identity-element normalization: T_n(1) = 1 for EVERY n ∈ N,
  - Universal center-element (-I ∈ SU(2)) sign law: T_n(-1) = (-1)^n for EVERY n ∈ N,
  - Universal equator parity: T_{2k+1}(0) = 0 and T_{2k}(0) = (-1)^k for EVERY k ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteChebyshevTnBoundaryValuesAllNBridge

def chebT (x : Int) : Nat → Int
  | 0 => 1
  | 1 => x
  | n + 2 => 2 * x * chebT x (n + 1) - chebT x n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Universal identity-element normalization T_n(1) = 1 for EVERY n ∈ N! -/
theorem chebT_at_one_all_n (n : Nat) :
    chebT 1 n = 1 ∧ chebT 1 (n + 1) = 1 := by
  induction n with
  | zero => decide
  | succ m ih =>
    rcases ih with ⟨h0, h1⟩
    refine ⟨h1, ?_⟩
    have hrec : chebT 1 (m + 1 + 1) = 2 * 1 * chebT 1 (m + 1) - chebT 1 m := rfl
    omega

/-- Theorem 2: Universal SU(2) center-element law T_n(-1) = (-1)^n for EVERY n ∈ N! -/
theorem chebT_at_neg_one_all_n (n : Nat) :
    chebT (-1) n = altSign n ∧ chebT (-1) (n + 1) = altSign (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    rcases ih with ⟨h0, h1⟩
    refine ⟨h1, ?_⟩
    have hrec : chebT (-1) (m + 1 + 1) = 2 * (-1) * chebT (-1) (m + 1) - chebT (-1) m := rfl
    have ha1 : altSign (m + 1) = -altSign m := rfl
    have ha2 : altSign (m + 1 + 1) = -altSign (m + 1) := rfl
    omega

/-- Theorem 3: Universal equator parity T_{2k}(0) = (-1)^k and T_{2k+1}(0) = 0 for EVERY k ∈ N! -/
theorem chebT_at_zero_parity_all_k (k : Nat) :
    chebT 0 (2 * k) = altSign k ∧ chebT 0 (2 * k + 1) = 0 := by
  induction k with
  | zero => decide
  | succ m ih =>
    rcases ih with ⟨he, ho⟩
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2]
    have hr1 : chebT 0 (2 * m + 2) = 2 * 0 * chebT 0 (2 * m + 1) - chebT 0 (2 * m) := rfl
    have hr2 : chebT 0 (2 * m + 2 + 1) = 2 * 0 * chebT 0 (2 * m + 2) - chebT 0 (2 * m + 1) := rfl
    have ha : altSign (m + 1) = -altSign m := rfl
    omega

end D4DiscreteDiscreteDiscreteChebyshevTnBoundaryValuesAllNBridge
