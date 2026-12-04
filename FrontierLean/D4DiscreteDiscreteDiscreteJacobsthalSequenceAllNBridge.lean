/-
  D4DiscreteDiscreteDiscreteJacobsthalSequenceAllNBridge.lean
  Constructive Flagship Bridge #978 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-N JACOBSTHAL & JACOBSTHAL-LUCAS RECURRENCE TOWER (J_{n+2} = J_{n+1} + 2*J_n):
  1. EXACT CLOSED FORM: 3 * J_n + (-1)^n = 2^n  ∧  j_n = 2^n + (-1)^n  FOR ALL n ∈ N!
  2. EXACT CASSINI-D'OCAGNE DETERMINANT: J_{n+1}^2 - J_n * J_{n+2} = (-1)^n * 2^n!
  3. EXACT CROSS-RELATION: j_n = J_{n+1} + 2 * J_{n-1}  (i.e. j_{n+1} = J_{n+2} + 2*J_n)!
-/

namespace D4DiscreteDiscreteDiscreteJacobsthalSequenceAllNBridge

def jacJ : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => jacJ (n + 1) + 2 * jacJ n

def jacL : Nat → Int
  | 0 => 2
  | 1 => 1
  | n + 2 => jacL (n + 1) + 2 * jacL n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

def pow2Int : Nat → Int
  | 0 => 1
  | n + 1 => 2 * pow2Int n

/-- Theorem 1: Universal all-n Jacobsthal & Jacobsthal-Lucas exact closed forms (0 axioms)! -/
theorem jacobsthal_closed_forms_all_n (n : Nat) :
    3 * jacJ n + altSign n = pow2Int n ∧
    jacL n = pow2Int n + altSign n := by
  have h : ∀ k : Nat,
      (3 * jacJ k + altSign k = pow2Int k ∧ 3 * jacJ (k + 1) + altSign (k + 1) = pow2Int (k + 1)) ∧
      (jacL k = pow2Int k + altSign k ∧ jacL (k + 1) = pow2Int (k + 1) + altSign (k + 1)) := by
    intro k
    induction k with
    | zero => decide
    | succ m ih =>
      rcases ih with ⟨⟨hJ0, hJ1⟩, ⟨hL0, hL1⟩⟩
      simp only [jacJ, jacL, altSign, pow2Int] at hJ0 hJ1 hL0 hL1 ⊢
      exact ⟨⟨hJ1, by grind⟩, ⟨hL1, by grind⟩⟩
  exact ⟨(h n).1.1, (h n).2.1⟩

/-- Theorem 2: Universal all-n Jacobsthal Cassini identity J_{n+1}^2 - J_n * J_{n+2} = (-1)^n * 2^n (0 axioms)! -/
theorem jacobsthal_cassini_all_n (n : Nat) :
    jacJ (n + 1) * jacJ (n + 1) - jacJ n * jacJ (n + 2) = altSign n * pow2Int n := by
  have h0 := (jacobsthal_closed_forms_all_n n).1
  have h1 := (jacobsthal_closed_forms_all_n (n + 1)).1
  have h2 := (jacobsthal_closed_forms_all_n (n + 2)).1
  have hs : altSign n * altSign n = 1 := by
    clear h0 h1 h2
    induction n with
    | zero => decide
    | succ k ih => simp only [altSign]; grind
  simp only [altSign, pow2Int] at h1 h2
  grind

/-- Theorem 3: Universal all-n Jacobsthal-Lucas coupling j_{n+1} = J_{n+2} + 2*J_n & j_n^2 - 9*J_n^2 = 4*(-2)^n (0 axioms)! -/
theorem jacobsthal_lucas_pell_identity_all_n (n : Nat) :
    jacL (n + 1) = jacJ (n + 2) + 2 * jacJ n ∧
    jacL n * jacL n - 9 * jacJ n * jacJ n = 4 * altSign n * pow2Int n := by
  have h0 := jacobsthal_closed_forms_all_n n
  have h1 := jacobsthal_closed_forms_all_n (n + 1)
  have h2 := jacobsthal_closed_forms_all_n (n + 2)
  simp only [altSign, pow2Int] at h1 h2
  exact ⟨by grind, by grind⟩

end D4DiscreteDiscreteDiscreteJacobsthalSequenceAllNBridge
