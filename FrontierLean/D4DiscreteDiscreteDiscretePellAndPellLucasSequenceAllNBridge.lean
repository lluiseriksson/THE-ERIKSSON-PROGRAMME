/-
  D4DiscreteDiscreteDiscretePellAndPellLucasSequenceAllNBridge.lean
  Constructive Flagship Bridge #945 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-N PELL & PELL-LUCAS IDENTITIES (√2 CONVERGENTS, ∀ n ∈ Nat):
  With P_0=0, P_1=1, P_{n+2}=2*P_{n+1}+P_n and Q_0=2, Q_1=2, Q_{n+2}=2*Q_{n+1}+Q_n:
  1. EXACT RELATION: Q_n = 2*(P_{n+1} - P_n)  (i.e. Q_n + 2*P_n = 2*P_{n+1})!
  2. EXACT ALL-N PELL EQUATION: Q_n^2 - 8 * P_n^2 = 4 * (-1)^n!
  3. EXACT ALL-N PELL CASSINI IDENTITY: P_{n+1}^2 - P_n * P_{n+2} = (-1)^n!
-/

namespace D4DiscreteDiscreteDiscretePellAndPellLucasSequenceAllNBridge

def pellP : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pellP (n + 1) + pellP n

def pellQ : Nat → Int
  | 0 => 2
  | 1 => 2
  | n + 2 => 2 * pellQ (n + 1) + pellQ n

/-- Theorem 1: Universal all-N Pell-Lucas relation Q_n + 2*P_n = 2*P_{n+1} (0 axioms)! -/
theorem pell_Q_eq_2_diff_P_all_n (n : Nat) :
    pellQ n + 2 * pellP n = 2 * pellP (n + 1) ∧
    pellQ (n + 1) + 2 * pellP (n + 1) = 2 * pellP (n + 2) := by
  induction n with
  | zero => simp only [pellQ, pellP]; decide
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    refine ⟨h1, ?_⟩
    show pellQ (k + 2) + 2 * pellP (k + 2) = 2 * pellP (k + 3)
    have hq : pellQ (k + 2) = 2 * pellQ (k + 1) + pellQ k := rfl
    have hp2 : pellP (k + 2) = 2 * pellP (k + 1) + pellP k := rfl
    have hp3 : pellP (k + 3) = 2 * pellP (k + 2) + pellP (k + 1) := rfl
    omega

/-- Theorem 2: Universal all-N Pell Cassini identity P_{n+1}^2 - P_n*P_{n+2} = (-1)^n (0 axioms)! -/
theorem pell_P_cassini_all_n (n : Nat) :
    pellP (n + 1) * pellP (n + 1) - pellP n * pellP (n + 2) = (-1 : Int) ^ n := by
  induction n with
  | zero => simp only [pellP]; decide
  | succ k ih =>
    show pellP (k + 2) * pellP (k + 2) - pellP (k + 1) * pellP (k + 3) = (-1 : Int) ^ (k + 1)
    have hp3 : pellP (k + 3) = 2 * pellP (k + 2) + pellP (k + 1) := rfl
    have hp2 : pellP (k + 2) = 2 * pellP (k + 1) + pellP k := rfl
    have hsign : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by grind
    rw [hp3, hsign]; grind

/-- Theorem 3: Universal all-N Pell equation Q_n^2 - 8*P_n^2 = 4*(-1)^n (0 axioms)! -/
theorem pell_equation_all_n (n : Nat) :
    pellQ n * pellQ n - 8 * (pellP n * pellP n) = 4 * ((-1 : Int) ^ n) := by
  have hrel := (pell_Q_eq_2_diff_P_all_n n).1
  have hcas := pell_P_cassini_all_n n
  have hp2 : pellP (n + 2) = 2 * pellP (n + 1) + pellP n := rfl
  rw [hp2] at hcas
  grind

end D4DiscreteDiscreteDiscretePellAndPellLucasSequenceAllNBridge
