/-
  D4DiscreteDiscreteDiscreteFockLadderCommutatorFactorialAllNBridge.lean
  Constructive Flagship Bridge #596 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Harmonic-Oscillator / Free-Boson Fock-Space Ladder Algebra ([a, a†] = 1):
  Representing a state vector f : N → Z in the occupation basis |n⟩ (with unnormalized basis |n⟩_u = (a†)^n |0⟩):
    (a† f)(0) = 0, (a† f)(n+1) = f(n),
    (a f)(n)  = (n + 1) * f(n + 1),
    (N f)(n)  = n * f(n)!
  - Exact Canonical Commutation Relation (CCR): (a (a† f) - a† (a f))(n) = f(n)  ∀ f : N → Z, ∀ n ∈ N!
  - Exact Number-Operator Eigenvalue Identity: (a† (a f))(n) = n * f(n)  ∀ f, ∀ n ∈ N!
  - Exact Ladder Commutators: [N, a†] f = a† f and [N, a] f = -a f  ∀ f, ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteFockLadderCommutatorFactorialAllNBridge

def opCreate (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => f n

def opAnnih (f : Nat → Int) (n : Nat) : Int :=
  ((n + 1 : Nat) : Int) * f (n + 1)

def opNum (f : Nat → Int) (n : Nat) : Int :=
  (n : Int) * f n

/-- Theorem 1: Universal Canonical Commutation Relation [a, a†] = I on ALL Fock states f : N → Z & ALL n! -/
theorem fock_ccr_commutator_equals_identity (f : Nat → Int) (n : Nat) :
    opAnnih (opCreate f) n - opCreate (opAnnih f) n = f n := by
  cases n with
  | zero =>
    simp only [opAnnih, opCreate]; grind
  | succ m =>
    have hc : ((m + 1 + 1 : Nat) : Int) = ((m + 1 : Nat) : Int) + 1 := by omega
    simp only [opAnnih, opCreate]
    rw [hc]; grind

/-- Theorem 2: Universal number operator factorization a† a = N on ALL Fock states f & ALL n! -/
theorem fock_number_operator_factorization (f : Nat → Int) (n : Nat) :
    opCreate (opAnnih f) n = opNum f n := by
  cases n with
  | zero => simp only [opCreate, opNum]; grind
  | succ m => simp only [opCreate, opAnnih, opNum]

/-- Theorem 3: Universal ladder commutators [N, a†] = +a† and [N, a] = -a on ALL states & ALL n! -/
theorem fock_number_ladder_commutators (f : Nat → Int) (n : Nat) :
    opNum (opCreate f) n - opCreate (opNum f) n = opCreate f n ∧
    opNum (opAnnih f) n - opAnnih (opNum f) n = -opAnnih f n := by
  refine ⟨?_, ?_⟩
  · cases n with
    | zero => simp only [opNum, opCreate]; grind
    | succ m =>
      have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      simp only [opNum, opCreate]; rw [hc]; grind
  · have hc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    simp only [opNum, opAnnih]; rw [hc]; grind

end D4DiscreteDiscreteDiscreteFockLadderCommutatorFactorialAllNBridge
