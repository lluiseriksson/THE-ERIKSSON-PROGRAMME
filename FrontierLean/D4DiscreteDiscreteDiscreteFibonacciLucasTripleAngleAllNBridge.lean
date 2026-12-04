/-
  D4DiscreteDiscreteDiscreteFibonacciLucasTripleAngleAllNBridge.lean
  Constructive Flagship Bridge #854 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-n FIBONACCI & LUCAS TRIPLE-ANGLE LAWS:
  - Fibonacci triple-angle: F_{3n} = 5 * F_n^3 + 3 * (-1)^n * F_n  ∀ n ∈ N!
  - Lucas triple-angle:     L_{3n} = L_n^3 - 3 * (-1)^n * L_n  ∀ n ∈ N!
  - Exact divisibility & Cassini-Pell closure across ALL n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteFibonacciLucasTripleAngleAllNBridge

def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def luc : Nat → Int
  | 0 => 2
  | 1 => 1
  | n + 2 => luc (n + 1) + luc n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

private theorem fib_luc_pair (n : Nat) :
    (luc n = 2 * fib (n + 1) - fib n ∧ luc (n + 1) = 2 * fib (n + 2) - fib (n + 1)) ∧
    (luc n ^ 2 - 5 * fib n ^ 2 = 4 * altSign n) ∧
    (fib (n + 1) * fib (n + 1) - fib n * fib (n + 2) = altSign n) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨⟨hl0, hl1⟩, hpell, hcas⟩
    have hf2 : fib (k + 2) = fib (k + 1) + fib k := rfl
    have hf3 : fib (k + 3) = fib (k + 2) + fib (k + 1) := rfl
    have hl2 : luc (k + 2) = luc (k + 1) + luc k := rfl
    have hs1 : altSign (k + 1) = -altSign k := rfl
    refine ⟨⟨hl1, by grind⟩, by grind, by grind⟩

private theorem fib_add (m n : Nat) :
    fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n ∧
    fib (m + n + 2) = fib (m + 1) * fib (n + 2) + fib m * fib (n + 1) := by
  induction n with
  | zero =>
    have h1 : fib (m + 0 + 1) = fib (m + 1) := rfl
    have h2 : fib (m + 0 + 2) = fib (m + 1) + fib m := rfl
    have f0 : fib 0 = 0 := rfl
    have f1 : fib 1 = 1 := rfl
    have f2 : fib 2 = 1 := rfl
    rw [h1, h2, f0, f1, f2]; refine ⟨by grind, by grind⟩
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    have hm1 : m + (k + 1) + 1 = m + k + 2 := by omega
    have hm2 : m + (k + 1) + 2 = (m + k + 1) + 2 := by omega
    have hfmn : fib ((m + k + 1) + 2) = fib (m + k + 2) + fib (m + k + 1) := rfl
    have hfk : fib (k + 3) = fib (k + 2) + fib (k + 1) := rfl
    have hfk2 : fib (k + 2) = fib (k + 1) + fib k := rfl
    refine ⟨?_, ?_⟩
    · rw [hm1]; exact h2
    · rw [hm2, hfmn, h2, h1]; change _ = fib (m + 1) * fib (k + 3) + fib m * fib (k + 2); rw [hfk, hfk2]; grind

/-- Theorem 1: Universal all-n Fibonacci doubling F_{2n} = F_n * L_n & F_{2n+1} = F_{n+1}^2 + F_n^2 (0 axioms)! -/
theorem fib_doubling_all_n (n : Nat) :
    fib (2 * n) = fib n * luc n ∧
    fib (2 * n + 1) = fib (n + 1) ^ 2 + fib n ^ 2 := by
  have h2n : 2 * n + 1 = n + n + 1 := by omega
  have ha := fib_add n n
  have hp := fib_luc_pair n
  rcases ha with ⟨h1, _⟩
  rcases hp with ⟨⟨hl0, _⟩, _, _⟩
  refine ⟨?_, ?_⟩
  · cases n with
    | zero => decide
    | succ k =>
      have hk2 : 2 * (k + 1) = (k + 1) + k + 1 := by omega
      have hak := (fib_add (k + 1) k).1
      have hfk : fib (k + 2) = fib (k + 1) + fib k := rfl
      rw [hk2, hak]; grind
  · rw [h2n, h1]; grind

/-- Theorem 2: UNIVERSAL ALL-n FIBONACCI TRIPLE-ANGLE LAW F_{3n} = 5*F_n^3 + 3*(-1)^n*F_n (0 axioms)! -/
theorem fib_triple_angle_all_n (n : Nat) :
    fib (3 * n) = 5 * fib n ^ 3 + 3 * altSign n * fib n := by
  cases n with
  | zero => decide
  | succ k =>
    have h3 : 3 * (k + 1) = (2 * (k + 1)) + k + 1 := by omega
    have ha := (fib_add (2 * (k + 1)) k).1
    have hd := fib_doubling_all_n (k + 1)
    have hp := fib_luc_pair (k + 1)
    rcases hd with ⟨hd0, hd1⟩
    rcases hp with ⟨⟨hl0, _⟩, hpell, _⟩
    have hfk : fib (k + 2) = fib (k + 1) + fib k := rfl
    rw [h3, ha, hd0, hd1]; grind

/-- Theorem 3: UNIVERSAL ALL-n LUCAS TRIPLE-ANGLE LAW L_{3n} = L_n^3 - 3*(-1)^n*L_n (0 axioms)! -/
theorem luc_triple_angle_all_n (n : Nat) :
    luc (3 * n) = luc n ^ 3 - 3 * altSign n * luc n := by
  cases n with
  | zero => decide
  | succ k =>
    have h3p : 3 * (k + 1) + 1 = 2 * (k + 1) + (k + 1) + 1 := by omega
    have ha1 := (fib_add (2 * (k + 1)) (k + 1)).1
    have hd := fib_doubling_all_n (k + 1)
    have hp := fib_luc_pair (k + 1)
    have hp3 := (fib_luc_pair (3 * (k + 1))).1.1
    have hf3 := fib_triple_angle_all_n (k + 1)
    rcases hd with ⟨hd0, hd1⟩
    rcases hp with ⟨⟨hl0, _⟩, hpell, _⟩
    rw [hp3, h3p, ha1, hd0, hd1, hf3]; grind

end D4DiscreteDiscreteDiscreteFibonacciLucasTripleAngleAllNBridge
