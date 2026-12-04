/-
  D4DiscreteDiscreteDiscreteLucasAndFibonacciDoublingLawsAllNBridge.lean
  Constructive Flagship Bridge #782 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Lucas & Fibonacci Exact Doubling Laws (Constructive Induction):
  - Universal companion identity: L_n + F_n = 2 * F_{n+1} and L_n + 5 * F_n = 2 * L_{n+1}  ∀ n ∈ N!
  - Universal Fibonacci doubling: F_{2n} = F_n * L_n  ∀ n ∈ N!
  - Universal Lucas doubling:     L_{2n} = L_n^2 - 2 * (-1)^n  ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteLucasAndFibonacciDoublingLawsAllNBridge

def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def lucas : Nat → Int
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Universal companion linear laws L_n + F_n = 2 F_{n+1} & L_n + 5 F_n = 2 L_{n+1} ∀ n ∈ N! -/
theorem lucas_fib_half_step_companions_all_n (n : Nat) :
    (lucas n + fib n = 2 * fib (n + 1) ∧ lucas (n + 1) + fib (n + 1) = 2 * fib (n + 2)) ∧
    (lucas n + 5 * fib n = 2 * lucas (n + 1) ∧ lucas (n + 1) + 5 * fib (n + 1) = 2 * lucas (n + 2)) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hf : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
    have hl : lucas (m + 3) = lucas (m + 2) + lucas (m + 1) := rfl
    have h3 : m + 1 + 2 = m + 3 := by omega
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [h3, h2, hf, hl]; grind

private theorem lucas_cassini_all_n (n : Nat) :
    lucas (n + 1) * lucas (n + 1) - lucas n * lucas (n + 2) = -5 * altSign n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h2 : m + 1 + 1 = m + 2 := by omega
    have h3 : m + 1 + 2 = m + 3 := by omega
    have hl3 : lucas (m + 3) = lucas (m + 2) + lucas (m + 1) := rfl
    have hl2 : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
    have hs : altSign (m + 1) = -altSign m := rfl
    rw [h3, h2, hl3, hs]; grind

/-- Theorem 2: UNIVERSAL COUPLED DOUBLING F_{2n} = F_n L_n, L_{2n} = L_n^2 - 2(-1)^n & F_{2n+1} = F_{n+1}^2 + F_n^2! -/
theorem fib_and_lucas_simultaneous_doubling_all_n (n : Nat) :
    fib (2 * n) = fib n * lucas n ∧
    fib (2 * n + 1) = fib (n + 1) * fib (n + 1) + fib n * fib n ∧
    lucas (2 * n) = lucas n * lucas n - 2 * altSign n ∧
    lucas (2 * n + 1) = lucas (n + 1) * lucas n - altSign n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h0 : 2 * (m + 1) = 2 * m + 2 := by omega
    have h1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have hf2 : fib (2 * m + 2) = fib (2 * m + 1) + fib (2 * m) := rfl
    have hf3 : fib (2 * m + 3) = fib (2 * m + 2) + fib (2 * m + 1) := rfl
    have hl2 : lucas (2 * m + 2) = lucas (2 * m + 1) + lucas (2 * m) := rfl
    have hl3 : lucas (2 * m + 3) = lucas (2 * m + 2) + lucas (2 * m + 1) := rfl
    have hfm : fib (m + 2) = fib (m + 1) + fib m := rfl
    have hlm : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
    have hs : altSign (m + 1) = -altSign m := rfl
    have hm2 : m + 1 + 1 = m + 2 := by omega
    have hc := lucas_fib_half_step_companions_all_n m
    have hlc := lucas_cassini_all_n m
    rw [h1, h0, hf3, hf2, hl3, hl2, hm2, hfm, hlm, hs]
    rw [hlm] at hlc
    grind

/-- Theorem 3: Universal Q(√5) doubling norm identity L_{2n}^2 - 5 F_{2n}^2 = 4 ∀ n ∈ N! -/
theorem lucas_fib_even_norm_eq_four_all_n (n : Nat) :
    lucas (2 * n) * lucas (2 * n) - 5 * fib (2 * n) * fib (2 * n) = 4 := by
  have hsq : ∀ k : Nat, altSign k * altSign k = 1 := by
    intro k; induction k with | zero => decide | succ r ihr => simp only [altSign]; grind
  have hnorm : ∀ k : Nat, lucas k * lucas k - 5 * fib k * fib k = 4 * altSign k ∧
                          lucas (k + 1) * lucas (k + 1) - 5 * fib (k + 1) * fib (k + 1) = 4 * altSign (k + 1) ∧
                          lucas k * lucas (k + 1) - 5 * fib k * fib (k + 1) = 2 * altSign k := by
    intro k; induction k with
    | zero => decide
    | succ r ihr =>
      have hf : fib (r + 2) = fib (r + 1) + fib r := rfl
      have hl : lucas (r + 2) = lucas (r + 1) + lucas r := rfl
      have hs1 : altSign (r + 1) = -altSign r := rfl
      have hs2 : altSign (r + 2) = -altSign (r + 1) := rfl
      have h2 : r + 1 + 1 = r + 2 := by omega
      rw [h2, hf, hl, hs2, hs1]; rw [hs1] at ihr; grind
  have hd := fib_and_lucas_simultaneous_doubling_all_n n
  have hn := (hnorm n).1
  have hs := hsq n
  grind

end D4DiscreteDiscreteDiscreteLucasAndFibonacciDoublingLawsAllNBridge
