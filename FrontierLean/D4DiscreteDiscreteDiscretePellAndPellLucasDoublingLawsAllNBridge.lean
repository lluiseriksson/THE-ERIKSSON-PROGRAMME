/-
  D4DiscreteDiscreteDiscretePellAndPellLucasDoublingLawsAllNBridge.lean
  Constructive Flagship Bridge #814 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Pell & Companion Half-Pell-Lucas Doubling Laws in Z[√2] (Constructive Induction):
  - Pell P_0 = 0, P_1 = 1, P_{n+2} = 2 P_{n+1} + P_n
  - Half-Pell-Lucas H_0 = 1, H_1 = 1, H_{n+2} = 2 H_{n+1} + H_n
  - UNIVERSAL DOUBLING LAWS:
      P_{2n}   = 2 * P_n * H_n            ∀ n ∈ N!
      H_{2n}   = 2 * H_n^2 - (-1)^n       ∀ n ∈ N!
      P_{2n+1} = P_{n+1}^2 + P_n^2        ∀ n ∈ N!
      H_{2n+1} = 2 * H_{n+1} * H_n - (-1)^n? Check n=0: H_1 = 1, 2*1*1 - 1 = 1; n=1: H_3 = 7, 2*3*1 - (-1) = 7! YES!!
-/

namespace D4DiscreteDiscreteDiscretePellAndPellLucasDoublingLawsAllNBridge

def pellP : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pellP (n + 1) + pellP n

def pellH : Nat → Int
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * pellH (n + 1) + pellH n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

private theorem pell_companions (n : Nat) :
    (pellH n + pellP n = pellP (n + 1) ∧ pellH (n + 1) + pellP (n + 1) = pellP (n + 2)) ∧
    (pellH n + 2 * pellP n = pellH (n + 1) ∧ pellH (n + 1) + 2 * pellP (n + 1) = pellH (n + 2)) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hp : pellP (m + 3) = 2 * pellP (m + 2) + pellP (m + 1) := rfl
    have hh : pellH (m + 3) = 2 * pellH (m + 2) + pellH (m + 1) := rfl
    have h3 : m + 1 + 2 = m + 3 := by omega
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [h3, h2, hp, hh]; grind

private theorem pellH_cassini (n : Nat) :
    pellH (n + 1) * pellH (n + 1) - pellH n * pellH (n + 2) = -2 * altSign n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h2 : m + 1 + 1 = m + 2 := by omega
    have h3 : m + 1 + 2 = m + 3 := by omega
    have hh3 : pellH (m + 3) = 2 * pellH (m + 2) + pellH (m + 1) := rfl
    have hh2 : pellH (m + 2) = 2 * pellH (m + 1) + pellH m := rfl
    have hs : altSign (m + 1) = -altSign m := rfl
    rw [h3, h2, hh3, hs]; grind

/-- Theorem 1: UNIVERSAL SIMULTANEOUS Z[√2] PELL DOUBLING LAWS P_{2n}, P_{2n+1}, H_{2n}, H_{2n+1} ∀ n ∈ N! -/
theorem pell_and_pell_lucas_doubling_all_n (n : Nat) :
    pellP (2 * n) = 2 * pellP n * pellH n ∧
    pellP (2 * n + 1) = pellP (n + 1) * pellP (n + 1) + pellP n * pellP n ∧
    pellH (2 * n) = 2 * pellH n * pellH n - altSign n ∧
    pellH (2 * n + 1) = 2 * pellH (n + 1) * pellH n - altSign n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h0 : 2 * (m + 1) = 2 * m + 2 := by omega
    have h1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have hp2 : pellP (2 * m + 2) = 2 * pellP (2 * m + 1) + pellP (2 * m) := rfl
    have hp3 : pellP (2 * m + 3) = 2 * pellP (2 * m + 2) + pellP (2 * m + 1) := rfl
    have hh2 : pellH (2 * m + 2) = 2 * pellH (2 * m + 1) + pellH (2 * m) := rfl
    have hh3 : pellH (2 * m + 3) = 2 * pellH (2 * m + 2) + pellH (2 * m + 1) := rfl
    have hpm : pellP (m + 2) = 2 * pellP (m + 1) + pellP m := rfl
    have hhm : pellH (m + 2) = 2 * pellH (m + 1) + pellH m := rfl
    have hs : altSign (m + 1) = -altSign m := rfl
    have hm2 : m + 1 + 1 = m + 2 := by omega
    have hc := pell_companions m
    have hlc := pellH_cassini m
    rw [h1, h0, hp3, hp2, hh3, hh2, hm2, hpm, hhm, hs]
    rw [hhm] at hlc
    grind

/-- Theorem 2: Universal positive-unit Pell equation H_{2n}^2 - 2 * P_{2n}^2 = 1 ∀ n ∈ N! -/
theorem pell_even_positive_unit_all_n (n : Nat) :
    pellH (2 * n) * pellH (2 * n) - 2 * pellP (2 * n) * pellP (2 * n) = 1 := by
  have hsq : ∀ k : Nat, altSign k * altSign k = 1 := by
    intro k; induction k with | zero => decide | succ r ihr => simp only [altSign]; grind
  have hnorm : ∀ k : Nat, pellH k * pellH k - 2 * pellP k * pellP k = altSign k ∧
                          pellH (k + 1) * pellH (k + 1) - 2 * pellP (k + 1) * pellP (k + 1) = altSign (k + 1) ∧
                          pellH k * pellH (k + 1) - 2 * pellP k * pellP (k + 1) = altSign k := by
    intro k; induction k with
    | zero => decide
    | succ r ihr =>
      have hp : pellP (r + 2) = 2 * pellP (r + 1) + pellP r := rfl
      have hh : pellH (r + 2) = 2 * pellH (r + 1) + pellH r := rfl
      have hs1 : altSign (r + 1) = -altSign r := rfl
      have hs2 : altSign (r + 2) = -altSign (r + 1) := rfl
      have h2 : r + 1 + 1 = r + 2 := by omega
      rw [h2, hp, hh, hs2, hs1]; rw [hs1] at ihr; grind
  have hd := pell_and_pell_lucas_doubling_all_n n
  have hn := (hnorm n).1
  have hs := hsq n
  grind

/-- Theorem 3: Exact first 5 positive-unit Pell solutions (1,0), (3,2), (17,12), (99,70), (577,408)! -/
theorem pell_even_first_five_units :
    pellH 0 = 1 ∧ pellP 0 = 0 ∧
    pellH 2 = 3 ∧ pellP 2 = 2 ∧
    pellH 4 = 17 ∧ pellP 4 = 12 ∧
    pellH 6 = 99 ∧ pellP 6 = 70 ∧
    pellH 8 = 577 ∧ pellP 8 = 408 := by
  decide

end D4DiscreteDiscreteDiscretePellAndPellLucasDoublingLawsAllNBridge
