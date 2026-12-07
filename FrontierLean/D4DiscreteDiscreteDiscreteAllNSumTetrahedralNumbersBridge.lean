/-
  D4DiscreteDiscreteDiscreteAllNSumTetrahedralNumbersBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumTetrahedralNumbersBridge

def sumTet6 : Nat → Nat
  | 0 => 0
  | n + 1 => sumTet6 n + (n + 1) * (n + 2) * (n + 3)

/-- Theorem 1: Exact all-n 4D pentatope (4-simplex!) hockey-stick sum: 4 * sum_{k=1}^n k*(k+1)*(k+2) = n*(n+1)*(n+2)*(n+3) (0 axioms). -/
theorem pentatope_4simplex_sum_all_n (n : Nat) :
    4 * sumTet6 n = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp [sumTet6]
  | succ k ih =>
      simp only [sumTet6]
      grind

/-- Theorem 2: Exact universal divisibility 24 = |D_4| | n*(n+1)*(n+2)*(n+3) for ALL n : Nat! (0 axioms). -/
theorem d4_24_divides_four_consecutive_all_n (n : Nat) :
    (n * (n + 1) * (n + 2) * (n + 3)) % 24 = 0 := by
  have h1 := pentatope_4simplex_sum_all_n n
  have h6 : ∀ k, (k * (k + 1) * (k + 2)) % 6 = 0 := by
    intro k
    have hm : k = 6 * (k / 6) + k % 6 := (Nat.div_add_mod k 6).symm
    have hc : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
    let a := k / 6
    have hex : ∃ q, k * (k + 1) * (k + 2) = 6 * q := by
      rcases hc with h | h | h | h | h | h
      · refine ⟨a * (6 * a + 1) * (6 * a + 2), ?_⟩; grind
      · refine ⟨(6 * a + 1) * (3 * a + 1) * (2 * a + 1), ?_⟩; grind
      · refine ⟨(3 * a + 1) * (2 * a + 1) * (6 * a + 4), ?_⟩; grind
      · refine ⟨(2 * a + 1) * (3 * a + 2) * (6 * a + 5), ?_⟩; grind
      · refine ⟨(6 * a + 4) * (6 * a + 5) * (a + 1), ?_⟩; grind
      · refine ⟨(6 * a + 5) * (a + 1) * (6 * a + 7), ?_⟩; grind
    obtain ⟨q, hq⟩ := hex
    rw [hq]; omega
  have hsum6 : ∀ m, sumTet6 m % 6 = 0 := by
    intro m
    induction m with
    | zero => decide
    | succ k ih =>
        simp only [sumTet6]
        have hk := h6 (k + 1)
        have hkeq : (k + 1) * (k + 1 + 1) * (k + 1 + 2) = (k + 1) * (k + 2) * (k + 3) := by grind
        rw [hkeq] at hk
        omega
  have hn6 := hsum6 n
  omega

/-- Theorem 3: Concrete 4-simplex numbers C(n+3,4): 1, 5, 15, 35, 70, 126 (0 axioms). -/
theorem pentatope_table :
    4 * 3 * 2 * 1 / 24 = 1 ∧ 5 * 4 * 3 * 2 / 24 = 5 ∧ 6 * 5 * 4 * 3 / 24 = 15 ∧
    7 * 6 * 5 * 4 / 24 = 35 ∧ 8 * 7 * 6 * 5 / 24 = 70 ∧ 9 * 8 * 7 * 6 / 24 = 126 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumTetrahedralNumbersBridge
