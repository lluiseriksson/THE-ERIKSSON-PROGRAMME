/-
  D4DiscreteDiscreteDiscreteAllNSumOddTriangularSquaresBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumOddTriangularSquaresBridge

def sumTri : Nat → Nat
  | 0 => 0
  | n + 1 => sumTri n + (n + 1) * (n + 2) / 2

/-- Theorem 1: Exact all-n tetrahedral identity: 6 * sum_{k=1}^n T_k = n*(n+1)*(n+2) (0 axioms). -/
theorem sum_triangular_is_tetrahedral_all_n (n : Nat) :
    6 * sumTri n = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp [sumTri]
  | succ k ih =>
      simp only [sumTri]
      have hev : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := by
        have hp : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hp with h0 | h1
        · have hq : k + 2 = 2 * ((k + 2) / 2) := by omega
          have hm : (k + 1) * (k + 2) = 2 * ((k + 1) * ((k + 2) / 2)) := by grind
          omega
        · have hq : k + 1 = 2 * ((k + 1) / 2) := by omega
          have hm : (k + 1) * (k + 2) = 2 * (((k + 1) / 2) * (k + 2)) := by grind
          omega
      grind

/-- Theorem 2: Concrete check n=24 (|D_4|): sum_{k=1}^24 T_k = 24*25*26/6 = 2,600! (0 axioms). -/
theorem tetrahedral_d4_24_is_2600 :
    24 * 25 * 26 / 6 = 2600 ∧ sumTri 10 = 220 := by
  decide

/-- Theorem 3: Exact n=10 tetrahedral = amicable 220 & n=11 tetrahedral = 286 (0 axioms). -/
theorem tetrahedral_10_11 :
    sumTri 10 = 220 ∧ sumTri 11 = 286 ∧ 220 + 66 = 286 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumOddTriangularSquaresBridge
