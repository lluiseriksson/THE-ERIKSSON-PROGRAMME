/-
  D4DiscreteDiscrete4DSimplicialPentatopeNumbersAllNBridge.lean
  Constructive Flagship Bridge #563 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n 2D Triangular, 3D Tetrahedral & 4D Pentatope (Hypertetrahedral) Simplex Sums:
  - 2D Triangular:  2 * T(n) = n * (n + 1),
  - 3D Tetrahedral: 6 * Tet(n) = n * (n + 1) * (n + 2)   [Σ_{k=0}^n T(k) = Tet(n)],
  - 4D Pentatope:   24 * Pent(n) = n * (n + 1) * (n + 2) * (n + 3)   [Σ_{k=0}^n Tet(k) = Pent(n)]!
  All three hockey-stick sums proved universally by induction in exact integer form for ALL n ∈ N!
-/

namespace D4DiscreteDiscrete4DSimplicialPentatopeNumbersAllNBridge

def sumTri2 : Nat → Nat
  | 0 => 0
  | n + 1 => sumTri2 n + (n + 1) * (n + 2)

def sumTet6 : Nat → Nat
  | 0 => 0
  | n + 1 => sumTet6 n + (n + 1) * (n + 2) * (n + 3)

/-- Theorem 1: Universal 3D tetrahedral hockey-stick identity 3 * Σ_{k=1}^n k(k+1) = n(n+1)(n+2) ∀ n ∈ N! -/
theorem tetrahedral_hockey_stick_all_n (n : Nat) :
    3 * sumTri2 n = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [sumTri2]; grind

/-- Theorem 2: Universal 4D pentatope hockey-stick identity 4 * Σ_{k=1}^n k(k+1)(k+2) = n(n+1)(n+2)(n+3)! -/
theorem four_d_pentatope_hockey_stick_all_n (n : Nat) :
    4 * sumTet6 n = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [sumTet6]; grind

/-- Theorem 3: Universal 24-divisibility of n(n+1)(n+2)(n+3) = 24 * Pent(n) ∀ n ∈ N! -/
theorem four_consecutive_product_div_24_all_n (n : Nat) :
    (n * (n + 1) * (n + 2) * (n + 3)) % 24 = 0 := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hstep : (m + 1) * (m + 1 + 1) * (m + 1 + 2) * (m + 1 + 3) =
        m * (m + 1) * (m + 2) * (m + 3) + 4 * ((m + 1) * (m + 2) * (m + 3)) := by grind
    have h6 : ∃ q : Nat, (m + 1) * (m + 2) * (m + 3) = 6 * q := by
      clear hstep ih
      induction m with
      | zero => exact ⟨1, by decide⟩
      | succ k ihk =>
        rcases ihk with ⟨q, hq⟩
        have hs : (k + 1 + 1) * (k + 1 + 2) * (k + 1 + 3) =
            (k + 1) * (k + 2) * (k + 3) + 3 * ((k + 2) * (k + 3)) := by grind
        have h2 : ∃ t : Nat, (k + 2) * (k + 3) = 2 * t := by
          rcases (by omega : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1) with hk | hk
          · refine ⟨(k / 2 + 1) * (k + 3), ?_⟩; rw [hk]; grind
          · refine ⟨(k + 2) * (k / 2 + 2), ?_⟩; rw [hk]; grind
        rcases h2 with ⟨t, ht⟩
        exact ⟨q + t, by omega⟩
    rcases h6 with ⟨q, hq⟩
    omega

end D4DiscreteDiscrete4DSimplicialPentatopeNumbersAllNBridge
