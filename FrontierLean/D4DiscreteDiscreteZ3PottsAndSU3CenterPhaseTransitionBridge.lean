/-
  D4DiscreteDiscreteZ3PottsAndSU3CenterPhaseTransitionBridge.lean
  Constructive Flagship Bridge #339 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 1D q-State Potts / SU(3) Z_3 Polyakov-Loop Center Transfer Matrix Bridge:
  With transfer matrix T_{ij} = a if i = j else b (on q states; q = 3 for SU(3) Z_3 center!):
  - Exact inductive ALL-N transfer-matrix power (d_n, o_n) satisfying:
      d_n + (q - 1) o_n = (a + (q - 1) b)^n   and   d_n - o_n = (a - b)^n   ∀ n ∈ N,
  - Exact partition function Z_n = q d_n = (a + (q - 1) b)^n + (q - 1) (a - b)^n ∀ n ∈ N,
  - Exact SU(3) Z_3 center specialization Z_n(q=3) = (a + 2 b)^n + 2 (a - b)^n & strict mass gap!
-/

namespace D4DiscreteDiscreteZ3PottsAndSU3CenterPhaseTransitionBridge

def pottsStep (q a b : Int) (p : Int × Int) : Int × Int :=
  (a * p.1 + (q - 1) * b * p.2, b * p.1 + (a + (q - 2) * b) * p.2)

def pottsPow (q a b : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => pottsStep q a b (pottsPow q a b n)

/-- Theorem 1: Exact inductive ALL-N Potts transfer-matrix spectral diagonalization
    d_n + (q - 1) o_n = (a + (q - 1) b)^n and d_n - o_n = (a - b)^n for EVERY n ∈ N! -/
theorem potts_1d_transfer_matrix_all_n (q a b : Int) (n : Nat) :
    let p := pottsPow q a b n
    p.1 + (q - 1) * p.2 = (a + (q - 1) * b) ^ n ∧
    p.1 - p.2 = (a - b) ^ n := by
  induction n with
  | zero =>
    simp only [pottsPow, Int.pow_zero]; grind
  | succ k ih =>
    simp only [pottsPow, pottsStep]
    have ⟨ih1, ih2⟩ := ih
    have hp1 : (a + (q - 1) * b) ^ (k + 1) = (a + (q - 1) * b) ^ k * (a + (q - 1) * b) := Int.pow_succ _ k
    have hp2 : (a - b) ^ (k + 1) = (a - b) ^ k * (a - b) := Int.pow_succ _ k
    rw [hp1, hp2, ← ih1, ← ih2]
    grind

/-- Theorem 2: Exact 1D q-state Potts partition function formula
    q * d_n = (a + (q - 1) b)^n + (q - 1) (a - b)^n for EVERY n ∈ N! -/
theorem potts_1d_partition_function_exact (q a b : Int) (n : Nat) :
    q * (pottsPow q a b n).1 = (a + (q - 1) * b) ^ n + (q - 1) * (a - b) ^ n := by
  have ⟨h1, h2⟩ := potts_1d_transfer_matrix_all_n q a b n
  grind

/-- Theorem 3: Exact SU(3) Z_3 center Polyakov-loop model (q = 3):
    3 * d_n = (a + 2 b)^n + 2 (a - b)^n for EVERY n ∈ N! -/
theorem su3_z3_potts_partition_function_all_n (a b : Int) (n : Nat) :
    3 * (pottsPow 3 a b n).1 = (a + 2 * b) ^ n + 2 * (a - b) ^ n := by
  have h := potts_1d_partition_function_exact 3 a b n
  grind

/-- Theorem 4: Exact strict Perron-Frobenius mass gap a - b < a + (q - 1) b for ALL q ≥ 2, b > 0! -/
theorem potts_strict_transfer_mass_gap (q a b : Int) (hq : 2 ≤ q) (hb : 0 < b) :
    a - b < a + (q - 1) * b := by
  have hq1 : 1 ≤ q - 1 := by omega
  have hm : b ≤ (q - 1) * b := by
    have h1 : 0 ≤ (q - 2) * b := Int.mul_nonneg (by omega) (by omega)
    have h2 : (q - 1) * b = b + (q - 2) * b := by grind
    omega
  omega

end D4DiscreteDiscreteZ3PottsAndSU3CenterPhaseTransitionBridge
