/-
  D4DiscreteAsymptoticFreedomTwoLoopBetaFunctionBridge.lean
  Constructive Flagship Bridge #246 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 1-loop & 2-loop Yang-Mills & QCD β-function theorems (Gross-Wilczek-Politzer 1973,
  Caswell 1974, Jones 1974, Banks-Zaks 1982):
  - Pure SU(N) Yang-Mills: 3 b_0 = 11 N > 0, 3 b_1 = 34 N^2 > 0 for ALL N >= 2,
  - Exact N-independent 2-loop/1-loop universal ratio b_1 / b_0^2 = 102 / 121 < 1 for ALL N!
  - Exact SU(N) QCD asymptotic freedom threshold: 11 N - 2 N_f > 0 <==> 2 N_f < 11 N
    (for SU(3): N_f <= 16 exact!),
  - Exact SU(3) Banks-Zaks 2-loop conformal window bracket: b_0(3, N_f) > 0 AND b_1(3, N_f) < 0
    IF AND ONLY IF 9 <= N_f <= 16!
-/

namespace D4DiscreteAsymptoticFreedomTwoLoopBetaFunctionBridge

/-- Cleared 1-loop pure-gauge coefficient 3 * b_0(N) = 11 * N. -/
def beta0Pure3 (N : Int) : Int := 11 * N

/-- Cleared 2-loop pure-gauge coefficient 3 * b_1(N) = 34 * N^2. -/
def beta1Pure3 (N : Int) : Int := 34 * (N * N)

/-- Theorem 1: Exact N-independent universal 2-loop/1-loop pure Yang-Mills ratio
    b_1 / b_0^2 = 102 / 121 < 1 identically for ALL ranks N : Int! -/
theorem pure_ym_universal_two_loop_ratio (N : Int) (hN : 2 ≤ N) :
    (0 < beta0Pure3 N) ∧
    (0 < beta1Pure3 N) ∧
    (121 * (3 * beta1Pure3 N) = 102 * (beta0Pure3 N * beta0Pure3 N)) ∧
    (102 < 121) := by
  have hsq : 4 ≤ N * N := by
    have h1 : 0 ≤ (N - 2) * (N + 2) := Int.mul_nonneg (by omega) (by omega)
    simp only [Int.mul_add, Int.sub_mul] at h1
    rw [Int.mul_comm 2 N] at h1
    omega
  have h11 : (11 * N) * (11 * N) = 121 * (N * N) := by
    rw [Int.mul_assoc 11 N (11 * N), Int.mul_left_comm N 11 N, ← Int.mul_assoc 11 11]; rfl
  simp only [beta0Pure3, beta1Pure3]
  rw [h11]
  exact ⟨by omega, by omega, by omega, by decide⟩

/-- Cleared 1-loop QCD coefficient 3 * b_0(N, N_f) = 11 * N - 2 * N_f. -/
def beta0QCD3 (N Nf : Int) : Int := 11 * N - 2 * Nf

/-- Theorem 2: Exact Gross-Wilczek-Politzer (1973) asymptotic freedom threshold for ALL SU(N):
    b_0(N, N_f) > 0  <==>  2 * N_f < 11 * N  (for SU(3): N_f <= 16)! -/
theorem qcd_asymptotic_freedom_threshold_iff (N Nf : Int) :
    (0 < beta0QCD3 N Nf ↔ 2 * Nf < 11 * N) ∧
    (0 < beta0QCD3 3 Nf ↔ Nf ≤ 16) := by
  simp only [beta0QCD3]
  exact ⟨⟨by intro h; omega, by intro h; omega⟩,
         ⟨by intro h; omega, by intro h; omega⟩⟩

/-- Cleared 2-loop SU(3) QCD coefficient 3 * b_1(3, N_f) = 306 - 38 * N_f
    (since b_1 = 34/3 * 3^2 - (10/3 * 3 + 2 * (4/3)) * N_f = 102 - (38/3) * N_f). -/
def beta1SU3x3 (Nf : Int) : Int := 306 - 38 * Nf

/-- Theorem 3: Exact SU(3) Caswell-Banks-Zaks conformal window bracket:
    b_0(3, N_f) > 0 AND b_1(3, N_f) < 0  <==>  9 <= N_f <= 16! -/
theorem su3_banks_zaks_conformal_window_iff (Nf : Int) :
    (0 < beta0QCD3 3 Nf ∧ beta1SU3x3 Nf < 0) ↔ (9 ≤ Nf ∧ Nf ≤ 16) := by
  simp only [beta0QCD3, beta1SU3x3]
  constructor
  · intro ⟨h0, h1⟩; exact ⟨by omega, by omega⟩
  · intro ⟨hlo, hhi⟩; exact ⟨by omega, by omega⟩

/-- Theorem 4: Exact 2-loop SU(N) pure-gauge strict quadratic growth b_1(N+1) > b_1(N)
    with exact positive increment 34 * (2 N + 1) > 0 for ALL N >= 2! -/
theorem pure_ym_beta1_strictly_increasing (N : Int) (hN : 2 ≤ N) :
    (beta1Pure3 (N + 1) - beta1Pure3 N = 34 * (2 * N + 1)) ∧
    (beta1Pure3 N < beta1Pure3 (N + 1)) := by
  simp only [beta1Pure3, Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_one]
  exact ⟨by omega, by omega⟩

end D4DiscreteAsymptoticFreedomTwoLoopBetaFunctionBridge
