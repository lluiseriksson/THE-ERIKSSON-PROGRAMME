/-
  D4DiscreteDiscreteGreenFunctionHarmonicMaximumBridge.lean
  Constructive Flagship Bridge #244 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 1D Discrete Harmonic Maximum Principle & Dirichlet Boundary-Value Uniqueness:
  - Discrete Laplacian (Δf)(k) = f(k + 2) - 2 f(k + 1) + f(k) = 0 for all k < N - 1,
  - Exact constant-slope invariant f(k + 1) - f(k) = f(1) - f(0) ∀ k < N,
  - Exact affine interpolation f(k) = f(0) + k * (f(1) - f(0)) ∀ k <= N,
  - Exact Discrete Maximum & Minimum Principle:
      if f(0) <= M and f(N) <= M, then f(k) <= M for ALL k <= N!
  - Exact Dirichlet Uniqueness: if f(0) = 0 and f(N) = 0 and Δf = 0, then f(k) = 0 ∀ k <= N!
-/

namespace D4DiscreteDiscreteGreenFunctionHarmonicMaximumBridge

/-- Theorem 1: Exact constant discrete slope for harmonic functions:
    if f(j + 2) - 2 f(j + 1) + f(j) = 0 for all j < N, then f(k + 1) - f(k) = f(1) - f(0) ∀ k <= N! -/
theorem discrete_harmonic_constant_slope (f : Nat → Int) (N : Nat)
    (hharm : ∀ j, j < N → f (j + 2) - 2 * f (j + 1) + f j = 0)
    (k : Nat) (hk : k ≤ N) :
    f (k + 1) - f k = f 1 - f 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm_lt : m < N := by omega
    have hstep : f (m + 1 + 1) - 2 * f (m + 1) + f m = 0 := hharm m hm_lt
    have ihm := ih (by omega)
    omega

/-- Theorem 2: Exact affine formula f(k) = f(0) + (k : Int) * (f(1) - f(0)) for ALL k <= N + 1! -/
theorem discrete_harmonic_affine_closed_form (f : Nat → Int) (N : Nat)
    (hharm : ∀ j, j < N → f (j + 2) - 2 * f (j + 1) + f j = 0)
    (k : Nat) (hk : k ≤ N + 1) :
    f k = f 0 + (k : Int) * (f 1 - f 0) := by
  induction k with
  | zero =>
    simp only [Int.ofNat_zero, Int.zero_mul, Int.add_zero]
  | succ m ih =>
    have hslope := discrete_harmonic_constant_slope f N hharm m (by omega)
    have ihm := ih (by omega)
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Theorem 3: Exact Discrete Harmonic Maximum Principle:
    for ANY N >= 1, if Δf = 0 on interior nodes and f(0) <= M, f(N) <= M,
    then f(k) <= M for EVERY interior node 0 <= k <= N! -/
theorem discrete_harmonic_maximum_principle (f : Nat → Int) (N : Nat) (M : Int)
    (hN : 1 ≤ N)
    (hharm : ∀ j, j < N - 1 → f (j + 2) - 2 * f (j + 1) + f j = 0)
    (h0 : f 0 ≤ M) (hEnd : f N ≤ M)
    (k : Nat) (hk : k ≤ N) :
    f k ≤ M := by
  have hk_le : k ≤ (N - 1) + 1 := by omega
  have hN_le : N ≤ (N - 1) + 1 := by omega
  have hfk := discrete_harmonic_affine_closed_form f (N - 1) hharm k hk_le
  have hfN := discrete_harmonic_affine_closed_form f (N - 1) hharm N hN_le
  -- Multiply by N > 0: N * f(k) = (N - k) * f(0) + k * f(N) <= (N - k) * M + k * M = N * M!
  have hcomb : (N : Int) * f k = ((N : Int) - (k : Int)) * f 0 + (k : Int) * f N := by
    rw [hfk, hfN]
    simp only [Int.mul_add, Int.sub_mul]
    have hc : (N : Int) * ((k : Int) * (f 1 - f 0)) = (k : Int) * ((N : Int) * (f 1 - f 0)) :=
      Int.mul_left_comm (N : Int) (k : Int) (f 1 - f 0)
    rw [hc]
    omega
  have h1 : ((N : Int) - (k : Int)) * f 0 ≤ ((N : Int) - (k : Int)) * M := by
    have hd : 0 ≤ ((N : Int) - (k : Int)) * (M - f 0) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at hd; omega
  have h2 : (k : Int) * f N ≤ (k : Int) * M := by
    have hd : 0 ≤ (k : Int) * (M - f N) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at hd; omega
  have hNM : ((N : Int) - (k : Int)) * M + (k : Int) * M = (N : Int) * M := by
    rw [← Int.add_mul]; have hs : (N : Int) - (k : Int) + (k : Int) = (N : Int) := by omega
    rw [hs]
  have hle : (N : Int) * f k ≤ (N : Int) * M := by omega
  if hgt : M < f k then
    have hpos : 0 < (N : Int) * (f k - M) := Int.mul_pos (by omega) (by omega)
    rw [Int.mul_sub] at hpos; omega
  else
    omega

/-- Theorem 4: Exact Discrete Dirichlet Boundary-Value Uniqueness:
    if Δf = 0 and f(0) = 0, f(N) = 0, then f(k) = 0 for ALL 0 <= k <= N! -/
theorem discrete_harmonic_dirichlet_uniqueness (f : Nat → Int) (N : Nat)
    (hN : 1 ≤ N)
    (hharm : ∀ j, j < N - 1 → f (j + 2) - 2 * f (j + 1) + f j = 0)
    (h0 : f 0 = 0) (hEnd : f N = 0)
    (k : Nat) (hk : k ≤ N) :
    f k = 0 := by
  have hupper := discrete_harmonic_maximum_principle f N 0 hN hharm (by omega) (by omega) k hk
  have hharm_neg : ∀ j, j < N - 1 → (-f (j + 2)) - 2 * (-f (j + 1)) + (-f j) = 0 := by
    intro j hj; have h := hharm j hj; omega
  have hlower := discrete_harmonic_maximum_principle (fun i => -f i) N 0 hN hharm_neg (by omega) (by omega) k hk
  omega

end D4DiscreteDiscreteGreenFunctionHarmonicMaximumBridge
