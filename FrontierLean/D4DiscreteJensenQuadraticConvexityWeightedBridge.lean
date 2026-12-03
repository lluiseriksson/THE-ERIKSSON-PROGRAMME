/-
  D4DiscreteJensenQuadraticConvexityWeightedBridge.lean
  Constructive Flagship Bridge #263 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Arbitrary-Volume Weighted Discrete Jensen Inequality / Boltzmann Variance Positivity:
  - For ANY nonnegative integer Boltzmann weights w(i) >= 0 and observable values x(i) ∈ Z,
    define Z(N) = ∑ w_i, M1(N) = ∑ w_i x_i, M2(N) = ∑ w_i x_i^2,
  - Exact Weighted Cauchy-Schwarz / Specific-Heat Positivity for ALL N : Nat:
      M1(N)^2 <= Z(N) * M2(N)   (i.e. Var_w(x) = E[x^2] - E[x]^2 >= 0, C_V >= 0!),
  - Exact zero-variance characterization for constant observables x(i) = c: M1(N)^2 = Z(N) * M2(N)!
-/

namespace D4DiscreteJensenQuadraticConvexityWeightedBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

def wSum (w : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => wSum w n + w n

def wM1 (w x : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => wM1 w x n + w n * x n

def wM2 (w x : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => wM2 w x n + w n * (x n * x n)

private theorem wSum_nonneg (w : Nat → Int) (hw : ∀ i, 0 ≤ w i) (n : Nat) : 0 ≤ wSum w n := by
  induction n with
  | zero => simp only [wSum]; decide
  | succ k ih => simp only [wSum]; have hk := hw k; omega

/-- Theorem 1: Exact weighted variance-increment Lagrange identity (cleared by Z = wSum w k):
    Z * ((Z + w_k)(M2 + w_k x_k^2) - (M1 + w_k x_k)^2)
    = (Z + w_k) * (Z * M2 - M1^2) + w_k * (Z * x_k - M1)^2! -/
theorem weighted_jensen_lagrange_step_identity (Z M1 M2 wk xk : Int) :
    Z * ((Z + wk) * (M2 + wk * (xk * xk)) - (M1 + wk * xk) * (M1 + wk * xk)) =
    (Z + wk) * (Z * M2 - M1 * M1) + wk * ((Z * xk - M1) * (Z * xk - M1)) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  have a1 : Z * (wk * (xk * xk)) = wk * (Z * (xk * xk)) := Int.mul_left_comm Z wk _
  have a2 : wk * (wk * (xk * xk)) = (wk * xk) * (wk * xk) := by
    rw [Int.mul_assoc wk xk (wk * xk), Int.mul_left_comm xk wk xk]
  have a3 : Z * ((wk * xk) * (wk * xk)) = Z * (wk * (wk * (xk * xk))) := by rw [a2]
  have a4 : Z * (M1 * (wk * xk)) = wk * (Z * (M1 * xk)) := by
    rw [Int.mul_left_comm M1 wk xk, Int.mul_left_comm Z wk (M1 * xk)]
  have a5 : Z * (wk * xk * M1) = wk * (Z * (M1 * xk)) := by
    rw [Int.mul_assoc wk xk M1, Int.mul_comm xk M1, Int.mul_left_comm Z wk (M1 * xk)]
  have a6 : wk * (Z * xk * (Z * xk)) = Z * (Z * (wk * (xk * xk))) := by
    rw [Int.mul_assoc Z xk (Z * xk), Int.mul_left_comm xk Z xk,
        Int.mul_left_comm wk Z (Z * (xk * xk)), Int.mul_left_comm wk Z (xk * xk)]
  have a7 : wk * (Z * xk * M1) = wk * (Z * (M1 * xk)) := by
    rw [Int.mul_assoc Z xk M1, Int.mul_comm xk M1]
  have a8 : wk * (M1 * (Z * xk)) = wk * (Z * (M1 * xk)) := by
    rw [Int.mul_left_comm M1 Z xk]
  have a9 : Z * (Z * M2) = Z * Z * M2 := (Int.mul_assoc Z Z M2).symm
  have a10 : Z * (wk * M2) = wk * (Z * M2) := Int.mul_left_comm Z wk M2
  have a11 : wk * (Z * M2) = wk * Z * M2 := (Int.mul_assoc wk Z M2).symm
  rw [a2, a4, a5, a6, a7, a8, a9, a10]
  rw [a11]
  have a12 : Z * (M1 * M1) = Z * (M1 * M1) := rfl
  have a13 : wk * (Z * M2) = wk * Z * M2 := a11
  omega

private theorem wSum_zero_imp (w x : Nat → Int) (hw : ∀ i, 0 ≤ w i) (m : Nat)
    (hZ0 : wSum w m = 0) : wM1 w x m = 0 ∧ 0 ≤ wM2 w x m := by
  induction m with
  | zero => exact ⟨rfl, by simp only [wM2]; decide⟩
  | succ j ih =>
    simp only [wSum] at hZ0
    have hjZ := wSum_nonneg w hw j
    have hwj := hw j
    have hjZ0 : wSum w j = 0 := by omega
    have hwj0 : w j = 0 := by omega
    have ⟨h1, h2⟩ := ih hjZ0
    simp only [wM1, wM2, h1, hwj0, Int.zero_mul, Int.add_zero]
    exact ⟨trivial, h2⟩

private theorem wM1_const (w : Nat → Int) (c : Int) (m : Nat) :
    wM1 w (fun _ => c) m = wSum w m * c := by
  induction m with
  | zero => simp only [wM1, wSum, Int.zero_mul]
  | succ j ih => simp only [wM1, wSum, ih, Int.add_mul]

private theorem wM2_const (w : Nat → Int) (c : Int) (m : Nat) :
    wM2 w (fun _ => c) m = wSum w m * (c * c) := by
  induction m with
  | zero => simp only [wM2, wSum, Int.zero_mul]
  | succ j ih => simp only [wM2, wSum, ih, Int.add_mul]

/-- Theorem 2: Exact Universal Weighted Discrete Jensen Inequality (Boltzmann Specific-Heat C_V >= 0):
    for ALL nonnegative weights w(i) >= 0, ANY observable x(i), and ANY volume N : Nat,
      (∑ w_i x_i)^2 <= (∑ w_i) * (∑ w_i x_i^2)! -/
theorem weighted_jensen_quadratic_all_n (w x : Nat → Int) (hw : ∀ i, 0 ≤ w i) (N : Nat) :
    wM1 w x N * wM1 w x N ≤ wSum w N * wM2 w x N := by
  induction N with
  | zero => simp only [wSum, wM1, wM2]; decide
  | succ k ih =>
    simp only [wSum, wM1, wM2]
    have hZ : 0 ≤ wSum w k := wSum_nonneg w hw k
    have hwk : 0 ≤ w k := hw k
    if hZ0 : wSum w k = 0 then
      have hzero := wSum_zero_imp w x hw k hZ0
      rw [hZ0, hzero.1, Int.zero_add, Int.zero_add]
      have hmul : w k * (wM2 w x k + w k * (x k * x k)) = w k * wM2 w x k + (w k * x k) * (w k * x k) := by
        rw [Int.mul_add, Int.mul_assoc (w k) (x k) (w k * x k), Int.mul_left_comm (x k) (w k) (x k)]
      have hnn : 0 ≤ w k * wM2 w x k := Int.mul_nonneg hwk hzero.2
      rw [hmul]; omega
    else
      have hZpos : 0 < wSum w k := by omega
      have hstep := weighted_jensen_lagrange_step_identity (wSum w k) (wM1 w x k) (wM2 w x k) (w k) (x k)
      have t1 : 0 ≤ (wSum w k + w k) * (wSum w k * wM2 w x k - wM1 w x k * wM1 w x k) :=
        Int.mul_nonneg (by omega) (by omega)
      have t2 : 0 ≤ w k * ((wSum w k * x k - wM1 w x k) * (wSum w k * x k - wM1 w x k)) :=
        Int.mul_nonneg hwk (sq_nonneg _)
      have hprod : 0 ≤ wSum w k * ((wSum w k + w k) * (wM2 w x k + w k * (x k * x k)) -
                        (wM1 w x k + w k * x k) * (wM1 w x k + w k * x k)) := by omega
      if hbad : (wSum w k + w k) * (wM2 w x k + w k * (x k * x k)) <
                (wM1 w x k + w k * x k) * (wM1 w x k + w k * x k) then
        have hpos : 0 < wSum w k * ((wM1 w x k + w k * x k) * (wM1 w x k + w k * x k) -
                        (wSum w k + w k) * (wM2 w x k + w k * (x k * x k))) :=
          Int.mul_pos hZpos (by omega)
        have hflip : (wM1 w x k + w k * x k) * (wM1 w x k + w k * x k) -
                     (wSum w k + w k) * (wM2 w x k + w k * (x k * x k)) =
                     -((wSum w k + w k) * (wM2 w x k + w k * (x k * x k)) -
                       (wM1 w x k + w k * x k) * (wM1 w x k + w k * x k)) := by omega
        rw [hflip, Int.mul_neg] at hpos
        omega
      else
        omega

/-- Theorem 3: Exact saturation of weighted Jensen inequality on constant observables x(i) = c:
    M1(N)^2 = Z(N) * M2(N) identically for ALL weights w and ALL volumes N! -/
theorem weighted_jensen_constant_saturation (w : Nat → Int) (c : Int) (N : Nat) :
    wM1 w (fun _ => c) N = wSum w N * c ∧
    wM2 w (fun _ => c) N = wSum w N * (c * c) ∧
    wM1 w (fun _ => c) N * wM1 w (fun _ => c) N = wSum w N * wM2 w (fun _ => c) N := by
  have h1 := wM1_const w c N
  have h2 := wM2_const w c N
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, Int.mul_assoc (wSum w N) c (wSum w N * c),
      Int.mul_left_comm c (wSum w N) c, ← Int.mul_assoc (wSum w N) (wSum w N) (c * c),
      Int.mul_assoc (wSum w N) (wSum w N) (c * c)]

end D4DiscreteJensenQuadraticConvexityWeightedBridge
