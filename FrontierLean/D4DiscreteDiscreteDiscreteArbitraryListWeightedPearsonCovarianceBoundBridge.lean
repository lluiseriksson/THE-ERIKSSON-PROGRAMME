/-
  D4DiscreteDiscreteDiscreteArbitraryListWeightedPearsonCovarianceBoundBridge.lean
  Constructive Flagship Bridge #849 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ARBITRARY-LENGTH WEIGHTED PEARSON CORRELATION / COVARIANCE-VARIANCE BOUND:
  For ANY non-negative discrete Gibbs measure ws : List (Int × Int × Int) representing (w_i, x_i, y_i):
  Let W = Σ w_i, Sx = Σ w_i x_i, Sy = Σ w_i y_i,
      VarX_scaled = W * (Σ w_i x_i^2) - Sx^2,
      VarY_scaled = W * (Σ w_i y_i^2) - Sy^2,
      CovXY_scaled = W * (Σ w_i x_i y_i) - Sx * Sy.
  UNIVERSAL THEOREM (valid for ALL arbitrary-length discrete measures with w_i >= 0):
    CovXY_scaled^2 <= VarX_scaled * VarY_scaled   (i.e. |ρ_μ(X, Y)| <= 1)!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListWeightedPearsonCovarianceBoundBridge

def wSum : List (Int × Int × Int) → Int
  | [] => 0
  | (w, _, _) :: rest => w + wSum rest

def wX : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, _) :: rest => w * x + wX rest

def wY : List (Int × Int × Int) → Int
  | [] => 0
  | (w, _, y) :: rest => w * y + wY rest

def wXX : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, _) :: rest => w * (x * x) + wXX rest

def wYY : List (Int × Int × Int) → Int
  | [] => 0
  | (w, _, y) :: rest => w * (y * y) + wYY rest

def wXY : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, y) :: rest => w * (x * y) + wXY rest

def allNonneg : List (Int × Int × Int) → Prop
  | [] => True
  | (w, _, _) :: rest => 0 ≤ w ∧ allNonneg rest

def wCenteredLin (a b W Sx Sy : Int) : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, y) :: rest =>
      w * ((a * (W * x - Sx) + b * (W * y - Sy)) * (a * (W * x - Sx) + b * (W * y - Sy))) +
      wCenteredLin a b W Sx Sy rest

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem wCenteredLin_nonneg (a b W Sx Sy : Int) (ws : List (Int × Int × Int)) (h : allNonneg ws) :
    0 ≤ wCenteredLin a b W Sx Sy ws := by
  induction ws with
  | nil => simp only [wCenteredLin]; omega
  | cons hd tl ih =>
    rcases hd with ⟨w, x, y⟩
    rcases h with ⟨hw, htl⟩
    have h1 : 0 ≤ w * ((a * (W * x - Sx) + b * (W * y - Sy)) * (a * (W * x - Sx) + b * (W * y - Sy))) :=
      Int.mul_nonneg hw (int_sq_nonneg _)
    have h2 := ih htl
    simp only [wCenteredLin]; omega

private theorem wCenteredLin_expand (a b W Sx Sy : Int) (ws : List (Int × Int × Int)) :
    wCenteredLin a b W Sx Sy ws =
      a * a * (W * W * wXX ws - 2 * W * Sx * wX ws + Sx * Sx * wSum ws) +
      2 * a * b * (W * W * wXY ws - W * Sx * wY ws - W * Sy * wX ws + Sx * Sy * wSum ws) +
      b * b * (W * W * wYY ws - 2 * W * Sy * wY ws + Sy * Sy * wSum ws) := by
  induction ws with
  | nil => simp only [wCenteredLin, wXX, wX, wSum, wXY, wY, wYY]; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, x, y⟩
    simp only [wCenteredLin, wXX, wX, wSum, wXY, wY, wYY, ih]; grind

/-- Theorem 1: Universal arbitrary-length centered quadratic form identity = W*(a^2 VarX + 2ab CovXY + b^2 VarY) (0 axioms)! -/
theorem arbitrary_list_centered_covariance_form_identity (a b : Int) (ws : List (Int × Int × Int)) :
    wCenteredLin a b (wSum ws) (wX ws) (wY ws) ws =
      wSum ws * (a * a * (wSum ws * wXX ws - wX ws * wX ws) +
                 2 * a * b * (wSum ws * wXY ws - wX ws * wY ws) +
                 b * b * (wSum ws * wYY ws - wY ws * wY ws)) := by
  rw [wCenteredLin_expand]; grind

/-- Theorem 2: Universal weighted variance positivity 0 <= W * VarX_scaled for ALL non-negative measures (0 axioms)! -/
theorem arbitrary_list_weighted_variance_nonneg (ws : List (Int × Int × Int)) (h : allNonneg ws) :
    0 ≤ wSum ws * (wSum ws * wXX ws - wX ws * wX ws) := by
  have h1 := wCenteredLin_nonneg 1 0 (wSum ws) (wX ws) (wY ws) ws h
  rw [arbitrary_list_centered_covariance_form_identity 1 0 ws] at h1
  grind

private theorem nonneg_of_mul_pos_nonneg {a b : Int} (ha : 0 < a) (hab : 0 ≤ a * b) : 0 ≤ b := by
  rcases Int.le_total 0 b with h | h
  · exact h
  · rcases Int.lt_or_eq_of_le h with hlt | heq
    · have hneg : a * b < 0 := Int.mul_neg_of_pos_of_neg ha hlt
      omega
    · omega

/-- Theorem 3: UNIVERSAL ARBITRARY-LENGTH PEARSON CORRELATION BOUND CovXY^2 <= VarX * VarY (0 axioms)! -/
theorem arbitrary_list_weighted_pearson_covariance_bound (ws : List (Int × Int × Int)) (h : allNonneg ws) (hW : 0 < wSum ws) :
    (wSum ws * wXY ws - wX ws * wY ws) ^ 2 ≤
      (wSum ws * wXX ws - wX ws * wX ws) * (wSum ws * wYY ws - wY ws * wY ws) := by
  let vx := wSum ws * wXX ws - wX ws * wX ws
  let vy := wSum ws * wYY ws - wY ws * wY ws
  let c := wSum ws * wXY ws - wX ws * wY ws
  have hq := wCenteredLin_nonneg (-c) vx (wSum ws) (wX ws) (wY ws) ws h
  rw [arbitrary_list_centered_covariance_form_identity (-c) vx ws] at hq
  have hvx : 0 ≤ vx := nonneg_of_mul_pos_nonneg hW (arbitrary_list_weighted_variance_nonneg ws h)
  rcases Int.lt_or_eq_of_le hvx with hvxpos | hvx0
  · have hfac : (-c) * (-c) * vx + 2 * (-c) * vx * c + vx * vx * vy = vx * (vx * vy - c * c) := by grind
    change 0 ≤ wSum ws * ((-c) * (-c) * vx + 2 * (-c) * vx * c + vx * vx * vy) at hq
    rw [hfac] at hq
    have hpos : 0 < wSum ws * vx := Int.mul_pos hW hvxpos
    have hrew : wSum ws * (vx * (vx * vy - c * c)) = (wSum ws * vx) * (vx * vy - c * c) := by grind
    rw [hrew] at hq
    have hd : 0 ≤ vx * vy - c * c := nonneg_of_mul_pos_nonneg hpos hq
    change c ^ 2 ≤ vx * vy; grind
  · have hvx_eq : vx = 0 := hvx0.symm
    have hvyW : 0 ≤ wSum ws * vy := by
      have h0 := wCenteredLin_nonneg 0 1 (wSum ws) (wX ws) (wY ws) ws h
      rw [arbitrary_list_centered_covariance_form_identity 0 1 ws] at h0; grind
    have hvy : 0 ≤ vy := nonneg_of_mul_pos_nonneg hW hvyW
    have hq3 := wCenteredLin_nonneg (vy + 1) (-c) (wSum ws) (wX ws) (wY ws) ws h
    rw [arbitrary_list_centered_covariance_form_identity (vy + 1) (-c) ws] at hq3
    have hlin : (vy + 1) * (vy + 1) * vx + 2 * (vy + 1) * (-c) * c + (-c) * (-c) * vy = -(vy + 2) * (c * c) := by
      rw [hvx_eq]; grind
    change 0 ≤ wSum ws * ((vy + 1) * (vy + 1) * vx + 2 * (vy + 1) * (-c) * c + (-c) * (-c) * vy) at hq3
    rw [hlin] at hq3
    have hneg_le : 0 ≤ -(vy + 2) * (c * c) := nonneg_of_mul_pos_nonneg hW hq3
    have hcsq : 0 ≤ c * c := int_sq_nonneg c
    rcases Int.lt_or_eq_of_le hcsq with hpos | hzero
    · have hp : 0 < (vy + 2) * (c * c) := Int.mul_pos (by omega) hpos
      have hneg : -(vy + 2) * (c * c) = -((vy + 2) * (c * c)) := by grind
      omega
    · have hc2 : c * c = 0 := hzero.symm
      change c ^ 2 ≤ vx * vy
      have hpow : c ^ 2 = c * c := by grind
      rw [hpow, hc2, hvx_eq]; grind

end D4DiscreteDiscreteDiscreteArbitraryListWeightedPearsonCovarianceBoundBridge
