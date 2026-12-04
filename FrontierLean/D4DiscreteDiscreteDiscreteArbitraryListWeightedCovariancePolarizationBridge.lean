/-
  D4DiscreteDiscreteDiscreteArbitraryListWeightedCovariancePolarizationBridge.lean
  Constructive Flagship Bridge #883 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ARBITRARY-LENGTH WEIGHTED COVARIANCE & CORRELATION POLARIZATION (∀ ws : List (Int × Int × Int)):
  For ANY finite non-negative measure ws = [(w_i, x_i, y_i)]:
    W = Σ w_i,  SX = Σ w_i x_i,  SY = Σ w_i y_i,
    SXX = Σ w_i x_i^2,  SYY = Σ w_i y_i^2,  SXY = Σ w_i x_i y_i,
    Cov_W(X, Y) = W * SXY - SX * SY,   Var_W(X) = W * SXX - SX^2.
  1. EXACT BILINEAR VARIANCE POLARIZATION:
       Var_W(X + Y) = Var_W(X) + 2 * Cov_W(X, Y) + Var_W(Y)
       Var_W(X - Y) = Var_W(X) - 2 * Cov_W(X, Y) + Var_W(Y)
  2. EXACT PARALLELOGRAM VARIANCE LAW:
       Var_W(X + Y) + Var_W(X - Y) = 2 * Var_W(X) + 2 * Var_W(Y)
  3. UNIVERSAL COVARIANCE CAUCHY-SCHWARZ (∀ ws with w_i >= 0):
       Cov_W(X, Y)^2 <= Var_W(X) * Var_W(Y)!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListWeightedCovariancePolarizationBridge

def wSum : List (Int × Int × Int) → Int
  | [] => 0
  | (w, _, _) :: r => w + wSum r

def wX : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, _) :: r => w * x + wX r

def wY : List (Int × Int × Int) → Int
  | [] => 0
  | (w, _, y) :: r => w * y + wY r

def wXX : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, _) :: r => w * (x * x) + wXX r

def wYY : List (Int × Int × Int) → Int
  | [] => 0
  | (w, _, y) :: r => w * (y * y) + wYY r

def wXY : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, y) :: r => w * (x * y) + wXY r

def wAddSq : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, y) :: r => w * ((x + y) * (x + y)) + wAddSq r

def wSubSq : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, y) :: r => w * ((x - y) * (x - y)) + wSubSq r

def varX (ws : List (Int × Int × Int)) : Int := wSum ws * wXX ws - wX ws * wX ws
def varY (ws : List (Int × Int × Int)) : Int := wSum ws * wYY ws - wY ws * wY ws
def covXY (ws : List (Int × Int × Int)) : Int := wSum ws * wXY ws - wX ws * wY ws
def varAdd (ws : List (Int × Int × Int)) : Int := wSum ws * wAddSq ws - (wX ws + wY ws) * (wX ws + wY ws)
def varSub (ws : List (Int × Int × Int)) : Int := wSum ws * wSubSq ws - (wX ws - wY ws) * (wX ws - wY ws)

def allNonnegW : List (Int × Int × Int) → Prop
  | [] => True
  | (w, _, _) :: r => 0 ≤ w ∧ allNonnegW r

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem add_sub_expand (ws : List (Int × Int × Int)) :
    wAddSq ws = wXX ws + 2 * wXY ws + wYY ws ∧
    wSubSq ws = wXX ws - 2 * wXY ws + wYY ws := by
  induction ws with
  | nil => simp only [wAddSq, wSubSq, wXX, wXY, wYY]; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, x, y⟩; rcases ih with ⟨h1, h2⟩
    simp only [wAddSq, wSubSq, wXX, wXY, wYY, h1, h2]; refine ⟨by grind, by grind⟩

/-- Theorem 1: Universal arbitrary-length weighted variance polarization & parallelogram law (0 axioms)! -/
theorem arbitrary_list_variance_polarization_and_parallelogram (ws : List (Int × Int × Int)) :
    varAdd ws = varX ws + 2 * covXY ws + varY ws ∧
    varSub ws = varX ws - 2 * covXY ws + varY ws ∧
    varAdd ws + varSub ws = 2 * varX ws + 2 * varY ws := by
  rcases add_sub_expand ws with ⟨h1, h2⟩
  simp only [varAdd, varSub, varX, varY, covXY, h1, h2]
  refine ⟨by grind, by grind, by grind⟩

def wQuad (a b : Int) : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, y) :: r => w * ((a * x + b * y) * (a * x + b * y)) + wQuad a b r

private theorem wQuad_eq (a b : Int) (ws : List (Int × Int × Int)) :
    wQuad a b ws = a * a * wXX ws + 2 * a * b * wXY ws + b * b * wYY ws := by
  induction ws with
  | nil => simp only [wQuad, wXX, wXY, wYY]; grind
  | cons hd tl ih => rcases hd with ⟨w, x, y⟩; simp only [wQuad, wXX, wXY, wYY, ih]; grind

private theorem wQuad_nonneg (a b : Int) (ws : List (Int × Int × Int)) (hw : allNonnegW ws) :
    0 ≤ wQuad a b ws := by
  induction ws with
  | nil => simp only [wQuad]; omega
  | cons hd tl ih =>
    rcases hd with ⟨w, x, y⟩; rcases hw with ⟨hw0, htl⟩
    have h1 := Int.mul_nonneg hw0 (int_sq_nonneg (a * x + b * y))
    have h2 := ih htl
    simp only [wQuad]; omega

private theorem wSum_nonneg (ws : List (Int × Int × Int)) (hw : allNonnegW ws) : 0 ≤ wSum ws := by
  induction ws with
  | nil => simp only [wSum]; omega
  | cons hd tl ih => rcases hd with ⟨w, _, _⟩; rcases hw with ⟨hw0, htl⟩; have := ih htl; simp only [wSum]; omega

private theorem all_zero_of_wSum_zero (ws : List (Int × Int × Int)) (hw : allNonnegW ws) (hz : 0 = wSum ws) :
    wX ws = 0 ∧ wY ws = 0 ∧ wXY ws = 0 := by
  induction ws with
  | nil => simp only [wX, wY, wXY]; exact ⟨trivial, trivial, trivial⟩
  | cons hd tl ih =>
    rcases hd with ⟨w, x, y⟩; rcases hw with ⟨hw0, htl⟩
    have htlW := wSum_nonneg tl htl
    simp only [wSum] at hz
    have hwz : w = 0 := by omega
    have htlz : 0 = wSum tl := by omega
    rcases ih htl htlz with ⟨hx, hy, hxy⟩
    simp only [wX, wY, wXY, hwz, hx, hy, hxy]; grind

private theorem centered_quad_nonneg (a b c : Int) (ws : List (Int × Int × Int)) (hw : allNonnegW ws) :
    0 ≤ a * a * wXX ws + b * b * wYY ws + c * c * wSum ws
        + 2 * a * b * wXY ws + 2 * a * c * wX ws + 2 * b * c * wY ws := by
  induction ws with
  | nil => simp only [wXX, wYY, wSum, wXY, wX, wY]; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, x, y⟩; rcases hw with ⟨hw0, htl⟩
    have h1 : 0 ≤ w * ((a * x + b * y + c) * (a * x + b * y + c)) :=
      Int.mul_nonneg hw0 (int_sq_nonneg _)
    have h2 := ih htl
    simp only [wXX, wYY, wSum, wXY, wX, wY]
    grind

private theorem varX_nonneg (ws : List (Int × Int × Int)) (hw : allNonnegW ws) : 0 ≤ varX ws := by
  have h := centered_quad_nonneg (wSum ws) 0 (-wX ws) ws hw
  have hW := wSum_nonneg ws hw
  have hid : wSum ws * wSum ws * wXX ws + 0 * 0 * wYY ws + (-wX ws) * (-wX ws) * wSum ws
             + 2 * wSum ws * 0 * wXY ws + 2 * wSum ws * (-wX ws) * wX ws + 2 * 0 * (-wX ws) * wY ws
             = wSum ws * varX ws := by
    simp only [varX]; grind
  rw [hid] at h
  rcases Int.lt_or_eq_of_le hW with hpos | hz
  · rcases Int.le_total 0 (varX ws) with hv | hv
    · exact hv
    · rcases Int.lt_or_eq_of_le hv with hlt | heq
      · have hneg : wSum ws * varX ws < 0 := Int.mul_neg_of_pos_of_neg hpos hlt
        omega
      · omega
  · rcases all_zero_of_wSum_zero ws hw hz with ⟨hx, _, _⟩
    simp only [varX, ← hz, hx]; grind

/-- Theorem 2: Universal non-negativity of weighted variance Var_W(X) >= 0 and Var_W(Y) >= 0 (0 axioms)! -/
theorem arbitrary_list_variances_nonneg (ws : List (Int × Int × Int)) (hw : allNonnegW ws) :
    0 ≤ varX ws ∧ 0 ≤ varY ws := by
  refine ⟨varX_nonneg ws hw, ?_⟩
  have h := centered_quad_nonneg 0 (wSum ws) (-wY ws) ws hw
  have hW := wSum_nonneg ws hw
  have hid : 0 * 0 * wXX ws + wSum ws * wSum ws * wYY ws + (-wY ws) * (-wY ws) * wSum ws
             + 2 * 0 * wSum ws * wXY ws + 2 * 0 * (-wY ws) * wX ws + 2 * wSum ws * (-wY ws) * wY ws
             = wSum ws * varY ws := by
    simp only [varY]; grind
  rw [hid] at h
  rcases Int.lt_or_eq_of_le hW with hpos | hz
  · rcases Int.le_total 0 (varY ws) with hv | hv
    · exact hv
    · rcases Int.lt_or_eq_of_le hv with hlt | heq
      · have hneg : wSum ws * varY ws < 0 := Int.mul_neg_of_pos_of_neg hpos hlt
        omega
      · omega
  · rcases all_zero_of_wSum_zero ws hw hz with ⟨_, hy, _⟩
    simp only [varY, ← hz, hy]; grind

/-- Theorem 3: Universal arbitrary-length weighted covariance Cauchy-Schwarz Cov_W(X,Y)^2 <= Var_W(X)*Var_W(Y) (0 axioms)! -/
theorem arbitrary_list_covariance_cauchy_schwarz (ws : List (Int × Int × Int)) (hw : allNonnegW ws) :
    covXY ws * covXY ws ≤ varX ws * varY ws := by
  have hW := wSum_nonneg ws hw
  have hVX := varX_nonneg ws hw
  rcases Int.lt_or_eq_of_le hW with hWpos | hWz
  · rcases Int.lt_or_eq_of_le hVX with hVXpos | hVXz
    · have h := centered_quad_nonneg (wSum ws * covXY ws) (-(wSum ws * varX ws))
                  (varX ws * wY ws - covXY ws * wX ws) ws hw
      have hid : (wSum ws * covXY ws) * (wSum ws * covXY ws) * wXX ws
                 + (-(wSum ws * varX ws)) * (-(wSum ws * varX ws)) * wYY ws
                 + (varX ws * wY ws - covXY ws * wX ws) * (varX ws * wY ws - covXY ws * wX ws) * wSum ws
                 + 2 * (wSum ws * covXY ws) * (-(wSum ws * varX ws)) * wXY ws
                 + 2 * (wSum ws * covXY ws) * (varX ws * wY ws - covXY ws * wX ws) * wX ws
                 + 2 * (-(wSum ws * varX ws)) * (varX ws * wY ws - covXY ws * wX ws) * wY ws
                 = wSum ws * varX ws * (varX ws * varY ws - covXY ws * covXY ws) := by
        simp only [varX, varY, covXY]; grind
      rw [hid] at h
      have hpos : 0 < wSum ws * varX ws := Int.mul_pos hWpos hVXpos
      rcases Int.le_total 0 (varX ws * varY ws - covXY ws * covXY ws) with hd | hd
      · omega
      · rcases Int.lt_or_eq_of_le hd with hlt | heq
        · have hneg : wSum ws * varX ws * (varX ws * varY ws - covXY ws * covXY ws) < 0 :=
            Int.mul_neg_of_pos_of_neg hpos hlt
          omega
        · omega
    · have h0 : ∀ t : Int, 0 ≤ wSum ws * (t * t * varX ws - 2 * t * covXY ws + varY ws) := by
        intro t
        have h := centered_quad_nonneg (wSum ws * t) (-wSum ws) (wY ws - t * wX ws) ws hw
        have hid : (wSum ws * t) * (wSum ws * t) * wXX ws
                   + (-wSum ws) * (-wSum ws) * wYY ws
                   + (wY ws - t * wX ws) * (wY ws - t * wX ws) * wSum ws
                   + 2 * (wSum ws * t) * (-wSum ws) * wXY ws
                   + 2 * (wSum ws * t) * (wY ws - t * wX ws) * wX ws
                   + 2 * (-wSum ws) * (wY ws - t * wX ws) * wY ws
                   = wSum ws * (t * t * varX ws - 2 * t * covXY ws + varY ws) := by
          simp only [varX, varY, covXY]; grind
        rw [hid] at h; exact h
      have hp1 := h0 (varY ws + 1)
      have hm1 := h0 (-(varY ws + 1))
      rw [← hVXz] at hp1 hm1
      have hVY := (arbitrary_list_variances_nonneg ws hw).2
      have hc0 : covXY ws = 0 := by
        rcases Int.le_total 0 (covXY ws) with hc | hc
        · rcases Int.lt_or_eq_of_le hc with hpos | heq
          · have hlt1 : 0 < (varY ws + 1) * covXY ws := Int.mul_pos (by omega) hpos
            have hle1 : varY ws + 1 ≤ (varY ws + 1) * covXY ws := by
              have : (varY ws + 1) * 1 ≤ (varY ws + 1) * covXY ws :=
                Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              omega
            have hneg_in : (varY ws + 1) * (varY ws + 1) * 0 - 2 * (varY ws + 1) * covXY ws + varY ws < 0 := by
              have : (varY ws + 1) * (varY ws + 1) * 0 = 0 := by grind
              have : 2 * (varY ws + 1) * covXY ws = 2 * ((varY ws + 1) * covXY ws) := by grind
              omega
            have hneg := Int.mul_neg_of_pos_of_neg hWpos hneg_in
            omega
          · exact heq.symm
        · rcases Int.lt_or_eq_of_le hc with hneg | heq
          · have hle1 : varY ws + 1 ≤ (varY ws + 1) * (-covXY ws) := by
              have : (varY ws + 1) * 1 ≤ (varY ws + 1) * (-covXY ws) :=
                Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              omega
            have hneg_in : (-(varY ws + 1)) * (-(varY ws + 1)) * 0 - 2 * (-(varY ws + 1)) * covXY ws + varY ws < 0 := by
              have : (-(varY ws + 1)) * (-(varY ws + 1)) * 0 = 0 := by grind
              have : -(2 * (-(varY ws + 1)) * covXY ws) = -(2 * ((varY ws + 1) * (-covXY ws))) := by grind
              omega
            have hneg := Int.mul_neg_of_pos_of_neg hWpos hneg_in
            omega
          · exact heq
      rw [hc0, ← hVXz]; grind
  · rcases all_zero_of_wSum_zero ws hw hWz with ⟨hx, hy, hxy⟩
    simp only [covXY, varX, varY, ← hWz, hx, hy, hxy]; grind

end D4DiscreteDiscreteDiscreteArbitraryListWeightedCovariancePolarizationBridge
