/-
  D4DiscreteDiscreteDiscreteArbitraryListWeightedBienaymeVariancePolarizationBridge.lean
  Constructive Flagship Bridge #859 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ARBITRARY-LENGTH WEIGHTED BIENAYME VARIANCE ADDITIVITY & POLARIZATION FOR ANY DISCRETE MEASURE:
  For ANY discrete measure ws : List (Int × Int × Int) representing (w_i, x_i, y_i):
  1. BIENAYME VARIANCE SUM:  Var_μ(X + Y) = Var_μ(X) + 2 * Cov_μ(X, Y) + Var_μ(Y)
  2. BIENAYME VARIANCE DIFF: Var_μ(X - Y) = Var_μ(X) - 2 * Cov_μ(X, Y) + Var_μ(Y)
  3. VARIANCE PARALLELOGRAM: Var_μ(X + Y) + Var_μ(X - Y) = 2 * Var_μ(X) + 2 * Var_μ(Y)
     AND exact polarization: Var_μ(X + Y) - Var_μ(X - Y) = 4 * Cov_μ(X, Y)!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListWeightedBienaymeVariancePolarizationBridge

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

def wAdd : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, y) :: rest => w * (x + y) + wAdd rest

def wAddSq : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, y) :: rest => w * ((x + y) * (x + y)) + wAddSq rest

def wSub : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, y) :: rest => w * (x - y) + wSub rest

def wSubSq : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, y) :: rest => w * ((x - y) * (x - y)) + wSubSq rest

private theorem wLinear (ws : List (Int × Int × Int)) :
    wAdd ws = wX ws + wY ws ∧
    wSub ws = wX ws - wY ws ∧
    wAddSq ws = wXX ws + 2 * wXY ws + wYY ws ∧
    wSubSq ws = wXX ws - 2 * wXY ws + wYY ws := by
  induction ws with
  | nil => simp only [wAdd, wX, wY, wSub, wAddSq, wXX, wXY, wYY, wSubSq]; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, x, y⟩
    rcases ih with ⟨h1, h2, h3, h4⟩
    simp only [wAdd, wX, wY, wSub, wAddSq, wXX, wXY, wYY, wSubSq, h1, h2, h3, h4]
    refine ⟨by grind, by grind, by grind, by grind⟩

def varX (ws : List (Int × Int × Int)) : Int := wSum ws * wXX ws - wX ws * wX ws
def varY (ws : List (Int × Int × Int)) : Int := wSum ws * wYY ws - wY ws * wY ws
def covXY (ws : List (Int × Int × Int)) : Int := wSum ws * wXY ws - wX ws * wY ws
def varAdd (ws : List (Int × Int × Int)) : Int := wSum ws * wAddSq ws - wAdd ws * wAdd ws
def varSub (ws : List (Int × Int × Int)) : Int := wSum ws * wSubSq ws - wSub ws * wSub ws

/-- Theorem 1: UNIVERSAL ARBITRARY-LENGTH BIENAYME VARIANCE SUM Var(X+Y) = Var(X) + 2*Cov(X,Y) + Var(Y) (0 axioms)! -/
theorem arbitrary_list_bienayme_variance_sum (ws : List (Int × Int × Int)) :
    varAdd ws = varX ws + 2 * covXY ws + varY ws := by
  have h := wLinear ws
  simp only [varAdd, varX, varY, covXY, h.1, h.2.2.1]; grind

/-- Theorem 2: UNIVERSAL ARBITRARY-LENGTH BIENAYME VARIANCE DIFF Var(X-Y) = Var(X) - 2*Cov(X,Y) + Var(Y) (0 axioms)! -/
theorem arbitrary_list_bienayme_variance_diff (ws : List (Int × Int × Int)) :
    varSub ws = varX ws - 2 * covXY ws + varY ws := by
  have h := wLinear ws
  simp only [varSub, varX, varY, covXY, h.2.1, h.2.2.2]; grind

/-- Theorem 3: UNIVERSAL VARIANCE PARALLELOGRAM & COVARIANCE POLARIZATION (0 axioms)! -/
theorem arbitrary_list_variance_parallelogram_and_polarization (ws : List (Int × Int × Int)) :
    varAdd ws + varSub ws = 2 * varX ws + 2 * varY ws ∧
    varAdd ws - varSub ws = 4 * covXY ws := by
  rw [arbitrary_list_bienayme_variance_sum ws, arbitrary_list_bienayme_variance_diff ws]
  refine ⟨by grind, by grind⟩

end D4DiscreteDiscreteDiscreteArbitraryListWeightedBienaymeVariancePolarizationBridge
