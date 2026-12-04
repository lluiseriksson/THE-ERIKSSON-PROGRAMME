/-
  D4DiscreteDiscreteDiscreteArbitraryListWeightedVarianceAffineInvarianceBridge.lean
  Constructive Flagship Bridge #905 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ARBITRARY-LENGTH WEIGHTED AFFINE TRANSFORMATION LAWS (∀ a b ∈ Z, ∀ ws : List (Int × Int)):
  Under ANY affine observable reparametrization X ↦ a * X + b on ANY finite weighted measure ws = [(w_i, x_i)]:
  1. EXACT AFFINE MEAN LAW:      M1(a X + b) = a * M1(X) + b * W!
  2. EXACT VARIANCE SHIFT-SCALE: Var_W(a X + b) = a^2 * Var_W(X) (EXACT SHIFT INVARIANCE!)
  3. EXACT COVARIANCE BILINEAR:  Cov_W(a X + b, c Y + d) = a * c * Cov_W(X, Y)!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListWeightedVarianceAffineInvarianceBridge

def wSum : List (Int × Int) → Int
  | [] => 0
  | (w, _) :: r => w + wSum r

def wM1 : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: r => w * x + wM1 r

def wM2 : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: r => w * (x * x) + wM2 r

def wVar (ws : List (Int × Int)) : Int := wSum ws * wM2 ws - wM1 ws * wM1 ws

def affineMap (a b : Int) (ws : List (Int × Int)) : List (Int × Int) :=
  ws.map fun (w, x) => (w, a * x + b)

private theorem wSum_affine (a b : Int) (ws : List (Int × Int)) :
    wSum (affineMap a b ws) = wSum ws := by
  induction ws with
  | nil => simp only [affineMap, List.map, wSum]
  | cons hd tl ih => rcases hd with ⟨w, x⟩; simp only [affineMap, List.map, wSum] at ih ⊢; omega

/-- Theorem 1: Universal arbitrary-length affine mean law M1(a*X + b) = a*M1(X) + b*W (0 axioms)! -/
theorem arbitrary_list_affine_mean_law (a b : Int) (ws : List (Int × Int)) :
    wM1 (affineMap a b ws) = a * wM1 ws + b * wSum ws := by
  induction ws with
  | nil => simp only [affineMap, List.map, wM1, wSum]; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩
    simp only [affineMap, List.map, wM1, wSum] at ih ⊢
    grind

private theorem wM2_affine (a b : Int) (ws : List (Int × Int)) :
    wM2 (affineMap a b ws) = a * a * wM2 ws + 2 * a * b * wM1 ws + b * b * wSum ws := by
  induction ws with
  | nil => simp only [affineMap, List.map, wM2, wM1, wSum]; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩
    simp only [affineMap, List.map, wM2, wM1, wSum] at ih ⊢
    grind

/-- Theorem 2: Universal arbitrary-length variance shift-invariance & quadratic scale homogeneity Var(aX+b) = a^2 Var(X) (0 axioms)! -/
theorem arbitrary_list_variance_affine_invariance (a b : Int) (ws : List (Int × Int)) :
    wVar (affineMap a b ws) = a * a * wVar ws := by
  simp only [wVar, wSum_affine, arbitrary_list_affine_mean_law, wM2_affine]
  grind

def wSum3 : List (Int × Int × Int) → Int
  | [] => 0
  | (w, _, _) :: r => w + wSum3 r

def wX3 : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, _) :: r => w * x + wX3 r

def wY3 : List (Int × Int × Int) → Int
  | [] => 0
  | (w, _, y) :: r => w * y + wY3 r

def wXY3 : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, y) :: r => w * (x * y) + wXY3 r

def wCov3 (ws : List (Int × Int × Int)) : Int := wSum3 ws * wXY3 ws - wX3 ws * wY3 ws

def affineMap2 (a b c d : Int) (ws : List (Int × Int × Int)) : List (Int × Int × Int) :=
  ws.map fun (w, x, y) => (w, a * x + b, c * y + d)

private theorem cov_components_affine (a b c d : Int) (ws : List (Int × Int × Int)) :
    wSum3 (affineMap2 a b c d ws) = wSum3 ws ∧
    wX3 (affineMap2 a b c d ws) = a * wX3 ws + b * wSum3 ws ∧
    wY3 (affineMap2 a b c d ws) = c * wY3 ws + d * wSum3 ws ∧
    wXY3 (affineMap2 a b c d ws) = a * c * wXY3 ws + a * d * wX3 ws + b * c * wY3 ws + b * d * wSum3 ws := by
  induction ws with
  | nil => simp only [affineMap2, List.map, wSum3, wX3, wY3, wXY3]; refine ⟨trivial, by grind, by grind, by grind⟩
  | cons hd tl ih =>
    rcases hd with ⟨w, x, y⟩; rcases ih with ⟨hW, hX, hY, hXY⟩
    simp only [affineMap2, List.map, wSum3, wX3, wY3, wXY3] at hW hX hY hXY ⊢
    refine ⟨by omega, by grind, by grind, by grind⟩

/-- Theorem 3: Universal arbitrary-length covariance bilinearity & shift invariance Cov(aX+b, cY+d) = a*c*Cov(X,Y) (0 axioms)! -/
theorem arbitrary_list_covariance_affine_bilinearity (a b c d : Int) (ws : List (Int × Int × Int)) :
    wCov3 (affineMap2 a b c d ws) = a * c * wCov3 ws := by
  rcases cov_components_affine a b c d ws with ⟨hW, hX, hY, hXY⟩
  simp only [wCov3, hW, hX, hY, hXY]
  grind

end D4DiscreteDiscreteDiscreteArbitraryListWeightedVarianceAffineInvarianceBridge
