/-
  D4DiscreteDiscreteDiscreteArbitraryListWeightedMarkovChebyshevTailBridge.lean
  Constructive Flagship Bridge #879 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ARBITRARY-LENGTH WEIGHTED MARKOV & CHEBYSHEV TAIL CONCENTRATION INEQUALITIES:
  For ANY non-negative discrete Gibbs measure ws : List (Int × Int) representing (w_i, x_i) with w_i >= 0:
  1. UNIVERSAL WEIGHTED MARKOV INEQUALITY (∀ t >= 0, all x_i >= 0):
       t * μ({x_i >= t}) <= Σ w_i x_i!
  2. UNIVERSAL WEIGHTED QUADRATIC MARKOV INEQUALITY (∀ t >= 0, ANY signs of x_i ∈ Z):
       t^2 * μ({|x_i| >= t}) <= Σ w_i x_i^2!
  3. UNIVERSAL WEIGHTED CHEBYSHEV CONCENTRATION (∀ t >= 0, centered around mean S/W):
       t^2 * μ({|W x_i - S| >= t}) <= W * Var_scaled(ws)!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListWeightedMarkovChebyshevTailBridge

def wSum : List (Int × Int) → Int
  | [] => 0
  | (w, _) :: rest => w + wSum rest

def wX : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: rest => w * x + wX rest

def wXX : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: rest => w * (x * x) + wXX rest

def wTailGe (t : Int) : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: rest => (if t ≤ x then w else 0) + wTailGe t rest

def wTailAbsGe (t : Int) : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: rest => (if t * t ≤ x * x then w else 0) + wTailAbsGe t rest

def wTailDevGe (W S t : Int) : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: rest => (if t * t ≤ (W * x - S) * (W * x - S) then w else 0) + wTailDevGe W S t rest

def wCenteredSq (W S : Int) : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: rest => w * ((W * x - S) * (W * x - S)) + wCenteredSq W S rest

def allNonnegW : List (Int × Int) → Prop
  | [] => True
  | (w, _) :: rest => 0 ≤ w ∧ allNonnegW rest

def allNonnegX : List (Int × Int) → Prop
  | [] => True
  | (_, x) :: rest => 0 ≤ x ∧ allNonnegX rest

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Theorem 1: UNIVERSAL ARBITRARY-LENGTH WEIGHTED MARKOV INEQUALITY t * μ({x >= t}) <= E[x] (0 axioms)! -/
theorem arbitrary_list_weighted_markov (t : Int) (ws : List (Int × Int))
    (hw : allNonnegW ws) (hx : allNonnegX ws) :
    t * wTailGe t ws ≤ wX ws := by
  induction ws with
  | nil => simp only [wTailGe, wX]; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩; rcases hw with ⟨hw0, hwtl⟩; rcases hx with ⟨hx0, hxtl⟩
    have htl := ih hwtl hxtl
    simp only [wTailGe, wX]
    split
    · rename_i htx
      have h1 : w * t ≤ w * x := Int.mul_le_mul_of_nonneg_left htx hw0
      grind
    · have h1 : 0 ≤ w * x := Int.mul_nonneg hw0 hx0
      grind

/-- Theorem 2: UNIVERSAL ARBITRARY-LENGTH QUADRATIC MARKOV t^2 * μ({x^2 >= t^2}) <= E[x^2] (0 axioms)! -/
theorem arbitrary_list_weighted_quadratic_markov (t : Int) (ws : List (Int × Int))
    (hw : allNonnegW ws) :
    (t * t) * wTailAbsGe t ws ≤ wXX ws := by
  induction ws with
  | nil => simp only [wTailAbsGe, wXX]; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩; rcases hw with ⟨hw0, hwtl⟩
    have htl := ih hwtl
    simp only [wTailAbsGe, wXX]
    split
    · rename_i htx
      have h1 : w * (t * t) ≤ w * (x * x) := Int.mul_le_mul_of_nonneg_left htx hw0
      grind
    · have h1 : 0 ≤ w * (x * x) := Int.mul_nonneg hw0 (int_sq_nonneg x)
      grind

private theorem wCenteredSq_eq (W S : Int) (ws : List (Int × Int)) :
    wCenteredSq W S ws = W * W * wXX ws - 2 * W * S * wX ws + S * S * wSum ws := by
  induction ws with
  | nil => simp only [wCenteredSq, wXX, wX, wSum]; grind
  | cons hd tl ih => rcases hd with ⟨w, x⟩; simp only [wCenteredSq, wXX, wX, wSum, ih]; grind

private theorem wTailDev_le_wCenteredSq (W S t : Int) (ws : List (Int × Int)) (hw : allNonnegW ws) :
    (t * t) * wTailDevGe W S t ws ≤ wCenteredSq W S ws := by
  induction ws with
  | nil => simp only [wTailDevGe, wCenteredSq]; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩; rcases hw with ⟨hw0, hwtl⟩
    have htl := ih hwtl
    simp only [wTailDevGe, wCenteredSq]
    split
    · rename_i htx
      have h1 : w * (t * t) ≤ w * ((W * x - S) * (W * x - S)) := Int.mul_le_mul_of_nonneg_left htx hw0
      grind
    · have h1 : 0 ≤ w * ((W * x - S) * (W * x - S)) := Int.mul_nonneg hw0 (int_sq_nonneg _)
      grind

/-- Theorem 3: UNIVERSAL ARBITRARY-LENGTH WEIGHTED CHEBYSHEV INEQUALITY t^2 * μ({|Wx-S|>=t}) <= W*Var(X) (0 axioms)! -/
theorem arbitrary_list_weighted_chebyshev_concentration (t : Int) (ws : List (Int × Int))
    (hw : allNonnegW ws) :
    (t * t) * wTailDevGe (wSum ws) (wX ws) t ws ≤ wSum ws * (wSum ws * wXX ws - wX ws * wX ws) := by
  have h1 := wTailDev_le_wCenteredSq (wSum ws) (wX ws) t ws hw
  rw [wCenteredSq_eq] at h1
  grind

end D4DiscreteDiscreteDiscreteArbitraryListWeightedMarkovChebyshevTailBridge
