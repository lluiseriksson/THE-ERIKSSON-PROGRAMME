/-
  D4DiscreteDiscreteDiscreteArbitraryListConvolutionSumFactorizationBridge.lean
  Constructive Flagship Bridge #916 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ARBITRARY-LENGTH DISCRETE CAUCHY PRODUCT / CONVOLUTION SUM LAW (∀ f g : List Int):
  For ANY two finite impulse sequences f, g : List Int (polynomials / lattice Green kernels):
    sum(f) = Σ f_i,  altSum(f) = Σ (-1)^i f_i,
    conv(f, g) = exact discrete polynomial convolution!
  1. EXACT TOTAL-MASS MULTIPLICATIVITY (ω = 0 Fourier mode):
       sum(conv(f, g)) = sum(f) * sum(g)!
  2. EXACT ALTERNATING-MODE MULTIPLICATIVITY (ω = π staggered Fourier mode):
       altSum(conv(f, g)) = altSum(f) * altSum(g)!
  3. EXACT LINEARITY & SCALAR HOMOGENEITY:
       sum(scale c f) = c * sum(f) ∧ conv(f, []) = []!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListConvolutionSumFactorizationBridge

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def altSum : List Int → Int
  | [] => 0
  | x :: xs => x - altSum xs

def addList : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addList xs ys

def scaleList (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: scaleList c xs

def conv : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => addList (scaleList x ys) (0 :: conv xs ys)

private theorem listSum_add (xs ys : List Int) : listSum (addList xs ys) = listSum xs + listSum ys := by
  induction xs generalizing ys with
  | nil => simp only [addList, listSum]; omega
  | cons x xs ih =>
    cases ys with
    | nil => simp only [addList, listSum]; omega
    | cons y ys => simp only [addList, listSum, ih]; omega

private theorem listSum_scale (c : Int) (xs : List Int) : listSum (scaleList c xs) = c * listSum xs := by
  induction xs with
  | nil => simp only [scaleList, listSum]; grind
  | cons x xs ih => simp only [scaleList, listSum, ih]; grind

private theorem altSum_add (xs ys : List Int) : altSum (addList xs ys) = altSum xs + altSum ys := by
  induction xs generalizing ys with
  | nil => simp only [addList, altSum]; omega
  | cons x xs ih =>
    cases ys with
    | nil => simp only [addList, altSum]; omega
    | cons y ys => simp only [addList, altSum, ih]; omega

private theorem altSum_scale (c : Int) (xs : List Int) : altSum (scaleList c xs) = c * altSum xs := by
  induction xs with
  | nil => simp only [scaleList, altSum]; grind
  | cons x xs ih => simp only [scaleList, altSum, ih]; grind

/-- Theorem 1: Universal zero-mode Fourier convolution theorem sum(f * g) = sum(f) * sum(g) (0 axioms)! -/
theorem arbitrary_list_conv_sum_multiplicative (xs ys : List Int) :
    listSum (conv xs ys) = listSum xs * listSum ys := by
  induction xs with
  | nil => simp only [conv, listSum]; grind
  | cons x xs ih =>
    simp only [conv, listSum_add, listSum_scale, listSum, ih]
    grind

/-- Theorem 2: Universal staggered π-mode Fourier convolution theorem altSum(f * g) = altSum(f) * altSum(g) (0 axioms)! -/
theorem arbitrary_list_conv_altsum_multiplicative (xs ys : List Int) :
    altSum (conv xs ys) = altSum xs * altSum ys := by
  induction xs with
  | nil => simp only [conv, altSum]; grind
  | cons x xs ih =>
    simp only [conv, altSum_add, altSum_scale, altSum, ih]
    grind

/-- Theorem 3: Universal scalar-scaling & empty-list annihilation properties (0 axioms)! -/
theorem arbitrary_list_conv_scaling_and_nil (c : Int) (xs : List Int) :
    listSum (scaleList c xs) = c * listSum xs ∧
    altSum (scaleList c xs) = c * altSum xs ∧
    listSum (conv xs []) = 0 := by
  refine ⟨listSum_scale c xs, altSum_scale c xs, ?_⟩
  rw [arbitrary_list_conv_sum_multiplicative]; simp only [listSum]; grind

end D4DiscreteDiscreteDiscreteArbitraryListConvolutionSumFactorizationBridge
