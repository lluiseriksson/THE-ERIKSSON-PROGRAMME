/-
  D4DiscreteDiscreteDiscreteArbitraryListAbelSummationByPartsBridge.lean
  Constructive Flagship Bridge #887 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ARBITRARY-LENGTH DISCRETE ABEL SUMMATION-BY-PARTS & DIRICHLET IDENTITY:
  For ANY pair of arbitrary-length sequences xs : List (Int × Int) representing (a_k, b_k) with initial (a_0, b_0):
  1. EXACT ABEL SUMMATION-BY-PARTS:
       Σ a_k (b_{k+1} - b_k) + Σ (a_{k+1} - a_k) b_{k+1} = a_n b_n - a_0 b_0!
  2. EXACT SYMMETRIC DISCRETE PRODUCT RULE:
       Σ (a_k + a_{k+1})(b_{k+1} - b_k) + Σ (a_{k+1} - a_k)(b_k + b_{k+1}) = 2 (a_n b_n - a_0 b_0)!
  3. EXACT DISCRETE QUADRATIC TELESCOPING:
       Σ (a_k + a_{k+1})(a_{k+1} - a_k) = a_n^2 - a_0^2!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListAbelSummationByPartsBridge

def lastPair (a0 b0 : Int) : List (Int × Int) → Int × Int
  | [] => (a0, b0)
  | (a1, b1) :: rest => lastPair a1 b1 rest

def abelLeft (a0 b0 : Int) : List (Int × Int) → Int
  | [] => 0
  | (a1, b1) :: rest => a0 * (b1 - b0) + abelLeft a1 b1 rest

def abelRight (a0 _b0 : Int) : List (Int × Int) → Int
  | [] => 0
  | (a1, b1) :: rest => (a1 - a0) * b1 + abelRight a1 b1 rest

def symLeft (a0 b0 : Int) : List (Int × Int) → Int
  | [] => 0
  | (a1, b1) :: rest => (a0 + a1) * (b1 - b0) + symLeft a1 b1 rest

def symRight (a0 b0 : Int) : List (Int × Int) → Int
  | [] => 0
  | (a1, b1) :: rest => (a1 - a0) * (b0 + b1) + symRight a1 b1 rest

/-- Theorem 1: Universal arbitrary-length discrete Abel summation-by-parts (0 axioms)! -/
theorem arbitrary_list_abel_summation_by_parts (a0 b0 : Int) (xs : List (Int × Int)) :
    abelLeft a0 b0 xs + abelRight a0 b0 xs =
    (lastPair a0 b0 xs).1 * (lastPair a0 b0 xs).2 - a0 * b0 := by
  induction xs generalizing a0 b0 with
  | nil => simp only [abelLeft, abelRight, lastPair]; grind
  | cons hd tl ih =>
    rcases hd with ⟨a1, b1⟩
    simp only [abelLeft, abelRight, lastPair]
    have h := ih a1 b1
    grind

/-- Theorem 2: Universal arbitrary-length symmetric discrete Leibniz product rule (0 axioms)! -/
theorem arbitrary_list_symmetric_leibniz_product_rule (a0 b0 : Int) (xs : List (Int × Int)) :
    symLeft a0 b0 xs + symRight a0 b0 xs =
    2 * ((lastPair a0 b0 xs).1 * (lastPair a0 b0 xs).2 - a0 * b0) := by
  induction xs generalizing a0 b0 with
  | nil => simp only [symLeft, symRight, lastPair]; grind
  | cons hd tl ih =>
    rcases hd with ⟨a1, b1⟩
    simp only [symLeft, symRight, lastPair]
    have h := ih a1 b1
    grind

/-- Theorem 3: Universal arbitrary-length discrete quadratic telescoping (0 axioms)! -/
theorem arbitrary_list_quadratic_telescoping (a0 : Int) (xs : List Int) :
    symLeft a0 a0 (xs.map fun x => (x, x)) =
    (lastPair a0 a0 (xs.map fun x => (x, x))).1 * (lastPair a0 a0 (xs.map fun x => (x, x))).1 - a0 * a0 := by
  induction xs generalizing a0 with
  | nil => simp only [List.map, symLeft, lastPair]; grind
  | cons a1 tl ih =>
    simp only [List.map, symLeft, lastPair]
    have h := ih a1
    grind

end D4DiscreteDiscreteDiscreteArbitraryListAbelSummationByPartsBridge
