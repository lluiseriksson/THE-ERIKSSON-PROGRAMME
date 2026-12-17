/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6X01RG9HCM8SDAQN/
  Paper: Sharp Collective Enhancement, Universal Single-Copy Bounds, and Exact All-Regime Nagaoka-Hayashi Separation in Quantum Metrology
  Source: papers/2026/12/6X/ARR-2026-6X01RG9HCM8SDAQN/src/lean/QuantumMetrology/Basic.lean (2026-12-17)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  QuantumMetrology.Basic
  Pure-Init algebraic primitives for finite spectra and Cauchy-Schwarz bounds.
  Zero Mathlib, zero sorry, zero Classical.choice, zero native_decide.
-/

namespace QuantumMetrology

/-- Sum of an integer list. -/
def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

/-- Sum of squares of an integer list. -/
def listSumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + listSumSq xs

/-- Pairwise squared differences for a head element against a tail list. -/
def headPairSqDiff (x : Int) : List Int → Int
  | [] => 0
  | y :: ys => (x - y) * (x - y) + headPairSqDiff x ys

/-- Sum of squared pairwise differences ∑_{a < b} (p_a - p_b)^2. -/
def sumPairSqDiff : List Int → Int
  | [] => 0
  | x :: xs => headPairSqDiff x xs + sumPairSqDiff xs

/-- Integer absolute value as an Int. -/
def intAbs (x : Int) : Int := (x.natAbs : Int)

theorem intAbs_nonneg (x : Int) : 0 ≤ intAbs x := by
  unfold intAbs; omega

theorem intAbs_sq (x : Int) : intAbs x * intAbs x = x * x := by
  unfold intAbs
  exact Int.natAbs_mul_self' x

theorem intAbs_eq_zero_iff (x : Int) : intAbs x = 0 ↔ x = 0 := by
  unfold intAbs
  constructor <;> intro h <;> omega

theorem intAbs_le_of_bounds {x S : Int} (h1 : 0 ≤ x) (h2 : x ≤ S)
    {y : Int} (h3 : 0 ≤ y) (h4 : y ≤ S) : intAbs (x - y) ≤ S := by
  unfold intAbs
  cases h : (x - y) with
  | ofNat n =>
    change (n : Int) ≤ S
    have : (n : Int) = x - y := h.symm
    omega
  | negSucc n =>
    change ((n + 1 : Nat) : Int) ≤ S
    have : Int.negSucc n = x - y := h.symm
    have : -((n + 1 : Nat) : Int) = x - y := by omega
    omega

/-- Pairwise absolute differences ∑_{y ∈ ys} |x - y|. -/
def headPairAbsDiff (x : Int) : List Int → Int
  | [] => 0
  | y :: ys => intAbs (x - y) + headPairAbsDiff x ys

/-- Sum of pairwise absolute differences ∑_{a < b} |p_a - p_b|. -/
def sumPairAbsDiff : List Int → Int
  | [] => 0
  | x :: xs => headPairAbsDiff x xs + sumPairAbsDiff xs

/-- Stability sum ∑_{y ∈ ys} |x - y| * (M - |x - y|). -/
def headStabilitySum (M x : Int) : List Int → Int
  | [] => 0
  | y :: ys => intAbs (x - y) * (M - intAbs (x - y)) + headStabilitySum M x ys

/-- Full stability sum ∑_{a < b} |p_a - p_b| * (M - |p_a - p_b|). -/
def stabilitySum (M : Int) : List Int → Int
  | [] => 0
  | x :: xs => headStabilitySum M x xs + stabilitySum M xs

/-- Predicate: every element of a list equals a fixed value. -/
def allEq (x : Int) : List Int → Prop
  | [] => True
  | y :: ys => x = y ∧ allEq x ys

/-- Predicate: all elements of a list are pairwise equal (uniform spectrum). -/
def allPairsEqual : List Int → Prop
  | [] => True
  | x :: xs => allEq x xs ∧ allPairsEqual xs

/-- Predicate: every element lies in [0, S]. -/
def inRange (S : Int) : List Int → Prop
  | [] => True
  | x :: xs => (0 ≤ x ∧ x ≤ S) ∧ inRange S xs

/-- Fundamental expansion of ∑_{y ∈ ys} (x - y)^2. -/
theorem headPairSqDiff_eq (x : Int) : ∀ ys : List Int,
    headPairSqDiff x ys = (ys.length : Int) * (x * x) - 2 * x * listSum ys + listSumSq ys
  | [] => by simp [headPairSqDiff, listSum, listSumSq]
  | y :: ys => by
    have ih := headPairSqDiff_eq x ys
    simp only [headPairSqDiff, listSum, listSumSq, List.length_cons]
    have hlen : ((ys.length + 1 : Nat) : Int) = (ys.length : Int) + 1 := by omega
    rw [ih, hlen]
    have h1 : (x - y) * (x - y) = x * x - 2 * x * y + y * y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hcomm : y * x = x * y := Int.mul_comm y x
      have hassoc : 2 * x * y = 2 * (x * y) := Int.mul_assoc 2 x y
      omega
    have h2 : ((ys.length : Int) + 1) * (x * x) = (ys.length : Int) * (x * x) + x * x := by
      rw [Int.add_mul, Int.one_mul]
    have h3 : 2 * x * (y + listSum ys) = 2 * x * y + 2 * x * listSum ys := by
      rw [Int.mul_add]
    omega

/-- Exact finite-list Lagrange identity:
    d * (∑ p_a^2) - (∑ p_a)^2 = ∑_{a < b} (p_a - p_b)^2
    for EVERY list ps of length d. -/
theorem lagrange_identity : ∀ ps : List Int,
    (ps.length : Int) * listSumSq ps - listSum ps * listSum ps = sumPairSqDiff ps
  | [] => by simp [listSum, listSumSq, sumPairSqDiff]
  | x :: xs => by
    have ih := lagrange_identity xs
    have hh := headPairSqDiff_eq x xs
    simp only [listSum, listSumSq, sumPairSqDiff, List.length_cons]
    have hlen : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [hlen, hh, ← ih]
    have hmul1 : ((xs.length : Int) + 1) * (x * x + listSumSq xs) =
        (xs.length : Int) * (x * x) + (xs.length : Int) * listSumSq xs + x * x + listSumSq xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul]
      omega
    have hmul2 : (x + listSum xs) * (x + listSum xs) =
        x * x + 2 * x * listSum xs + listSum xs * listSum xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hc : listSum xs * x = x * listSum xs := Int.mul_comm (listSum xs) x
      have hassoc : 2 * x * listSum xs = 2 * (x * listSum xs) := Int.mul_assoc 2 x (listSum xs)
      omega
    omega

/-- Exact decomposition of stabilitySum into linear and quadratic parts. -/
theorem headStabilitySum_eq (M x : Int) : ∀ ys : List Int,
    headStabilitySum M x ys = M * headPairAbsDiff x ys - headPairSqDiff x ys
  | [] => by simp [headStabilitySum, headPairAbsDiff, headPairSqDiff]
  | y :: ys => by
    have ih := headStabilitySum_eq M x ys
    simp only [headStabilitySum, headPairAbsDiff, headPairSqDiff]
    rw [ih]
    have hsq : intAbs (x - y) * intAbs (x - y) = (x - y) * (x - y) := intAbs_sq (x - y)
    have hdist1 : intAbs (x - y) * (M - intAbs (x - y)) =
        intAbs (x - y) * M - intAbs (x - y) * intAbs (x - y) := Int.mul_sub _ _ _
    have hdist2 : M * (intAbs (x - y) + headPairAbsDiff x ys) =
        M * intAbs (x - y) + M * headPairAbsDiff x ys := Int.mul_add _ _ _
    have hc : intAbs (x - y) * M = M * intAbs (x - y) := Int.mul_comm _ _
    omega

theorem stabilitySum_eq (M : Int) : ∀ ps : List Int,
    stabilitySum M ps = M * sumPairAbsDiff ps - sumPairSqDiff ps
  | [] => by simp [stabilitySum, sumPairAbsDiff, sumPairSqDiff]
  | x :: xs => by
    have ih := stabilitySum_eq M xs
    have hh := headStabilitySum_eq M x xs
    simp only [stabilitySum, sumPairAbsDiff, sumPairSqDiff]
    rw [ih, hh, Int.mul_add]
    omega

/-- Nonnegativity of integer squares. -/
theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  match Int.decLe (0 : Int) x with
  | isTrue h => exact Int.mul_nonneg h h
  | isFalse h =>
    have hn : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg hn hn

/-- Exact cleared-denominator 2-term Cauchy-Schwarz / Titu-Engel inequality:
    if x > 0, y > 0, x + y <= s, then s * (a^2 * y + b^2 * x) >= (a + b)^2 * x * y. -/
theorem cauchy_schwarz_two_block {a b x y s : Int}
    (hx : 0 < x) (hy : 0 < y) (hsum : x + y ≤ s) :
    (a + b) * (a + b) * x * y ≤ s * (a * a * y + b * b * x) := by
  have h1 : 0 ≤ (a * y - b * x) * (a * y - b * x) := sq_nonneg (a * y - b * x)
  have h2 : (x + y) * (a * a * y + b * b * x) - (a + b) * (a + b) * x * y =
      (a * y - b * x) * (a * y - b * x) := by
    have t1 : (x + y) * (a * a * y + b * b * x) =
        x * (a * a * y) + x * (b * b * x) + y * (a * a * y) + y * (b * b * x) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have t2 : (a + b) * (a + b) * x * y =
        (a * a + 2 * a * b + b * b) * (x * y) := by
      have hsq : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have hc : b * a = a * b := Int.mul_comm b a
        have hassoc : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
        omega
      rw [hsq, Int.mul_assoc]
    have t3 : (a * a + 2 * a * b + b * b) * (x * y) =
        a * a * (x * y) + (2 * a * b) * (x * y) + b * b * (x * y) := by
      rw [Int.add_mul, Int.add_mul]
    have t4 : (a * y - b * x) * (a * y - b * x) =
        (a * y) * (a * y) - 2 * ((a * y) * (b * x)) + (b * x) * (b * x) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hc : (b * x) * (a * y) = (a * y) * (b * x) := Int.mul_comm _ _
      omega
    have c1 : x * (a * a * y) = a * a * (x * y) := by
      rw [Int.mul_comm x (a * a * y), Int.mul_assoc (a * a) y x, Int.mul_comm y x]
    have c2 : y * (b * b * x) = b * b * (x * y) := by
      rw [Int.mul_comm y (b * b * x), Int.mul_assoc (b * b) x y]
    have c3 : y * (a * a * y) = (a * y) * (a * y) := by
      rw [Int.mul_comm y (a * a * y), Int.mul_assoc a a y, Int.mul_assoc a (a * y) y,
          Int.mul_comm (a * y) y, ← Int.mul_assoc a y (a * y)]
    have c4 : x * (b * b * x) = (b * x) * (b * x) := by
      rw [Int.mul_comm x (b * b * x), Int.mul_assoc b b x, Int.mul_assoc b (b * x) x,
          Int.mul_comm (b * x) x, ← Int.mul_assoc b x (b * x)]
    have c5 : (2 * a * b) * (x * y) = 2 * ((a * y) * (b * x)) := by
      have m1 : (a * y) * (b * x) = (a * b) * (x * y) := by
        rw [Int.mul_assoc a y (b * x), ← Int.mul_assoc y b x, Int.mul_comm y b,
            Int.mul_assoc b y x, Int.mul_comm y x, ← Int.mul_assoc a b (x * y)]
      rw [m1, Int.mul_assoc 2 a b, Int.mul_assoc 2 (a * b) (x * y)]
    omega
  have hnonneg : 0 ≤ a * a * y + b * b * x := by
    have ha : 0 ≤ a * a * y := Int.mul_nonneg (sq_nonneg a) (by omega)
    have hb : 0 ≤ b * b * x := Int.mul_nonneg (sq_nonneg b) (by omega)
    omega
  have hmono : (x + y) * (a * a * y + b * b * x) ≤ s * (a * a * y + b * b * x) :=
    Int.mul_le_mul_of_nonneg_right hsum hnonneg
  omega

end QuantumMetrology
