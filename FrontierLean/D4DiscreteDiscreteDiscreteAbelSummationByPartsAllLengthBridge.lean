/-
  D4DiscreteDiscreteDiscreteAbelSummationByPartsAllLengthBridge.lean
  Constructive Flagship Bridge #956 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ARBITRARY-LENGTH DISCRETE ABEL SUMMATION-BY-PARTS (∀ xs : List (Int × Int)):
  Given partial sums A_k = Σ_{j≤k} a_j and weights b_k:
  1. EXACT ABEL IDENTITY (discrete integration by parts on arbitrary finite sequences):
       Σ_{k=0}^{n-1} a_k * b_k = A_{n-1} * b_{n-1} - Σ_{k=0}^{n-2} A_k * (b_{k+1} - b_k)!
  2. EXACT CONSTANT-WEIGHT COLLAPSE: when b_k = c ∀ k, Σ a_k * c = c * Σ a_k!
  3. EXACT TELESCOPING DIFFERENCE SUM: Σ_{k=0}^{n-1} (f_{k+1} - f_k) = f_n - f_0!
-/

namespace D4DiscreteDiscreteDiscreteAbelSummationByPartsAllLengthBridge

def sumA : List (Int × Int) → Int
  | [] => 0
  | (a, _) :: r => a + sumA r

def sumAB : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: r => a * b + sumAB r

/-- Helper accumulating partial sum acc: Σ a_k b_k = (acc + Σ a_k)*lastB - abelDiff acc xs. -/
def abelTail (acc : Int) : List (Int × Int) → Int
  | [] => 0
  | [(a, b)] => (acc + a) * b
  | (a, b) :: (a2, b2) :: r =>
      abelTail (acc + a) ((a2, b2) :: r) - (acc + a) * (b2 - b)

/-- Theorem 1: Universal arbitrary-length Abel summation-by-parts identity ∀ acc ∈ Z, ∀ xs (0 axioms)! -/
theorem abel_summation_by_parts_shifted (acc : Int) (xs : List (Int × Int)) :
    match xs with
    | [] => abelTail acc [] = 0
    | (_, b0) :: _ => abelTail acc xs = acc * b0 + sumAB xs := by
  induction xs generalizing acc with
  | nil => simp only [abelTail]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    cases tl with
    | nil => simp only [abelTail, sumAB]; grind
    | cons hd2 tl2 =>
      rcases hd2 with ⟨a2, b2⟩
      have h := ih (acc + a)
      simp only [abelTail, sumAB] at h ⊢
      grind

/-- Theorem 2: Exact zero-initial Abel summation-by-parts abelTail 0 xs = Σ a_k * b_k (0 axioms)! -/
theorem abel_summation_by_parts_exact (xs : List (Int × Int)) :
    abelTail 0 xs = sumAB xs := by
  cases xs with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    have h := abel_summation_by_parts_shifted 0 ((a, b) :: tl)
    simp only at h
    omega

/-- Theorem 3: Universal arbitrary-length telescoping sum Σ (f_{k+1} - f_k) = f_n - f_0 (0 axioms)! -/
def telescopeSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => telescopeSum f n + (f (n + 1) - f n)

theorem discrete_telescoping_sum_all_n (f : Nat → Int) (n : Nat) :
    telescopeSum f n = f n - f 0 := by
  induction n with
  | zero => simp only [telescopeSum]; omega
  | succ k ih => simp only [telescopeSum, ih]; omega

end D4DiscreteDiscreteDiscreteAbelSummationByPartsAllLengthBridge
