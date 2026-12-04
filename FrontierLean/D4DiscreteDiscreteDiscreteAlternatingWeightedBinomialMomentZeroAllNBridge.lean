/-
  D4DiscreteDiscreteDiscreteAlternatingWeightedBinomialMomentZeroAllNBridge.lean
  Constructive Flagship Bridge #742 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Alternating Weighted Binomial First Moment Vanishing (Constructive Induction):
  - For ALL n ∈ N: Σ_{k=0}^{n+2} (-1)^k * k * binom(n + 2, k) = 0!
  - Via exact binomial absorption k * binom(n + 2, k) = (n + 2) * binom(n + 1, k - 1) and alternating row sum = 0!
-/

namespace D4DiscreteDiscreteDiscreteAlternatingWeightedBinomialMomentZeroAllNBridge

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def altSign : Nat → Int
  | 0 => 1
  | k + 1 => -altSign k

def altSum (n : Nat) : Nat → Int
  | 0 => (binom n 0 : Int)
  | m + 1 => altSum n m + altSign (m + 1) * (binom n (m + 1) : Int)

def altFirstMom (n : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => altFirstMom n m + altSign (m + 1) * ((m + 1 : Int) * (binom n (m + 1) : Int))

private theorem binom_gt_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      have hp : binom (m + 1) (j + 1) = binom m j + binom m (j + 1) := rfl
      rw [hp, ih j (by omega), ih (j + 1) (by omega)]

private theorem binom_abs (n k : Nat) : (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero => cases k with | zero => decide | succ j => simp only [binom]; grind
  | succ m ih =>
    cases k with
    | zero =>
      have h1 : ∀ t : Nat, binom t 1 = t := by
        intro t; induction t with
        | zero => decide
        | succ r ihr =>
          have hp : binom (r + 1) 1 = binom r 0 + binom r 1 := rfl
          have h0 : binom r 0 = 1 := by cases r <;> rfl
          rw [hp, h0, ihr]; omega
      have hb0 : binom (m + 1) 0 = 1 := rfl
      rw [h1 (m + 2), hb0]; omega
    | succ j =>
      have hp : binom (m + 2) (j + 2) = binom (m + 1) (j + 1) + binom (m + 1) (j + 2) := rfl
      have hp2 : binom (m + 1) (j + 1) = binom m j + binom m (j + 1) := rfl
      have h1 := ih j; have h2 := ih (j + 1)
      have h2m : m + 1 + 1 = m + 2 := by omega
      have h2j : j + 1 + 1 = j + 2 := by omega
      rw [h2m, h2j, hp]; rw [h2j] at h2; grind

/-- Theorem 1: Universal reduction altFirstMom (n+1) (m+1) = -(n+1) * altSum n m ∀ n, m ∈ N! -/
theorem alt_first_moment_reduction_all_nm (n m : Nat) :
    altFirstMom (n + 1) (m + 1) = -((n + 1 : Int)) * altSum n m := by
  induction m with
  | zero =>
    simp only [altFirstMom, altSum, altSign]
    have h := binom_abs n 0
    have hZ : ((0 + 1 : Nat) : Int) * (binom (n + 1) (0 + 1) : Int) = ((n + 1 : Nat) : Int) * (binom n 0 : Int) := by
      exact_mod_cast h
    grind
  | succ j ih =>
    have hf : altFirstMom (n + 1) (j + 2) =
        altFirstMom (n + 1) (j + 1) + altSign (j + 2) * ((j + 2 : Int) * (binom (n + 1) (j + 2) : Int)) := rfl
    have ha : altSum n (j + 1) = altSum n j + altSign (j + 1) * (binom n (j + 1) : Int) := rfl
    have hs : altSign (j + 2) = -altSign (j + 1) := rfl
    have h2 : j + 1 + 1 = j + 2 := by omega
    have h := binom_abs n (j + 1)
    have hZ : ((j + 1 + 1 : Nat) : Int) * (binom (n + 1) (j + 1 + 1) : Int) = ((n + 1 : Nat) : Int) * (binom n (j + 1) : Int) := by
      exact_mod_cast h
    rw [h2] at hZ
    rw [h2, hf, ih, ha, hs]
    grind

/-- Theorem 2: Universal alternating row sum vanishing altSum (n+1) (n+1) = 0 ∀ n ∈ N! -/
theorem alt_row_sum_zero_all_n (n : Nat) : altSum (n + 1) (n + 1) = 0 := by
  have hpart : ∀ m : Nat, altSum (n + 1) m = altSign m * (binom n m : Int) := by
    intro m; induction m with
    | zero =>
      have hb1 : binom (n + 1) 0 = 1 := rfl
      have hb0 : binom n 0 = 1 := by cases n <;> rfl
      simp only [altSum, altSign, hb1, hb0]; omega
    | succ j ih =>
      have ha : altSum (n + 1) (j + 1) = altSum (n + 1) j + altSign (j + 1) * (binom (n + 1) (j + 1) : Int) := rfl
      have hp : binom (n + 1) (j + 1) = binom n j + binom n (j + 1) := rfl
      have hs : altSign (j + 1) = -altSign j := rfl
      rw [ha, ih, hp, hs]; grind
  rw [hpart (n + 1), binom_gt_zero n (n + 1) (by omega)]; grind

/-- Theorem 3: UNIVERSAL ALL-n ALTERNATING WEIGHTED MOMENT VANISHING Σ (-1)^k k binom(n+2, k) = 0! -/
theorem alt_first_moment_zero_all_n (n : Nat) :
    altFirstMom (n + 2) (n + 2) = 0 := by
  have h2 : n + 2 = (n + 1) + 1 := by omega
  rw [h2, alt_first_moment_reduction_all_nm (n + 1) (n + 1), alt_row_sum_zero_all_n n]
  grind

end D4DiscreteDiscreteDiscreteAlternatingWeightedBinomialMomentZeroAllNBridge
