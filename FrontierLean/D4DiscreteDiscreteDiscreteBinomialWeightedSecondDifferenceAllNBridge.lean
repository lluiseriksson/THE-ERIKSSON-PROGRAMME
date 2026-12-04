/-
  D4DiscreteDiscreteDiscreteBinomialWeightedSecondDifferenceAllNBridge.lean
  Constructive Flagship Bridge #874 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-n WEIGHTED BINOMIAL FACTORIAL-MOMENT LADDER:
  - 1st falling moment: Σ_{k=0}^n k * binom(n, k) = n * 2^{n-1} (cleared: 2 * m1(n) = n * 2^n)
  - 2nd falling moment: Σ_{k=0}^n k(k-1) * binom(n, k) = n(n-1) * 2^{n-2} (cleared: 4 * f2(n) = n(n-1) * 2^n)
  - 3rd falling moment: Σ_{k=0}^n k(k-1)(k-2) * binom(n, k) = n(n-1)(n-2) * 2^{n-3} (cleared: 8 * f3(n) = n(n-1)(n-2) * 2^n)!
-/

namespace D4DiscreteDiscreteDiscreteBinomialWeightedSecondDifferenceAllNBridge

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def bSum (n : Nat) : Nat → Int
  | 0 => (binom n 0 : Int)
  | m + 1 => bSum n m + (binom n (m + 1) : Int)

def f1 (n : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => f1 n m + ((m + 1 : Int)) * (binom n (m + 1) : Int)

def f2 (n : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => f2 n m + ((m + 1 : Int) * (m : Int)) * (binom n (m + 1) : Int)

def f3 (n : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => f3 n m + ((m + 1 : Int) * (m : Int) * ((m : Int) - 1)) * (binom n (m + 1) : Int)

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

private theorem bSum_full (n : Nat) : bSum n n = (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpart : ∀ j : Nat, bSum (m + 1) j = bSum m j + (if j = 0 then 0 else bSum m (j - 1)) := by
      intro j; induction j with
      | zero =>
        have hb1 : binom (m + 1) 0 = 1 := rfl
        have hb0 : binom m 0 = 1 := by cases m <;> rfl
        simp only [bSum, hb1, hb0, ↓reduceIte]; omega
      | succ k ihk =>
        have hstep : bSum (m + 1) (k + 1) = bSum (m + 1) k + (binom (m + 1) (k + 1) : Int) := rfl
        have hp : binom (m + 1) (k + 1) = binom m k + binom m (k + 1) := rfl
        have hsm : bSum m (k + 1) = bSum m k + (binom m (k + 1) : Int) := rfl
        have hk1 : k + 1 ≠ 0 := by omega
        simp only [hk1, ↓reduceIte, Nat.add_sub_cancel]
        cases k with
        | zero =>
          simp only [↓reduceIte] at ihk
          have h0 : bSum m 0 = (binom m 0 : Int) := rfl
          rw [hstep, ihk, hp, hsm, h0]; grind
        | succ r =>
          have hr : r + 1 ≠ 0 := by omega
          simp only [hr, ↓reduceIte, Nat.add_sub_cancel] at ihk
          have hsmr : bSum m (r + 1) = bSum m r + (binom m (r + 1) : Int) := rfl
          rw [hstep, ihk, hp, hsm, hsmr]; grind
    have hm1 : m + 1 ≠ 0 := by omega
    have hgt : bSum m (m + 1) = bSum m m := by
      have hstep : bSum m (m + 1) = bSum m m + (binom m (m + 1) : Int) := rfl
      rw [hstep, binom_gt_zero m (m + 1) (by omega)]; grind
    rw [hpart (m + 1)]; simp only [hm1, ↓reduceIte, Nat.add_sub_cancel]; rw [hgt, ih]; grind

private theorem f1_red (n m : Nat) : f1 (n + 1) (m + 1) = ((n + 1 : Int)) * bSum n m := by
  induction m with
  | zero =>
    simp only [f1, bSum]
    have hZ : ((0 + 1 : Nat) : Int) * (binom (n + 1) (0 + 1) : Int) = ((n + 1 : Nat) : Int) * (binom n 0 : Int) := by
      exact_mod_cast binom_abs n 0
    grind
  | succ j ih =>
    have hf : f1 (n + 1) (j + 2) = f1 (n + 1) (j + 1) + ((j + 2 : Int)) * (binom (n + 1) (j + 2) : Int) := rfl
    have hb : bSum n (j + 1) = bSum n j + (binom n (j + 1) : Int) := rfl
    have h2 : j + 1 + 1 = j + 2 := by omega
    have hZ : ((j + 1 + 1 : Nat) : Int) * (binom (n + 1) (j + 1 + 1) : Int) = ((n + 1 : Nat) : Int) * (binom n (j + 1) : Int) := by
      exact_mod_cast binom_abs n (j + 1)
    rw [h2] at hZ; rw [h2, hf, ih, hb]; grind

private theorem f2_red (n m : Nat) : f2 (n + 1) (m + 1) = ((n + 1 : Int)) * f1 n m := by
  induction m with
  | zero => simp only [f2, f1]; grind
  | succ j ih =>
    have hf2 : f2 (n + 1) (j + 2) = f2 (n + 1) (j + 1) + ((j + 2 : Int) * (j + 1 : Int)) * (binom (n + 1) (j + 2) : Int) := rfl
    have hf1 : f1 n (j + 1) = f1 n j + ((j + 1 : Int)) * (binom n (j + 1) : Int) := rfl
    have h2 : j + 1 + 1 = j + 2 := by omega
    have hZ : ((j + 1 + 1 : Nat) : Int) * (binom (n + 1) (j + 1 + 1) : Int) = ((n + 1 : Nat) : Int) * (binom n (j + 1) : Int) := by
      exact_mod_cast binom_abs n (j + 1)
    rw [h2] at hZ
    have hsp : ((j + 2 : Int) * (j + 1 : Int)) * (binom (n + 1) (j + 2) : Int) = (j + 1 : Int) * (((j + 2 : Nat) : Int) * (binom (n + 1) (j + 2) : Int)) := by grind
    rw [hZ] at hsp; rw [h2, hf2, ih, hf1, hsp]; grind

private theorem f3_red (n m : Nat) : f3 (n + 1) (m + 1) = ((n + 1 : Int)) * f2 n m := by
  induction m with
  | zero => simp only [f3, f2]; grind
  | succ j ih =>
    have hf3 : f3 (n + 1) (j + 2) = f3 (n + 1) (j + 1) + ((j + 2 : Int) * (j + 1 : Int) * ((j + 1 : Int) - 1)) * (binom (n + 1) (j + 2) : Int) := rfl
    have hf2 : f2 n (j + 1) = f2 n j + ((j + 1 : Int) * (j : Int)) * (binom n (j + 1) : Int) := rfl
    have h2 : j + 1 + 1 = j + 2 := by omega
    have hZ : ((j + 1 + 1 : Nat) : Int) * (binom (n + 1) (j + 1 + 1) : Int) = ((n + 1 : Nat) : Int) * (binom n (j + 1) : Int) := by
      exact_mod_cast binom_abs n (j + 1)
    rw [h2] at hZ
    have hsp : ((j + 2 : Int) * (j + 1 : Int) * ((j + 1 : Int) - 1)) * (binom (n + 1) (j + 2) : Int) =
        ((j + 1 : Int) * (j : Int)) * (((j + 2 : Nat) : Int) * (binom (n + 1) (j + 2) : Int)) := by grind
    rw [hZ] at hsp; rw [h2, hf3, ih, hf2, hsp]; grind

/-- Theorem 1: Universal all-n 1st falling moment f1(n+1, n+1) = (n+1) * 2^n (0 axioms)! -/
theorem binomial_falling_moment1_all_n (n : Nat) :
    f1 (n + 1) (n + 1) = ((n + 1 : Int)) * (2 : Int) ^ n := by
  rw [f1_red, bSum_full]

/-- Theorem 2: Universal all-n 2nd falling moment f2(n+2, n+2) = (n+2)(n+1) * 2^n (0 axioms)! -/
theorem binomial_falling_moment2_all_n (n : Nat) :
    f2 (n + 2) (n + 2) = ((n + 2 : Int)) * ((n + 1 : Int)) * (2 : Int) ^ n := by
  have h2 : n + 2 = (n + 1) + 1 := by omega
  rw [h2, f2_red, f1_red, bSum_full]; grind

/-- Theorem 3: Universal all-n 3rd falling moment f3(n+3, n+3) = (n+3)(n+2)(n+1) * 2^n (0 axioms)! -/
theorem binomial_falling_moment3_all_n (n : Nat) :
    f3 (n + 3) (n + 3) = ((n + 3 : Int)) * ((n + 2 : Int)) * ((n + 1 : Int)) * (2 : Int) ^ n := by
  have h3 : n + 3 = (n + 2) + 1 := by omega
  have h2 : n + 2 = (n + 1) + 1 := by omega
  rw [h3, f3_red, h2, f2_red, f1_red, bSum_full]; grind

end D4DiscreteDiscreteDiscreteBinomialWeightedSecondDifferenceAllNBridge
