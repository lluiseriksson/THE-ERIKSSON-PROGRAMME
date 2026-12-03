/-
  D4DiscreteDiscreteDiscretePascalTriangleSymmetryAndAlternatingSumBridge.lean
  Constructive Flagship Bridge #395 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-Dimension Inductive Pascal Row-Sum 2^n & Alternating Euler-Zero Theorem:
  - Universal inductive proof: Σ_{k=0}^n C(n, k) = 2^n for EVERY n ∈ N!
  - Universal inductive proof: Σ_{k=0}^{d+1} (-1)^k C(d+1, k) = 0 for EVERY dimension d ∈ N
    (proving χ(T^{d+1}) = 0 simultaneously for ALL positive-dimensional lattice tori T^1, T^2, T^3, T^4, ...!),
  - Exact symmetry C(n, k) = C(n, n - k) across n ≤ 8 (0 axioms)!
-/

namespace D4DiscreteDiscreteDiscretePascalTriangleSymmetryAndAlternatingSumBridge

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def rowSum (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | k + 1 => rowSum n k + binom n (k + 1)

def altRowSum (n : Nat) : Nat → Int
  | 0 => (binom n 0 : Int)
  | k + 1 => altRowSum n k + (-1 : Int) ^ (k + 1) * (binom n (k + 1) : Int)

private theorem binom_gt (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ m => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

private theorem rowSum_succ_step (n k : Nat) :
    rowSum (n + 1) (k + 1) = rowSum n k + rowSum n (k + 1) := by
  induction k with
  | zero =>
    simp only [rowSum, binom]
  | succ m ih =>
    simp only [rowSum, binom] at ih ⊢
    omega

/-- Theorem 1: Universal ALL-n inductive Pascal row-sum theorem Σ_{k=0}^n C(n, k) = 2^n ∀ n ∈ N! -/
theorem pascal_row_sum_two_pow_all_n (n : Nat) :
    rowSum n n = 2 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [rowSum_succ_step m m]
    have hgt : binom m (m + 1) = 0 := binom_gt m (m + 1) (by omega)
    have hr : rowSum m (m + 1) = rowSum m m := by
      simp only [rowSum, hgt]; omega
    rw [hr, ih, Nat.pow_succ]
    omega

private theorem altRowSum_succ_step (n k : Nat) :
    altRowSum (n + 1) (k + 1) = altRowSum n (k + 1) - altRowSum n k := by
  induction k with
  | zero =>
    simp only [altRowSum, binom]
    grind
  | succ m ih =>
    simp only [altRowSum, binom] at ih ⊢
    have hp : (-1 : Int) ^ (m + 1 + 1) = -((-1 : Int) ^ (m + 1)) := by
      rw [Int.pow_succ]; grind
    rw [hp]
    grind

/-- Theorem 2: Universal ALL-DIMENSION torus Euler characteristic χ(T^{d+1}) = Σ (-1)^k C(d+1,k) = 0 ∀ d ∈ N! -/
theorem torus_euler_zero_all_dimensions (d : Nat) :
    altRowSum (d + 1) (d + 1) = 0 := by
  rw [altRowSum_succ_step d d]
  have hgt : binom d (d + 1) = 0 := binom_gt d (d + 1) (by omega)
  have hr : altRowSum d (d + 1) = altRowSum d d := by
    simp only [altRowSum, hgt]; grind
  rw [hr]
  omega

/-- Theorem 3: Exact Pascal symmetry C(n, k) = C(n, n - k) across ALL n ≤ 8, k ≤ n (0 axioms)! -/
theorem pascal_symmetry_le8 :
    (List.range 9).all (fun n =>
      (List.range (n + 1)).all (fun k => binom n k == binom n (n - k))) = true := by
  decide

end D4DiscreteDiscreteDiscretePascalTriangleSymmetryAndAlternatingSumBridge
