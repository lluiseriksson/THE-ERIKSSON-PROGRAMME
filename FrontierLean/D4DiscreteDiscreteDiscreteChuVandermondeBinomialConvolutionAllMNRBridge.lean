/-
  D4DiscreteDiscreteDiscreteChuVandermondeBinomialConvolutionAllMNRBridge.lean
  Constructive Flagship Bridge #687 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-(m, n, r) Chu-Vandermonde Binomial Convolution Identity (Constructive Induction):
  - Universal convolution: Σ_{j=0}^r binom(m, j) * binom(n, r - j) = binom(m + n, r)  ∀ m, n, r ∈ N!
  - Universal specialization m = n: Σ_{j=0}^r binom(n, j) * binom(n, r - j) = binom(2n, r) ∀ n, r ∈ N!
  - Exact central binomial evaluations C(2n, n) for n = 0..5 (1, 2, 6, 20, 70, 252)!
-/

namespace D4DiscreteDiscreteDiscreteChuVandermondeBinomialConvolutionAllMNRBridge

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def conv (m n : Nat) : Nat → Nat → Nat
  | 0, r => binom m 0 * binom n r
  | k + 1, r => conv m n k r + binom m (k + 1) * binom n (r - (k + 1))

private theorem conv_zero_left (n r : Nat) : conv 0 n r r = binom n r := by
  have haux : ∀ k : Nat, conv 0 n k r = binom n r := by
    intro k; induction k with
    | zero => simp only [conv, binom]; omega
    | succ j ih =>
      have hc : conv 0 n (j + 1) r = conv 0 n j r + binom 0 (j + 1) * binom n (r - (j + 1)) := rfl
      have hb : binom 0 (j + 1) = 0 := rfl
      rw [hc, ih, hb]; omega
  exact haux r

private theorem conv_succ_left (m n r : Nat) :
    conv (m + 1) n r r = conv m n r r + (match r with | 0 => 0 | r' + 1 => conv m n r' r') := by
  cases r with
  | zero =>
    simp only [conv, binom]
  | succ r' =>
    have hstep : ∀ k : Nat, k ≤ r' + 1 →
        conv (m + 1) n k (r' + 1) =
        conv m n k (r' + 1) + (match k with | 0 => 0 | k' + 1 => conv m n k' r') := by
      intro k; induction k with
      | zero =>
        intro _; simp only [conv]
        have h1 : binom (m + 1) 0 = 1 := rfl
        have h2 : binom m 0 = 1 := by cases m <;> rfl
        rw [h1, h2]; omega
      | succ k' ih =>
        intro hle
        have h1 : conv (m + 1) n (k' + 1) (r' + 1) =
            conv (m + 1) n k' (r' + 1) + binom (m + 1) (k' + 1) * binom n ((r' + 1) - (k' + 1)) := rfl
        have h2 : conv m n (k' + 1) (r' + 1) =
            conv m n k' (r' + 1) + binom m (k' + 1) * binom n ((r' + 1) - (k' + 1)) := rfl
        have hp : binom (m + 1) (k' + 1) = binom m k' + binom m (k' + 1) := rfl
        have hsub : (r' + 1) - (k' + 1) = r' - k' := by omega
        rw [h1, ih (by omega), h2, hp, hsub]
        cases k' with
        | zero =>
          dsimp only; simp only [conv]; have h0 : r' - 0 = r' := by omega
          rw [h0]; grind
        | succ k'' =>
          dsimp only
          have h3 : conv m n (k'' + 1) r' = conv m n k'' r' + binom m (k'' + 1) * binom n (r' - (k'' + 1)) := rfl
          rw [h3]; grind
    exact hstep (r' + 1) (by omega)

/-- Theorem 1: UNIVERSAL ALL-(m, n, r) CHU-VANDERMONDE CONVOLUTION Σ binom(m,j) binom(n,r-j) = binom(m+n, r)! -/
theorem chu_vandermonde_binomial_convolution_all_mnr (m n r : Nat) :
    conv m n r r = binom (m + n) r := by
  induction m generalizing r with
  | zero =>
    have h0 : 0 + n = n := by omega
    rw [h0]; exact conv_zero_left n r
  | succ k ih =>
    rw [conv_succ_left k n r]
    cases r with
    | zero =>
      dsimp only
      have h1 : k + 1 + n = (k + n) + 1 := by omega
      rw [h1, ih 0]; simp only [binom]
    | succ r' =>
      dsimp only
      have h1 : k + 1 + n = (k + n) + 1 := by omega
      have hp : binom ((k + n) + 1) (r' + 1) = binom (k + n) r' + binom (k + n) (r' + 1) := rfl
      rw [h1, hp, ih (r' + 1), ih r']; omega

/-- Theorem 2: Universal symmetric doubling convolution conv n n r r = binom (2*n) r ∀ n, r ∈ N! -/
theorem chu_vandermonde_symmetric_doubling_all_nr (n r : Nat) :
    conv n n r r = binom (2 * n) r := by
  have h := chu_vandermonde_binomial_convolution_all_mnr n n r
  have h2 : n + n = 2 * n := by omega
  rw [h2] at h; exact h

/-- Theorem 3: Exact central binomial evaluations binom(2n, n) for n = 0..5 (1, 2, 6, 20, 70, 252)! -/
theorem central_binomial_chu_vandermonde_n0_to_n5 :
    conv 0 0 0 0 = 1 ∧ conv 1 1 1 1 = 2 ∧ conv 2 2 2 2 = 6 ∧
    conv 3 3 3 3 = 20 ∧ conv 4 4 4 4 = 70 ∧ conv 5 5 5 5 = 252 := by
  decide

end D4DiscreteDiscreteDiscreteChuVandermondeBinomialConvolutionAllMNRBridge
