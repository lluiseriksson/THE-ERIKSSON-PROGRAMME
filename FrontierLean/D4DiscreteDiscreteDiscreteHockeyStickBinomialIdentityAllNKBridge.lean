/-
  D4DiscreteDiscreteDiscreteHockeyStickBinomialIdentityAllNKBridge.lean
  Constructive Flagship Bridge #697 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-(n, k) Hockey-Stick Binomial Identity (Constructive Double Induction):
  - Exact diagonal/column sum: Σ_{j=0}^{m} binom(k + j, k) = binom(k + m + 1, k + 1)  ∀ k, m ∈ N!
  - Specializations: k = 1 gives triangular sum Σ (j+1) = binom(m+2, 2);
                     k = 2 gives tetrahedral sum Σ binom(j+2, 2) = binom(m+3, 3)!
-/

namespace D4DiscreteDiscreteDiscreteHockeyStickBinomialIdentityAllNKBridge

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def hockeySum (k : Nat) : Nat → Nat
  | 0 => binom k k
  | m + 1 => hockeySum k m + binom (k + m + 1) k

private theorem binom_diag_one (k : Nat) : binom k k = 1 := by
  induction k with
  | zero => decide
  | succ r ih =>
    have hp : binom (r + 1) (r + 1) = binom r r + binom r (r + 1) := rfl
    have hz : ∀ a b : Nat, a < b → binom a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ x ihx =>
        intro b hb; cases b with
        | zero => omega
        | succ y =>
          have hpp : binom (x + 1) (y + 1) = binom x y + binom x (y + 1) := rfl
          rw [hpp, ihx y (by omega), ihx (y + 1) (by omega)]
    rw [hp, ih, hz r (r + 1) (by omega)]

/-- Theorem 1: UNIVERSAL ALL-(k, m) HOCKEY-STICK IDENTITY Σ_{j=0}^m binom(k+j, k) = binom(k+m+1, k+1)! -/
theorem hockey_stick_binomial_all_km (k m : Nat) :
    hockeySum k m = binom (k + m + 1) (k + 1) := by
  induction m with
  | zero =>
    simp only [hockeySum]
    have h1 : k + 0 + 1 = k + 1 := by omega
    rw [h1, binom_diag_one k, binom_diag_one (k + 1)]
  | succ r ih =>
    have hs : hockeySum k (r + 1) = hockeySum k r + binom (k + r + 1) k := rfl
    have heq : k + (r + 1) + 1 = (k + r + 1) + 1 := by omega
    have hp : binom ((k + r + 1) + 1) (k + 1) = binom (k + r + 1) k + binom (k + r + 1) (k + 1) := rfl
    rw [hs, ih, heq, hp]
    omega

/-- Theorem 2: Exact k = 1 triangular & k = 2 tetrahedral evaluations! -/
theorem hockey_stick_triangular_and_tetrahedral_evals :
    hockeySum 1 9 = 55 ∧ binom 11 2 = 55 ∧
    hockeySum 2 8 = 165 ∧ binom 11 3 = 165 := by
  decide

/-- Theorem 3: Exact k = 0 unit-sum specialization hockeySum 0 m = m + 1 ∀ m ∈ N! -/
theorem hockey_stick_k0_counts_m_plus_1 (m : Nat) :
    hockeySum 0 m = m + 1 := by
  induction m with
  | zero => decide
  | succ r ih =>
    have hs : hockeySum 0 (r + 1) = hockeySum 0 r + binom (0 + r + 1) 0 := rfl
    have hb : binom (0 + r + 1) 0 = 1 := rfl
    rw [hs, ih, hb]

end D4DiscreteDiscreteDiscreteHockeyStickBinomialIdentityAllNKBridge
