/-
  D4DiscreteDiscreteDiscreteAbelSummationByPartsAllNBridge.lean
  Constructive Flagship Bridge #564 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Discrete Abel Summation-by-Parts Theorem (Constructive Lattice Integration by Parts):
  For ANY two integer-valued sequences a, b : N → Z and ANY upper limit n ∈ N:
  With cumulative partial sum A(k) = Σ_{j=0}^k a(j):
      Σ_{k=0}^n a(k) * b(k) + Σ_{k=0}^{n-1} A(k) * (b(k+1) - b(k)) = A(n) * b(n)   ∀ n ∈ N!
  Plus exact discrete telescoping identity Σ_{k=0}^{n-1} (f(k+1) - f(k)) = f(n) - f(0) ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteAbelSummationByPartsAllNBridge

def partSum (a : Nat → Int) : Nat → Int
  | 0 => a 0
  | n + 1 => partSum a n + a (n + 1)

def dotSum (a b : Nat → Int) : Nat → Int
  | 0 => a 0 * b 0
  | n + 1 => dotSum a b n + a (n + 1) * b (n + 1)

def diffPairSum (a b : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => diffPairSum a b n + partSum a n * (b (n + 1) - b n)

def telescopeSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => telescopeSum f n + (f (n + 1) - f n)

/-- Theorem 1: Universal discrete Abel summation-by-parts identity for ALL sequences a, b and ALL n ∈ N! -/
theorem abel_summation_by_parts_all_n (a b : Nat → Int) (n : Nat) :
    dotSum a b n + diffPairSum a b n = partSum a n * b n := by
  induction n with
  | zero => simp only [dotSum, diffPairSum, partSum]; grind
  | succ m ih =>
    simp only [dotSum, diffPairSum, partSum] at ih ⊢
    grind

/-- Theorem 2: Universal discrete fundamental theorem of calculus (telescoping sum) ∀ f, ∀ n ∈ N! -/
theorem discrete_telescoping_ftc_all_n (f : Nat → Int) (n : Nat) :
    telescopeSum f n = f n - f 0 := by
  induction n with
  | zero => simp only [telescopeSum]; omega
  | succ m ih =>
    simp only [telescopeSum]; omega

/-- Theorem 3: Universal discrete Green/product rule Δ(f g)(k) = f(k+1) Δg(k) + g(k) Δf(k) ∀ f, g, k! -/
theorem discrete_leibniz_product_rule (f g : Nat → Int) (k : Nat) :
    f (k + 1) * g (k + 1) - f k * g k =
    f (k + 1) * (g (k + 1) - g k) + g k * (f (k + 1) - f k) := by
  grind

end D4DiscreteDiscreteDiscreteAbelSummationByPartsAllNBridge
