/-
  D4DiscreteDiscreteDiscreteAbelSummationByPartsFiniteBridge.lean
  Constructive Flagship Bridge #367 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Discrete Calculus Bridge (Telescoping, Leibniz Rule & All-n Abel Summation by Parts):
  - Exact inductive discrete fundamental theorem of calculus: Σ_{k=0}^{n-1} (f(k+1) - f(k)) = f(n) - f(0),
  - Exact discrete Leibniz product rule: f(k+1)g(k+1) - f(k)g(k) = f(k+1)(g(k+1)-g(k)) + (f(k+1)-f(k))g(k),
  - Exact inductive ALL-n Abel Summation by Parts for ANY functions f, g : N → Z!
-/

namespace D4DiscreteDiscreteDiscreteAbelSummationByPartsFiniteBridge

def sumN (h : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumN h n + h n

/-- Theorem 1: Exact inductive Discrete Fundamental Theorem of Calculus (telescoping sum)
    Σ_{k=0}^{n-1} (f(k+1) - f(k)) = f(n) - f(0) for EVERY f : N → Z and EVERY n ∈ N! -/
theorem discrete_telescoping_all_n (f : Nat → Int) (n : Nat) :
    sumN (fun k => f (k + 1) - f k) n = f n - f 0 := by
  induction n with
  | zero => simp only [sumN]; omega
  | succ m ih => simp only [sumN]; omega

/-- Theorem 2: Exact discrete Leibniz forward-difference product rule! -/
theorem discrete_leibniz_product_rule (f g : Nat → Int) (k : Nat) :
    f (k + 1) * g (k + 1) - f k * g k =
    f (k + 1) * (g (k + 1) - g k) + (f (k + 1) - f k) * g k := by
  grind

/-- Theorem 3: Exact inductive ALL-n Abel Summation by Parts for ANY f, g : N → Z and ANY n ∈ N! -/
theorem discrete_abel_summation_by_parts_all_n (f g : Nat → Int) (n : Nat) :
    sumN (fun k => f (k + 1) * (g (k + 1) - g k)) n +
    sumN (fun k => (f (k + 1) - f k) * g k) n =
    f n * g n - f 0 * g 0 := by
  induction n with
  | zero => simp only [sumN]; omega
  | succ m ih =>
    simp only [sumN]
    have hleib := discrete_leibniz_product_rule f g m
    omega

end D4DiscreteDiscreteDiscreteAbelSummationByPartsFiniteBridge
