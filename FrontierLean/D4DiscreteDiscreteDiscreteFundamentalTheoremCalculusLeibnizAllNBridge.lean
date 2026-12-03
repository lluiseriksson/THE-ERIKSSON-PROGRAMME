/-
  D4DiscreteDiscreteDiscreteFundamentalTheoremCalculusLeibnizAllNBridge.lean
  Constructive Flagship Bridge #694 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Discrete Fundamental Theorem of Calculus & Forward-Difference Leibniz Product Rule:
  - Telescoping FTC:  Σ_{k=0}^{n-1} Δf(k) = f(n) - f(0)  ∀ f : Nat → Int, ∀ n ∈ N!
  - Discrete Leibniz: Δ(f * g)(k) = f(k+1) * Δg(k) + Δf(k) * g(k)  ∀ f, g, k!
  - Second-difference flux law: Σ_{k=0}^{n-1} Δ^2 f(k) = Δf(n) - Δf(0)  ∀ f, n!
-/

namespace D4DiscreteDiscreteDiscreteFundamentalTheoremCalculusLeibnizAllNBridge

def fwdDiff (f : Nat → Int) (k : Nat) : Int := f (k + 1) - f k

def sumN (h : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumN h n + h n

/-- Theorem 1: Universal discrete Fundamental Theorem of Calculus Σ_{k=0}^{n-1} Δf(k) = f(n) - f(0) ∀ f, n! -/
theorem discrete_ftc_telescoping_all_n (f : Nat → Int) (n : Nat) :
    sumN (fwdDiff f) n = f n - f 0 := by
  induction n with
  | zero => simp only [sumN]; omega
  | succ m ih => simp only [sumN, fwdDiff]; omega

/-- Theorem 2: Universal discrete Leibniz product rule Δ(f*g)(k) = f(k+1)*Δg(k) + Δf(k)*g(k) ∀ f, g, k! -/
theorem discrete_leibniz_product_rule_all (f g : Nat → Int) (k : Nat) :
    fwdDiff (fun j => f j * g j) k = f (k + 1) * fwdDiff g k + fwdDiff f k * g k := by
  simp only [fwdDiff]; grind

/-- Theorem 3: Universal discrete Gauss divergence / 2nd-difference flux theorem Σ Δ^2 f = Δf(n) - Δf(0) ∀ f, n! -/
theorem discrete_second_difference_flux_all_n (f : Nat → Int) (n : Nat) :
    sumN (fwdDiff (fwdDiff f)) n = fwdDiff f n - fwdDiff f 0 :=
  discrete_ftc_telescoping_all_n (fwdDiff f) n

end D4DiscreteDiscreteDiscreteFundamentalTheoremCalculusLeibnizAllNBridge
