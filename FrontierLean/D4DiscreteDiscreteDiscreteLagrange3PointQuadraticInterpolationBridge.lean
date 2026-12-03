/-
  D4DiscreteDiscreteDiscreteLagrange3PointQuadraticInterpolationBridge.lean
  Constructive Flagship Bridge #666 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 3-Point Equidistant Lagrange Quadratic Interpolation on {-1, 0, +1} (Partition of Unity):
  With cleared-denominator Lagrange basis polynomials:
    L_{-1}(x) = x(x - 1),   L_0(x) = 2(1 - x^2),   L_{+1}(x) = x(x + 1):
  - Exact partition of unity:  L_{-1}(x) + L_0(x) + L_{+1}(x) = 2  ∀ x ∈ Z!
  - Exact Kronecker delta at nodes {-1, 0, +1}: L_j(k) = 2 δ_{jk}!
  - Exact reproduction of EVERY quadratic polynomial f(x) = a x^2 + b x + c:
      L_{-1}(x) f(-1) + L_0(x) f(0) + L_{+1}(x) f(1) = 2 f(x)  ∀ a, b, c, x ∈ Z!
-/

namespace D4DiscreteDiscreteDiscreteLagrange3PointQuadraticInterpolationBridge

def Lneg (x : Int) : Int := x * (x - 1)
def Lzero (x : Int) : Int := 2 * (1 - x * x)
def Lpos (x : Int) : Int := x * (x + 1)
def quad (a b c x : Int) : Int := a * x * x + b * x + c

/-- Theorem 1: Universal partition of unity L_{-1}(x) + L_0(x) + L_{+1}(x) = 2 ∀ x ∈ Z! -/
theorem lagrange_3pt_partition_of_unity (x : Int) :
    Lneg x + Lzero x + Lpos x = 2 := by
  simp only [Lneg, Lzero, Lpos]; grind

/-- Theorem 2: Exact Kronecker-delta interpolation property at all 3 nodes {-1, 0, +1}! -/
theorem lagrange_3pt_kronecker_delta_at_nodes :
    (Lneg (-1) = 2 ∧ Lzero (-1) = 0 ∧ Lpos (-1) = 0) ∧
    (Lneg 0 = 0 ∧ Lzero 0 = 2 ∧ Lpos 0 = 0) ∧
    (Lneg 1 = 0 ∧ Lzero 1 = 0 ∧ Lpos 1 = 2) := by
  decide

/-- Theorem 3: Universal exact reproduction of EVERY quadratic f(x) = a x^2 + b x + c ∀ a, b, c, x ∈ Z! -/
theorem lagrange_3pt_exact_reproduction_all_quadratics (a b c x : Int) :
    Lneg x * quad a b c (-1) + Lzero x * quad a b c 0 + Lpos x * quad a b c 1 =
    2 * quad a b c x := by
  simp only [Lneg, Lzero, Lpos, quad]; grind

end D4DiscreteDiscreteDiscreteLagrange3PointQuadraticInterpolationBridge
