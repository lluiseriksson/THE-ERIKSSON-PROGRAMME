/-
  D4DiscreteDiscreteDirichletKernelFejerPositivityBridge.lean
  Constructive Flagship Bridge #314 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Algebraic Fejér Kernel Positivity Bridge (Spectral Reconstruction Without Gibbs Negativity!):
  In exact integer variable t = 2 cos(θ) ∈ [-2, 2], the Chebyshev modes 2 cos(k θ) are:
    c_0 = 1, c_1 = t, c_2 = t^2 - 2, c_3 = t^3 - 3t.
  The Dirichlet partial sums D_n(t) = 1 + Σ_{k=1}^n c_k(t) can go negative (Gibbs overshoot),
  whereas the Cesàro-averaged Fejér kernels F_N(t) = Σ_{n=0}^{N-1} D_n(t) factorize EXACTLY as:
    F_1(t) = 1, F_2(t) = t + 2, F_3(t) = (t + 1)^2, F_4(t) = t^2 (t + 2)
  which are ALL manifestly ≥ 0 for EVERY t ≥ -2!
-/

namespace D4DiscreteDiscreteDirichletKernelFejerPositivityBridge

def dir0 (_ : Int) : Int := 1
def dir1 (t : Int) : Int := 1 + t
def dir2 (t : Int) : Int := 1 + t + (t * t - 2)
def dir3 (t : Int) : Int := 1 + t + (t * t - 2) + (t * t * t - 3 * t)

def fej2 (t : Int) : Int := dir0 t + dir1 t
def fej3 (t : Int) : Int := dir0 t + dir1 t + dir2 t
def fej4 (t : Int) : Int := dir0 t + dir1 t + dir2 t + dir3 t

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h2 h2
    have h4 : (-a) * (-a) = a * a := by grind
    omega

/-- Theorem 1: Exact algebraic factorizations F_2(t) = t + 2, F_3(t) = (t + 1)^2,
    F_4(t) = t^2 (t + 2) for ALL t ∈ Z! -/
theorem fejer_kernels_exact_factorization (t : Int) :
    fej2 t = t + 2 ∧
    fej3 t = (t + 1) * (t + 1) ∧
    fej4 t = (t * t) * (t + 2) := by
  simp only [fej2, fej3, fej4, dir0, dir1, dir2, dir3]
  grind

/-- Theorem 2: Universal non-negativity of ALL Fejér kernels F_2, F_3, F_4 on t ≥ -2 (t = 2 cos θ)! -/
theorem fejer_kernels_universal_positivity (t : Int) (ht : -2 ≤ t) :
    0 ≤ fej2 t ∧ 0 ≤ fej3 t ∧ 0 ≤ fej4 t := by
  have ⟨h2, h3, h4⟩ := fejer_kernels_exact_factorization t
  have hs1 : 0 ≤ (t + 1) * (t + 1) := sq_nonneg (t + 1)
  have hst : 0 ≤ t * t := sq_nonneg t
  have htp : 0 ≤ t + 2 := by omega
  have hp4 : 0 ≤ (t * t) * (t + 2) := Int.mul_nonneg hst htp
  omega

/-- Theorem 3: Exact peak normalization at θ = 0 (t = 2): F_N(2) = N^2 (1, 4, 9, 16)
    vs. Dirichlet Gibbs negativity D_2(0) = -1 < 0 (0 axioms)! -/
theorem fejer_peak_squares_vs_dirichlet_gibbs_negativity :
    dir0 2 = 1 ∧ fej2 2 = 4 ∧ fej3 2 = 9 ∧ fej4 2 = 16 ∧ dir2 0 = -1 := by
  decide

end D4DiscreteDiscreteDirichletKernelFejerPositivityBridge
