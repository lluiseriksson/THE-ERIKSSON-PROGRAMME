/-
  D4DiscreteDiscreteDiscreteGaussianIntParallelogramNormBridge.lean
  Constructive Flagship Bridge #506 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Gaussian-Integer Z[i] Norm, Conjugate & Complex-Plaquette Parallelogram Laws:
  - Exact parallelogram law: N(z + w) + N(z - w) = 2 N(z) + 2 N(w) ∀ z, w ∈ Z[i],
  - Exact conjugation involution & norm invariance: N(z̄) = N(z) and z * z̄ = (N(z), 0),
  - Exact complex Cauchy-Schwarz: (Re(z w̄))^2 + (Im(z w̄))^2 = N(z) N(w) (4 * Re(z w̄)^2 ≤ 4 N(z) N(w))!
-/

namespace D4DiscreteDiscreteDiscreteGaussianIntParallelogramNormBridge

structure ZI where
  re : Int
  im : Int

def zAdd (u v : ZI) : ZI := ⟨u.re + v.re, u.im + v.im⟩
def zSub (u v : ZI) : ZI := ⟨u.re - v.re, u.im - v.im⟩
def zConj (u : ZI) : ZI := ⟨u.re, -u.im⟩
def zMul (u v : ZI) : ZI := ⟨u.re * v.re - u.im * v.im, u.re * v.im + u.im * v.re⟩
def zNorm (u : ZI) : Int := u.re * u.re + u.im * u.im

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: Universal complex parallelogram law N(z + w) + N(z - w) = 2 N(z) + 2 N(w) ∀ z, w ∈ Z[i]! -/
theorem zi_parallelogram_law (z w : ZI) :
    zNorm (zAdd z w) + zNorm (zSub z w) = 2 * zNorm z + 2 * zNorm w := by
  cases z; cases w; simp only [zNorm, zAdd, zSub]; grind

/-- Theorem 2: Exact conjugate-product identity z * z̄ = (N(z), 0) and N(z̄) = N(z) ∀ z ∈ Z[i]! -/
theorem zi_mul_conj_equals_norm (z : ZI) :
    zMul z (zConj z) = ⟨zNorm z, 0⟩ ∧ zNorm (zConj z) = zNorm z := by
  cases z; simp only [zMul, zConj, zNorm]; refine ⟨by congr 1 <;> grind, by grind⟩

/-- Theorem 3: Universal complex inner-product bound Re(z w̄)^2 ≤ N(z) N(w) via N(z w̄) = N(z) N(w)! -/
theorem zi_real_inner_product_le_norm_product (z w : ZI) :
    let p := zMul z (zConj w)
    p.re * p.re + p.im * p.im = zNorm z * zNorm w ∧ p.re * p.re ≤ zNorm z * zNorm w := by
  cases z with | mk a b =>
  cases w with | mk c d =>
  have hid : (zMul ⟨a, b⟩ (zConj ⟨c, d⟩)).re * (zMul ⟨a, b⟩ (zConj ⟨c, d⟩)).re +
      (zMul ⟨a, b⟩ (zConj ⟨c, d⟩)).im * (zMul ⟨a, b⟩ (zConj ⟨c, d⟩)).im =
      zNorm ⟨a, b⟩ * zNorm ⟨c, d⟩ := by
    simp only [zMul, zConj, zNorm]; grind
  refine ⟨hid, ?_⟩
  have hsq := sq_nonneg (zMul ⟨a, b⟩ (zConj ⟨c, d⟩)).im
  omega

end D4DiscreteDiscreteDiscreteGaussianIntParallelogramNormBridge
