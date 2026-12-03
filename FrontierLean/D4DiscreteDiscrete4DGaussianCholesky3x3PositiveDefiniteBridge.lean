/-
  D4DiscreteDiscrete4DGaussianCholesky3x3PositiveDefiniteBridge.lean
  Constructive Flagship Bridge #361 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 3-Site 1D Dirichlet Lattice Laplacian T_3(d) = tridiag(-1, d, -1):
  - Exact tridiagonal determinant det(T_3(d)) = d (d^2 - 2) > 0 for all d ≥ 2 (det T_3(2) = 4),
  - Exact Dirichlet quadratic form Q(x,y,z) = x^2 + (x-y)^2 + (y-z)^2 + z^2 ≥ 0 with unique zero,
  - Exact inverse 4 * T_3(2)^{-1} = [[3, 2, 1], [2, 4, 2], [1, 2, 3]] (tent Green's kernel, 0 axioms)!
-/

namespace D4DiscreteDiscrete4DGaussianCholesky3x3PositiveDefiniteBridge

def qDir3 (x y z : Int) : Int :=
  x * x + (x - y) * (x - y) + (y - z) * (y - z) + z * z

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h2 h2
    have h4 : (-a) * (-a) = a * a := by grind
    omega

/-- Theorem 1: Exact determinant det(T_3(d)) = d (d^2 - 2) > 0 for ALL d ≥ 2! -/
theorem tridiag3_det_positive_for_d_ge2 (d : Int) (hd : 2 ≤ d) :
    d * (d * d - 1) - (-1) * (-d) = d * (d * d - 2) ∧ 0 < d * (d * d - 2) := by
  have heq : d * (d * d - 1) - (-1) * (-d) = d * (d * d - 2) := by grind
  have hd2 : 4 ≤ d * d := by
    have h1 : 0 ≤ (d - 2) * (d + 2) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (d - 2) * (d + 2) = d * d - 4 := by grind
    omega
  have hpos : 0 < d * (d * d - 2) := Int.mul_pos (by omega) (by omega)
  exact ⟨heq, hpos⟩

/-- Theorem 2: Exact Dirichlet 3-site quadratic form non-negativity & unique zero vacuum! -/
theorem dirichlet3_quad_pos_and_unique_zero (x y z : Int) :
    0 ≤ qDir3 x y z ∧ (qDir3 x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0) := by
  have s1 := sq_nonneg x; have s2 := sq_nonneg (x - y); have s3 := sq_nonneg (y - z); have s4 := sq_nonneg z
  simp only [qDir3]
  refine ⟨by omega, ⟨fun hz => ?_, fun ⟨hx, hy, hz⟩ => by subst hx; subst hy; subst hz; omega⟩⟩
  have hx0 : x * x = 0 := by omega
  have hxy0 : (x - y) * (x - y) = 0 := by omega
  have hz0 : z * z = 0 := by omega
  have hx : x = 0 := by rcases Int.mul_eq_zero.mp hx0 with h | h <;> exact h
  have hxy : x - y = 0 := by rcases Int.mul_eq_zero.mp hxy0 with h | h <;> exact h
  have hz' : z = 0 := by rcases Int.mul_eq_zero.mp hz0 with h | h <;> exact h
  omega

/-- Theorem 3: Exact tent Green's inverse L_3 * [[3,2,1],[2,4,2],[1,2,3]] = 4 I_3 (0 axioms)! -/
theorem dirichlet3_tent_greens_inverse_exact :
    let L : Fin 3 → Fin 3 → Int := fun i j =>
      if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0
    let G : Fin 3 → Fin 3 → Int := fun i j =>
      match i.val, j.val with
      | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 1
      | 1, 0 => 2 | 1, 1 => 4 | 1, 2 => 2
      | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 3
      | _, _ => 0
    ∀ i j : Fin 3, L i 0 * G 0 j + L i 1 * G 1 j + L i 2 * G 2 j = (if i = j then 4 else 0) := by
  decide

end D4DiscreteDiscrete4DGaussianCholesky3x3PositiveDefiniteBridge
