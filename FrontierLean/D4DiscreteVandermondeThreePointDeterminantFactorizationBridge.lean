/-
  D4DiscreteVandermondeThreePointDeterminantFactorizationBridge.lean
  Constructive Flagship Bridge #293 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 3x3 Vandermonde Determinant Factorization (SU(3) Weyl Haar-Measure Density |Δ|^2):
  - V3(x, y, z) = det [[1, 1, 1], [x, y, z], [x^2, y^2, z^2]] = (y - x) * (z - x) * (z - y),
  - Exact eigenvalue-collision repulsion: if x = y or y = z or x = z, then V3(x, y, z) = 0,
  - Exact strict positivity on the ordered Weyl chamber x < y < z ==> 0 < V3(x, y, z) and 0 < V3^2!
-/

namespace D4DiscreteVandermondeThreePointDeterminantFactorizationBridge

def vand3 (x y z : Int) : Int :=
  (y * (z * z) - z * (y * y)) -
  (x * (z * z) - z * (x * x)) +
  (x * (y * y) - y * (x * x))

/-- Theorem 1: Exact 3x3 Vandermonde determinant factorization:
    det [[1,1,1],[x,y,z],[x^2,y^2,z^2]] = (y - x) * (z - x) * (z - y) for ALL x, y, z ∈ Z! -/
theorem vandermonde3_exact_factorization (x y z : Int) :
    vand3 x y z = (y - x) * (z - x) * (z - y) := by
  simp only [vand3, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  have c : ∀ a b d : Int, a * (b * d) = b * (a * d) := Int.mul_left_comm
  rw [c y z z, c z y y, c x z z, c z x x, c x y y, c y x x]
  rw [Int.mul_comm y x, Int.mul_comm z x, Int.mul_comm z y]
  rw [c y x z, c y x y]
  omega

/-- Theorem 2: Exact Weyl-measure eigenvalue repulsion (collision vanishing):
    whenever any two eigenvalues coincide (x = y ∨ y = z ∨ x = z), vand3 x y z = 0! -/
theorem vandermonde3_eigenvalue_repulsion (x y z : Int)
    (h : x = y ∨ y = z ∨ x = z) :
    vand3 x y z = 0 := by
  rw [vandermonde3_exact_factorization]
  rcases h with hxy | hyz | hxz
  · rw [hxy, Int.sub_self, Int.zero_mul, Int.zero_mul]
  · rw [hyz, Int.sub_self, Int.mul_zero]
  · rw [hxz, Int.sub_self, Int.mul_zero, Int.zero_mul]

/-- Theorem 3: Exact strict positivity of the SU(3) Weyl density inside the open Weyl chamber
    x < y < z: 0 < vand3 x y z AND 0 < (vand3 x y z)^2! -/
theorem vandermonde3_weyl_chamber_strict_pos (x y z : Int) (hxy : x < y) (hyz : y < z) :
    0 < vand3 x y z ∧ 0 < vand3 x y z * vand3 x y z := by
  rw [vandermonde3_exact_factorization]
  have h1 : 0 < (y - x) * (z - x) := Int.mul_pos (by omega) (by omega)
  have h2 : 0 < (y - x) * (z - x) * (z - y) := Int.mul_pos h1 (by omega)
  exact ⟨h2, Int.mul_pos h2 h2⟩

end D4DiscreteVandermondeThreePointDeterminantFactorizationBridge
