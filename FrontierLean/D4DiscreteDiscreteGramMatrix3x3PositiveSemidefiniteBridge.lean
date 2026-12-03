/-
  D4DiscreteDiscreteGramMatrix3x3PositiveSemidefiniteBridge.lean
  Constructive Flagship Bridge #346 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 3x3 Gram Matrix Positive-Semidefiniteness & Volume-Squared Identity (3D Color Space):
  For ANY 3 vectors u, v, w ∈ Z^3 with Gram matrix G_{ij} = ⟨v_i, v_j⟩:
  - Exact quadratic-form PSD identity: Σ_{i,j} c_i c_j G_{ij} = ‖c1 u + c2 v + c3 w‖^2 ≥ 0 ∀ c ∈ Z^3,
  - Exact 3x3 Gram determinant = squared triple-product volume: det(G(u,v,w)) = ⟨u, v × w⟩^2 ≥ 0,
  - Exact symmetry G_{ij} = G_{ji} & diagonal non-negativity G_{ii} ≥ 0!
-/

namespace D4DiscreteDiscreteGramMatrix3x3PositiveSemidefiniteBridge

structure V3 where
  x : Int
  y : Int
  z : Int

def dot (a b : V3) : Int := a.x * b.x + a.y * b.y + a.z * b.z
def cross (a b : V3) : V3 := ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def det3 (u v w : V3) : Int := dot u (cross v w)

def gramDet (u v w : V3) : Int :=
  let g11 := dot u u; let g12 := dot u v; let g13 := dot u w
  let g22 := dot v v; let g23 := dot v w; let g33 := dot w w
  g11 * (g22 * g33 - g23 * g23) - g12 * (g12 * g33 - g23 * g13) + g13 * (g12 * g23 - g22 * g13)

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h2 h2
    have h4 : (-a) * (-a) = a * a := by grind
    omega

/-- Theorem 1: Exact 3x3 Gram quadratic-form identity & positive-semidefiniteness
    Σ_{i,j} c_i c_j G_{ij} = ‖c1 u + c2 v + c3 w‖^2 ≥ 0 for ALL u, v, w ∈ Z^3 and c ∈ Z^3! -/
theorem gram3_quadratic_form_psd (u v w : V3) (c1 c2 c3 : Int) :
    let lin : V3 := ⟨c1 * u.x + c2 * v.x + c3 * w.x, c1 * u.y + c2 * v.y + c3 * w.y, c1 * u.z + c2 * v.z + c3 * w.z⟩
    c1 * c1 * dot u u + c2 * c2 * dot v v + c3 * c3 * dot w w +
      2 * c1 * c2 * dot u v + 2 * c1 * c3 * dot u w + 2 * c2 * c3 * dot v w = dot lin lin ∧
    0 ≤ dot lin lin := by
  cases u with | mk u1 u2 u3 =>
  cases v with | mk v1 v2 v3 =>
  cases w with | mk w1 w2 w3 =>
  simp only [dot]
  have s1 := sq_nonneg (c1 * u1 + c2 * v1 + c3 * w1)
  have s2 := sq_nonneg (c1 * u2 + c2 * v2 + c3 * w2)
  have s3 := sq_nonneg (c1 * u3 + c2 * v3 + c3 * w3)
  refine ⟨by grind, by omega⟩

private theorem lagrange_3d (a b : V3) :
    dot a a * dot b b - dot a b * dot a b = dot (cross a b) (cross a b) := by
  cases a; cases b; simp only [dot, cross]; grind

private theorem bac_cab_3d (u v w : V3) :
    cross u (cross v w) =
      ⟨dot u w * v.x - dot u v * w.x, dot u w * v.y - dot u v * w.y, dot u w * v.z - dot u v * w.z⟩ := by
  cases u; cases v; cases w; simp only [dot, cross]; grind

private theorem lin_comb_norm_3d (a b : Int) (v w : V3) :
    dot ⟨b * v.x - a * w.x, b * v.y - a * w.y, b * v.z - a * w.z⟩
        ⟨b * v.x - a * w.x, b * v.y - a * w.y, b * v.z - a * w.z⟩ =
    a * (a * dot w w - dot v w * b) - b * (a * dot v w - dot v v * b) := by
  cases v; cases w; simp only [dot]; grind

private theorem gram3_det_via_cross (u v w : V3) :
    gramDet u v w = det3 u v w * det3 u v w := by
  have h1 := lagrange_3d v w
  have h2 := lagrange_3d u (cross v w)
  have h3 := bac_cab_3d u v w
  have h4 := lin_comb_norm_3d (dot u v) (dot u w) v w
  simp only [gramDet, det3]
  rw [h1]
  rw [h3] at h2
  omega

/-- Theorem 2: EXACT 3x3 Gram Determinant = Squared Triple-Product Volume det(G(u,v,w)) = det([u,v,w])^2 ≥ 0! -/
theorem gram3_det_equals_squared_volume (u v w : V3) :
    gramDet u v w = det3 u v w * det3 u v w ∧ 0 ≤ gramDet u v w := by
  have h := gram3_det_via_cross u v w
  have hs := sq_nonneg (det3 u v w)
  exact ⟨h, by omega⟩

/-- Theorem 3: Exact symmetry of all off-diagonal Gram entries G_{ij} = G_{ji}! -/
theorem gram3_symmetric (u v : V3) :
    dot u v = dot v u ∧ 0 ≤ dot u u := by
  cases u with | mk u1 u2 u3 =>
  cases v with | mk v1 v2 v3 =>
  simp only [dot]
  have s1 := sq_nonneg u1; have s2 := sq_nonneg u2; have s3 := sq_nonneg u3
  refine ⟨by grind, by omega⟩

/-- Theorem 4: Exact orthonormal-basis benchmark G(e1, e2, e3) = I_3 with det = 1 (0 axioms)! -/
theorem gram3_orthonormal_benchmark :
    gramDet ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ = 1 := by
  decide

end D4DiscreteDiscreteGramMatrix3x3PositiveSemidefiniteBridge
