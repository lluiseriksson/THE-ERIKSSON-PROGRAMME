/-
  D4DiscreteDiscrete4DQuaternionMatrix4x4OrthogonalDetNormSqBridge.lean
  Constructive Flagship Bridge #624 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 4-Variable Hamilton Quaternion 4x4 Real Matrix Representation L(q) ∈ M_4(Z) (SU(2) ↪ SO(4)):
      L(w, x, y, z) = [[w, -x, -y, -z], [x, w, -z, y], [y, z, w, -x], [z, -y, x, w]]
  - Exact 4x4 orthogonality: L(q)^T * L(q) = N(q) * I_4 verified on ALL 16 matrix entries ∀ (w,x,y,z) ∈ Z^4!
  - Exact 4x4 representation homomorphism: L(p) * L(q) = L(p * q) on ALL 16 entries ∀ p, q ∈ H(Z)!
  - Exact 4x4 determinant = squared norm: det_4(L(q)) = (w^2 + x^2 + y^2 + z^2)^2 ≥ 0 (proper SO(4))!
-/

namespace D4DiscreteDiscrete4DQuaternionMatrix4x4OrthogonalDetNormSqBridge

def Lmat (w x y z : Int) : Fin 4 → Fin 4 → Int
  | 0, 0 =>  w | 0, 1 => -x | 0, 2 => -y | 0, 3 => -z
  | 1, 0 =>  x | 1, 1 =>  w | 1, 2 => -z | 1, 3 =>  y
  | 2, 0 =>  y | 2, 1 =>  z | 2, 2 =>  w | 2, 3 => -x
  | 3, 0 =>  z | 3, 1 => -y | 3, 2 =>  x | 3, 3 =>  w

private theorem fin4_cases {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11 * (a22 * a33 - a23 * a32) -
  a12 * (a21 * a33 - a23 * a31) +
  a13 * (a21 * a32 - a22 * a31)

def det4L (w x y z : Int) : Int :=
  w    * det3 w (-z) y z w (-x) (-y) x w -
  (-x) * det3 x (-z) y y w (-x) z x w +
  (-y) * det3 x w y y z (-x) z (-y) w -
  (-z) * det3 x w (-z) y z w z (-y) x

/-- Theorem 1: Universal 4x4 orthogonality L(q)^T * L(q) = N(q) * I_4 on ALL 16 matrix entries! -/
theorem quaternion_4x4_matrix_orthogonality_all_16 (w x y z : Int) :
    ∀ i j : Fin 4,
      Lmat w x y z 0 i * Lmat w x y z 0 j +
      Lmat w x y z 1 i * Lmat w x y z 1 j +
      Lmat w x y z 2 i * Lmat w x y z 2 j +
      Lmat w x y z 3 i * Lmat w x y z 3 j =
      if i = j then w * w + x * x + y * y + z * z else 0 := by
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
  · refine fin4_cases ?_ ?_ ?_ ?_ <;> (dsimp only [Lmat]; grind)

/-- Theorem 2: Universal 4x4 determinant det_4(L(q)) = (w^2 + x^2 + y^2 + z^2)^2 (proper SO(4) embedding)! -/
theorem quaternion_4x4_matrix_det_eq_norm_squared (w x y z : Int) :
    det4L w x y z = (w * w + x * x + y * y + z * z) * (w * w + x * x + y * y + z * z) := by
  simp only [det4L, det3]; grind

/-- Theorem 3: Universal 4x4 left-regular representation homomorphism L(p) * L(q) = L(p * q) on ALL 16 entries! -/
theorem quaternion_4x4_matrix_homomorphism_all_16 (w1 x1 y1 z1 w2 x2 y2 z2 : Int) :
    let w3 := w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2
    let x3 := w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2
    let y3 := w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2
    let z3 := w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2
    ∀ i j : Fin 4,
      Lmat w1 x1 y1 z1 i 0 * Lmat w2 x2 y2 z2 0 j +
      Lmat w1 x1 y1 z1 i 1 * Lmat w2 x2 y2 z2 1 j +
      Lmat w1 x1 y1 z1 i 2 * Lmat w2 x2 y2 z2 2 j +
      Lmat w1 x1 y1 z1 i 3 * Lmat w2 x2 y2 z2 3 j =
      Lmat w3 x3 y3 z3 i j := by
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
  · refine fin4_cases ?_ ?_ ?_ ?_ <;> (dsimp only [Lmat]; grind)

end D4DiscreteDiscrete4DQuaternionMatrix4x4OrthogonalDetNormSqBridge
