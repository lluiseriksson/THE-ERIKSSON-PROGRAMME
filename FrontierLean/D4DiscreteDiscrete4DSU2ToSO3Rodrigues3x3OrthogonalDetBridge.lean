/-
  D4DiscreteDiscrete4DSU2ToSO3Rodrigues3x3OrthogonalDetBridge.lean
  Constructive Flagship Bridge #647 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 4-Variable SU(2) → SO(3) Adjoint Double-Cover Rotation Matrix R(w, x, y, z) ∈ M_3(Z):
  (Homogeneous rational SO(3) rotation of norm N = w^2 + x^2 + y^2 + z^2):
  - Exact 3x3 orthogonality: R(q)^T * R(q) = N(q)^2 * I_3 verified on ALL 9 matrix entries!
  - Exact rotation-angle trace identity: Tr(R(q)) = 4 w^2 - N(q)   [= N(q) * (1 + 2 cos θ)]!
  - Exact proper SO(3) determinant: det_3(R(q)) = N(q)^3 ≥ 0  (and Z_2 double-cover kernel R(-q) = R(q))!
-/

namespace D4DiscreteDiscrete4DSU2ToSO3Rodrigues3x3OrthogonalDetBridge

def Rmat (w x y z : Int) : Fin 3 → Fin 3 → Int
  | 0, 0 => w*w + x*x - y*y - z*z | 0, 1 => 2*(x*y - w*z)         | 0, 2 => 2*(x*z + w*y)
  | 1, 0 => 2*(x*y + w*z)         | 1, 1 => w*w - x*x + y*y - z*z | 1, 2 => 2*(y*z - w*x)
  | 2, 0 => 2*(x*z - w*y)         | 2, 1 => 2*(y*z + w*x)         | 2, 2 => w*w - x*x - y*y + z*z

private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

def det3R (w x y z : Int) : Int :=
  let r := Rmat w x y z
  r 0 0 * (r 1 1 * r 2 2 - r 1 2 * r 2 1) -
  r 0 1 * (r 1 0 * r 2 2 - r 1 2 * r 2 0) +
  r 0 2 * (r 1 0 * r 2 1 - r 1 1 * r 2 0)

/-- Theorem 1: Universal 3x3 orthogonality R(q)^T * R(q) = N(q)^2 * I_3 on ALL 9 matrix entries! -/
theorem su2_to_so3_rodrigues_orthogonality_all_9 (w x y z : Int) :
    let n := w * w + x * x + y * y + z * z
    ∀ i j : Fin 3,
      Rmat w x y z 0 i * Rmat w x y z 0 j +
      Rmat w x y z 1 i * Rmat w x y z 1 j +
      Rmat w x y z 2 i * Rmat w x y z 2 j =
      if i = j then n * n else 0 := by
  refine fin3_cases ?_ ?_ ?_ <;>
  · refine fin3_cases ?_ ?_ ?_ <;> (dsimp only [Rmat]; grind)

/-- Theorem 2: Universal rotation trace Tr(R(q)) = 4 w^2 - N(q) & Z_2 double-cover kernel R(-q) = R(q)! -/
theorem su2_to_so3_trace_and_z2_kernel (w x y z : Int) :
    Rmat w x y z 0 0 + Rmat w x y z 1 1 + Rmat w x y z 2 2 =
      4 * w * w - (w * w + x * x + y * y + z * z) ∧
    (∀ i j : Fin 3, Rmat (-w) (-x) (-y) (-z) i j = Rmat w x y z i j) := by
  refine ⟨by dsimp only [Rmat]; grind, ?_⟩
  refine fin3_cases ?_ ?_ ?_ <;>
  · refine fin3_cases ?_ ?_ ?_ <;> (dsimp only [Rmat]; grind)

/-- Theorem 3: Universal proper SO(3) determinant det_3(R(q)) = N(q)^3 ∀ w, x, y, z ∈ Z! -/
theorem su2_to_so3_det_equals_norm_cubed (w x y z : Int) :
    let n := w * w + x * x + y * y + z * z
    det3R w x y z = n * n * n := by
  dsimp only [det3R, Rmat]; grind

end D4DiscreteDiscrete4DSU2ToSO3Rodrigues3x3OrthogonalDetBridge
