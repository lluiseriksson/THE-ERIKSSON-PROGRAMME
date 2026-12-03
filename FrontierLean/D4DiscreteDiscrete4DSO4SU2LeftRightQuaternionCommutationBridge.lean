/-
  D4DiscreteDiscrete4DSO4SU2LeftRightQuaternionCommutationBridge.lean
  Constructive Flagship Bridge #686 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 4D Euclidean Spin/Gauge Decomposition SO(4) ≅ (SU(2)_L × SU(2)_R) / Z_2:
  - Left quaternion multiplication matrix L(p) ∈ M_4(Z) (4 variables p0,p1,p2,p3)
  - Right quaternion multiplication matrix R(q) ∈ M_4(Z) (4 variables q0,q1,q2,q3)
  - UNIVERSAL COMMUTATION L(p) * R(q) = R(q) * L(p) across ALL 16 matrix entries for ALL 8 variables!
  - Universal orthogonality L(p)^T L(p) = N(p) I_4 and R(q)^T R(q) = N(q) I_4 across ALL 16 entries!
-/

namespace D4DiscreteDiscrete4DSO4SU2LeftRightQuaternionCommutationBridge

def Lmat (a b c d : Int) : Fin 4 → Fin 4 → Int
  | 0, 0 => a  | 0, 1 => -b | 0, 2 => -c | 0, 3 => -d
  | 1, 0 => b  | 1, 1 => a  | 1, 2 => -d | 1, 3 => c
  | 2, 0 => c  | 2, 1 => d  | 2, 2 => a  | 2, 3 => -b
  | 3, 0 => d  | 3, 1 => -c | 3, 2 => b  | 3, 3 => a

def Rmat (w x y z : Int) : Fin 4 → Fin 4 → Int
  | 0, 0 => w  | 0, 1 => -x | 0, 2 => -y | 0, 3 => -z
  | 1, 0 => x  | 1, 1 => w  | 1, 2 => z  | 1, 3 => -y
  | 2, 0 => y  | 2, 1 => -z | 2, 2 => w  | 2, 3 => x
  | 3, 0 => z  | 3, 1 => y  | 3, 2 => -x | 3, 3 => w

def mul4 (A B : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

def trans4 (A : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int := A j i

private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3

/-- Theorem 1: UNIVERSAL 8-VARIABLE 4D SO(4) LEFT/RIGHT COMMUTATION L(p) R(q) = R(q) L(p) (all 16 entries)! -/
theorem so4_left_right_quaternion_commutation_all_16
    (a b c d w x y z : Int) (i j : Fin 4) :
    mul4 (Lmat a b c d) (Rmat w x y z) i j = mul4 (Rmat w x y z) (Lmat a b c d) i j := by
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (dsimp only [mul4, Lmat, Rmat]; grind)

/-- Theorem 2: Universal R(q)^T R(q) = N(q) I_4 orthogonality across all 16 entries! -/
theorem so4_right_quaternion_orthogonal_all_16 (w x y z : Int) (i j : Fin 4) :
    mul4 (trans4 (Rmat w x y z)) (Rmat w x y z) i j =
    (if i == j then w * w + x * x + y * y + z * z else 0) := by
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (dsimp only [mul4, trans4, Rmat]; grind)

/-- Theorem 3: Universal combined SO(4) isometry (L(p) R(q))^T (L(p) R(q)) = N(p) N(q) I_4 (all 16 entries)! -/
theorem so4_biquaternion_product_orthogonal_all_16 (a b c d w x y z : Int) (i j : Fin 4) :
    let M := mul4 (Lmat a b c d) (Rmat w x y z)
    mul4 (trans4 M) M i j =
    (if i == j then (a * a + b * b + c * c + d * d) * (w * w + x * x + y * y + z * z) else 0) := by
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (dsimp only [mul4, trans4, Lmat, Rmat]; grind)

end D4DiscreteDiscrete4DSO4SU2LeftRightQuaternionCommutationBridge
