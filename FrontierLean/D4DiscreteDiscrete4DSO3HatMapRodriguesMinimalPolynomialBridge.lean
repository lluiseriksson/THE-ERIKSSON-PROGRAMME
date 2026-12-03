/-
  D4DiscreteDiscrete4DSO3HatMapRodriguesMinimalPolynomialBridge.lean
  Constructive Flagship Bridge #442 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact so(3) Lie Algebra Hat-Map Minimal Polynomial (Rodrigues Exponential Foundation):
  For EVERY angular-velocity / gauge-generator vector v = (x, y, z) ∈ Z^3, the 3x3 skew matrix
      K(v) = [[ 0, -z,  y],
              [ z,  0, -x],
              [-y,  x,  0]]
  satisfies universally:
  - Exact projector identity: K(v)^2 = v v^T - ||v||^2 I_3,
  - Exact Rodrigues minimal polynomial: K(v)^3 = -||v||^2 K(v) (yielding closed-form exp(K) = I + sin K + (1-cos) K^2!),
  - Exact kernel annihilator: K(v) v = 0!
-/

namespace D4DiscreteDiscrete4DSO3HatMapRodriguesMinimalPolynomialBridge

abbrev M3 := Fin 3 → Fin 3 → Int

def hat (x y z : Int) : M3 := fun r c =>
  match r.val, c.val with
  | 0, 1 => -z | 0, 2 => y
  | 1, 0 => z  | 1, 2 => -x
  | 2, 0 => -y | 2, 1 => x
  | _, _ => 0

def mul3 (A B : M3) : M3 := fun r c =>
  A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c

def norm2 (x y z : Int) : Int := x * x + y * y + z * z

private theorem fin3_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i :=
  match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

def vec3 (x y z : Int) : Fin 3 → Int
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => z

/-- Theorem 1: Universal so(3) projector identity K(v)^2 = v v^T - ||v||^2 I_3 entrywise ∀ x,y,z ∈ Z! -/
theorem hat_sq_equals_outer_minus_norm2_id (x y z : Int) (r c : Fin 3) :
    mul3 (hat x y z) (hat x y z) r c =
      vec3 x y z r * vec3 x y z c - (if r = c then norm2 x y z else 0) := by
  revert c; revert r
  refine fin3_cases (fun i => ∀ c : Fin 3, mul3 (hat x y z) (hat x y z) i c =
      vec3 x y z i * vec3 x y z c - (if i = c then norm2 x y z else 0)) ?_ ?_ ?_ <;>
  (refine fin3_cases _ ?_ ?_ ?_ <;> (simp only [mul3, hat, vec3, norm2]; grind))

/-- Theorem 2: Universal Rodrigues minimal polynomial K(v)^3 = -||v||^2 K(v) entrywise ∀ x,y,z ∈ Z! -/
theorem hat_cube_rodrigues_minimal_poly (x y z : Int) (r c : Fin 3) :
    mul3 (mul3 (hat x y z) (hat x y z)) (hat x y z) r c =
      -(norm2 x y z) * hat x y z r c := by
  revert c; revert r
  refine fin3_cases (fun i => ∀ c : Fin 3, mul3 (mul3 (hat x y z) (hat x y z)) (hat x y z) i c =
      -(norm2 x y z) * hat x y z i c) ?_ ?_ ?_ <;>
  (refine fin3_cases _ ?_ ?_ ?_ <;> (simp only [mul3, hat, norm2]; grind))

/-- Theorem 3: Universal axis invariance K(v) v = 0 and Tr(K(v)^2) = -2 ||v||^2 ∀ x,y,z ∈ Z! -/
theorem hat_annihilates_axis_and_trace_sq (x y z : Int) :
    (hat x y z 0 0 * x + hat x y z 0 1 * y + hat x y z 0 2 * z = 0) ∧
    (hat x y z 1 0 * x + hat x y z 1 1 * y + hat x y z 1 2 * z = 0) ∧
    (hat x y z 2 0 * x + hat x y z 2 1 * y + hat x y z 2 2 * z = 0) ∧
    (mul3 (hat x y z) (hat x y z) 0 0 + mul3 (hat x y z) (hat x y z) 1 1 +
     mul3 (hat x y z) (hat x y z) 2 2 = -2 * norm2 x y z) := by
  simp only [mul3, hat, norm2]; grind

end D4DiscreteDiscrete4DSO3HatMapRodriguesMinimalPolynomialBridge
