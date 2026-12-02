/-
  D4DiscreteHodgeDecompositionDiscreteExteriorBridge.lean
  Constructive Flagship Bridge #167 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact discrete Hodge decomposition & Landau gauge fixing on the 4-cycle C_4:
  - Exact adjointness ⟨d φ, A⟩ = ⟨φ, δ A⟩,
  - Exact orthogonal Hodge decomposition 4 A = A_T_scaled + d(4 φ) with δ(A_T_scaled) = 0,
  - Exact Landau-gauge variational L^2 norm minimization ‖A_T + d φ‖^2 = ‖A_T‖^2 + ‖d φ‖^2,
  - Exact positive semidefiniteness of the discrete 1-form Hodge Laplacian Δ_1 = d δ.
-/

namespace D4DiscreteHodgeDecompositionDiscreteExteriorBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

structure Vec4 where
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int
  deriving DecidableEq

private theorem Vec4.ext {x y : Vec4} (h0 : x.v0 = y.v0) (h1 : x.v1 = y.v1)
    (h2 : x.v2 = y.v2) (h3 : x.v3 = y.v3) : x = y := by
  cases x; cases y; simp only at h0 h1 h2 h3; rw [h0, h1, h2, h3]

def dot4 (x y : Vec4) : Int :=
  x.v0 * y.v0 + x.v1 * y.v1 + x.v2 * y.v2 + x.v3 * y.v3

def normSq4 (x : Vec4) : Int := dot4 x x
def Vec4.add (x y : Vec4) : Vec4 := ⟨x.v0 + y.v0, x.v1 + y.v1, x.v2 + y.v2, x.v3 + y.v3⟩
def Vec4.scale (k : Int) (x : Vec4) : Vec4 := ⟨k * x.v0, k * x.v1, k * x.v2, k * x.v3⟩

def extD (φ : Vec4) : Vec4 :=
  ⟨φ.v1 - φ.v0, φ.v2 - φ.v1, φ.v3 - φ.v2, φ.v0 - φ.v3⟩

def codiff (A : Vec4) : Vec4 :=
  ⟨A.v3 - A.v0, A.v0 - A.v1, A.v1 - A.v2, A.v2 - A.v3⟩

/-- Theorem 1: Exact discrete integration by parts / adjointness ⟨d φ, A⟩ = ⟨φ, δ A⟩. -/
theorem discrete_extD_codiff_adjoint (φ A : Vec4) :
    dot4 (extD φ) A = dot4 φ (codiff A) := by
  cases φ; cases A
  simp only [dot4, extD, codiff, Int.sub_mul, Int.mul_sub]
  omega

def harmonicScaled (A : Vec4) : Vec4 :=
  let s := A.v0 + A.v1 + A.v2 + A.v3
  ⟨s, s, s, s⟩

def landauPotentialScaled (A : Vec4) : Vec4 :=
  ⟨0,
   3 * A.v0 - A.v1 - A.v2 - A.v3,
   2 * A.v0 + 2 * A.v1 - 2 * A.v2 - 2 * A.v3,
   A.v0 + A.v1 + A.v2 - 3 * A.v3⟩

/-- Theorem 2: Exact discrete Hodge decomposition on C_4:
    (a) 4 * A = A_T_scaled + d(4 * φ),
    (b) δ(A_T_scaled) = 0 (Landau gauge condition),
    (c) ⟨A_T_scaled, d(4 * φ)⟩ = 0 (exact L^2 orthogonality). -/
theorem discrete_hodge_decomposition_c4 (A : Vec4) :
    (Vec4.scale 4 A = Vec4.add (harmonicScaled A) (extD (landauPotentialScaled A))) ∧
    (codiff (harmonicScaled A) = ⟨0, 0, 0, 0⟩) ∧
    (dot4 (harmonicScaled A) (extD (landauPotentialScaled A)) = 0) := by
  cases A with
  | mk a0 a1 a2 a3 =>
    constructor
    · apply Vec4.ext <;>
      · simp only [Vec4.scale, Vec4.add, harmonicScaled, extD, landauPotentialScaled]
        omega
    · constructor
      · apply Vec4.ext <;>
        · simp only [codiff, harmonicScaled]
          omega
      · simp only [dot4, harmonicScaled, extD, landauPotentialScaled]
        rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add]
        have hzero :
            (3 * a0 - a1 - a2 - a3 - 0) +
            (2 * a0 + 2 * a1 - 2 * a2 - 2 * a3 - (3 * a0 - a1 - a2 - a3)) +
            (a0 + a1 + a2 - 3 * a3 - (2 * a0 + 2 * a1 - 2 * a2 - 2 * a3)) +
            (0 - (a0 + a1 + a2 - 3 * a3)) = 0 := by omega
        rw [hzero, Int.mul_zero]

private theorem normSq4_add (x y : Vec4) :
    normSq4 (Vec4.add x y) = normSq4 x + 2 * dot4 y x + normSq4 y := by
  cases x with
  | mk x0 x1 x2 x3 =>
    cases y with
    | mk y0 y1 y2 y3 =>
      simp only [normSq4, dot4, Vec4.add, Int.mul_add, Int.add_mul]
      rw [Int.mul_comm x0 y0, Int.mul_comm x1 y1, Int.mul_comm x2 y2, Int.mul_comm x3 y3]
      omega

/-- Theorem 3: Exact Landau-gauge variational norm minimization:
    For ANY Landau-gauge field A_T (δ A_T = 0) and ANY gauge transformation φ,
      ‖A_T + d φ‖^2 = ‖A_T‖^2 + ‖d φ‖^2 >= ‖A_T‖^2. -/
theorem landau_gauge_minimizes_l2_norm (A_T φ : Vec4) (hL : codiff A_T = ⟨0, 0, 0, 0⟩) :
    normSq4 (Vec4.add A_T (extD φ)) = normSq4 A_T + normSq4 (extD φ) ∧
    normSq4 A_T ≤ normSq4 (Vec4.add A_T (extD φ)) := by
  have horth : dot4 (extD φ) A_T = 0 := by
    rw [discrete_extD_codiff_adjoint, hL]
    simp only [dot4, Int.mul_zero, Int.add_zero]
  have hpyth := normSq4_add A_T (extD φ)
  have hnn : 0 ≤ normSq4 (extD φ) := by
    simp only [normSq4, dot4]
    have s0 := sq_nonneg (extD φ).v0
    have s1 := sq_nonneg (extD φ).v1
    have s2 := sq_nonneg (extD φ).v2
    have s3 := sq_nonneg (extD φ).v3
    omega
  exact ⟨by omega, by omega⟩

/-- Theorem 4: Exact positivity of the discrete 1-form Hodge Laplacian Δ_1 = d δ on C_4:
    ⟨A, d(δ A)⟩ = ‖δ A‖^2 >= 0. -/
theorem hodge_laplacian_1form_positive_semidefinite (A : Vec4) :
    dot4 A (extD (codiff A)) = normSq4 (codiff A) ∧ 0 ≤ dot4 A (extD (codiff A)) := by
  have hsym : dot4 A (extD (codiff A)) = dot4 (extD (codiff A)) A := by
    cases A
    simp only [dot4, extD, codiff, Int.mul_comm]
  have heq : dot4 A (extD (codiff A)) = normSq4 (codiff A) := by
    rw [hsym, discrete_extD_codiff_adjoint]
    rfl
  have hnn : 0 ≤ normSq4 (codiff A) := by
    simp only [normSq4, dot4]
    have s0 := sq_nonneg (codiff A).v0
    have s1 := sq_nonneg (codiff A).v1
    have s2 := sq_nonneg (codiff A).v2
    have s3 := sq_nonneg (codiff A).v3
    omega
  exact ⟨heq, by omega⟩

end D4DiscreteHodgeDecompositionDiscreteExteriorBridge
