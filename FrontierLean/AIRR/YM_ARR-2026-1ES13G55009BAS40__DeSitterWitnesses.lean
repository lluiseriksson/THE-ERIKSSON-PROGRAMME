/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1ES13G55009BAS40/
  Paper: The De Sitter Layer-Cake Divergence, the Universal Gumbel Constant 1 - log 2, Petz-Metric Obstructions, and Non-Asymptotic GSL Bounds in Type II Modular Crossed Products
  Source: papers/2026/12/1E/ARR-2026-1ES13G55009BAS40/src/lean/F3B/DeSitterWitnesses.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# F3B.DeSitterWitnesses — Pure-Init Lean 4.36.0 Exact Matrix & Integer Cores
for Theorems 2 and 3
-/

namespace F3B.DeSitterWitnesses

/-- Explicit 4x4 integer matrix (row-major) for zero-axiom kernel verification. -/
structure Mat4 where
  a00 : Int
  a01 : Int
  a02 : Int
  a03 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a13 : Int
  a20 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a30 : Int
  a31 : Int
  a32 : Int
  a33 : Int
  deriving DecidableEq, Repr

/-- Explicit 2x2 integer matrix for partial-trace outputs. -/
structure Mat2 where
  b00 : Int
  b01 : Int
  b10 : Int
  b11 : Int
  deriving DecidableEq, Repr

def Mat4.entry (M : Mat4) (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => M.a00 | 0, 1 => M.a01 | 0, 2 => M.a02 | 0, 3 => M.a03
  | 1, 0 => M.a10 | 1, 1 => M.a11 | 1, 2 => M.a12 | 1, 3 => M.a13
  | 2, 0 => M.a20 | 2, 1 => M.a21 | 2, 2 => M.a22 | 2, 3 => M.a23
  | 3, 0 => M.a30 | 3, 1 => M.a31 | 3, 2 => M.a32 | 3, 3 => M.a33
  | _, _ => 0

def Mat4.ofFn (f : Fin 4 → Fin 4 → Int) : Mat4 :=
  { a00 := f 0 0, a01 := f 0 1, a02 := f 0 2, a03 := f 0 3,
    a10 := f 1 0, a11 := f 1 1, a12 := f 1 2, a13 := f 1 3,
    a20 := f 2 0, a21 := f 2 1, a22 := f 2 2, a23 := f 2 3,
    a30 := f 3 0, a31 := f 3 1, a32 := f 3 2, a33 := f 3 3 }

def Mat4.zero : Mat4 := Mat4.ofFn fun _ _ => 0
def Mat4.one : Mat4 :=
  { a00 := 1, a01 := 0, a02 := 0, a03 := 0,
    a10 := 0, a11 := 1, a12 := 0, a13 := 0,
    a20 := 0, a21 := 0, a22 := 1, a23 := 0,
    a30 := 0, a31 := 0, a32 := 0, a33 := 1 }
def Mat4.add (A B : Mat4) : Mat4 := Mat4.ofFn fun i j => A.entry i j + B.entry i j
def Mat4.sub (A B : Mat4) : Mat4 := Mat4.ofFn fun i j => A.entry i j - B.entry i j
def Mat4.scale (c : Int) (A : Mat4) : Mat4 := Mat4.ofFn fun i j => c * A.entry i j
def Mat4.transpose (A : Mat4) : Mat4 := Mat4.ofFn fun i j => A.entry j i
def Mat4.trace (A : Mat4) : Int := A.a00 + A.a11 + A.a22 + A.a33
def Mat4.mul (A B : Mat4) : Mat4 :=
  Mat4.ofFn fun i j =>
    A.entry i 0 * B.entry 0 j + A.entry i 1 * B.entry 1 j +
    A.entry i 2 * B.entry 2 j + A.entry i 3 * B.entry 3 j

def Mat4.ptraceB (M : Mat4) : Mat2 :=
  { b00 := M.a00 + M.a11, b01 := M.a02 + M.a13,
    b10 := M.a20 + M.a31, b11 := M.a22 + M.a33 }

/-- `X x I_2` in computational basis `{|00>, |01>, |10>, |11>}`. -/
def matXI : Mat4 :=
  { a00 := 0, a01 := 0, a02 := 1, a03 := 0,
    a10 := 0, a11 := 0, a12 := 0, a13 := 1,
    a20 := 1, a21 := 0, a22 := 0, a23 := 0,
    a30 := 0, a31 := 1, a32 := 0, a33 := 0 }

/-- `Z x X` in computational basis `{|00>, |01>, |10>, |11>}`. -/
def matZX : Mat4 :=
  { a00 := 0, a01 := 1, a02 := 0, a03 := 0,
    a10 := 1, a11 := 0, a12 := 0, a13 := 0,
    a20 := 0, a21 := 0, a22 := 0, a23 := -1,
    a30 := 0, a31 := 0, a32 := -1, a33 := 0 }

/-- `2 * U_CNOT = 2 * (P_+ x I_2 + P_- x X)`. -/
def uCnot2 : Mat4 :=
  { a00 := 1, a01 := 1, a02 := 1, a03 := -1,
    a10 := 1, a11 := 1, a12 := -1, a13 := 1,
    a20 := 1, a21 := -1, a22 := 1, a23 := 1,
    a30 := -1, a31 := 1, a32 := 1, a33 := 1 }

/-- `20 * (sig1 x (I_2 / 2))` where `sig1 = diag(4/5, 1/5)`. -/
def sig1Tensor20 : Mat4 :=
  { a00 := 8, a01 := 0, a02 := 0, a03 := 0,
    a10 := 0, a11 := 8, a12 := 0, a13 := 0,
    a20 := 0, a21 := 0, a22 := 2, a23 := 0,
    a30 := 0, a31 := 0, a32 := 0, a33 := 2 }

/-- `20 * (rho1 x (I_2 / 2))` where `rho1 = [[4/5, 2/5], [2/5, 1/5]]`. -/
def rho1Tensor20 : Mat4 :=
  { a00 := 8, a01 := 0, a02 := 4, a03 := 0,
    a10 := 0, a11 := 8, a12 := 0, a13 := 4,
    a20 := 4, a21 := 0, a22 := 2, a23 := 0,
    a30 := 0, a31 := 4, a32 := 0, a33 := 2 }

/-- `20 * sig_AB = 5 I_4 + 3 (Z x X)`. -/
def sigAB20 : Mat4 :=
  Mat4.add (Mat4.scale 5 Mat4.one) (Mat4.scale 3 matZX)

/-- `20 * rho_AB = 5 I_4 + 4 (X x I_2) + 3 (Z x X)`. -/
def rhoAB20 : Mat4 :=
  Mat4.add (Mat4.add (Mat4.scale 5 Mat4.one) (Mat4.scale 4 matXI)) (Mat4.scale 3 matZX)

/-- `2 * P_2 = I_4 + Z x X` (rank-2 spectral projection onto the `2/5`-eigenspace of `sig_AB`). -/
def projP2_2 : Mat4 :=
  Mat4.add Mat4.one matZX

/-- `4 * sig_AB^{-1} = 25 I_4 - 15 (Z x X)`. -/
def sigABInv4 : Mat4 :=
  Mat4.sub (Mat4.scale 25 Mat4.one) (Mat4.scale 15 matZX)

theorem uCnot_symmetric : uCnot2.transpose = uCnot2 := by rfl

theorem uCnot_involution : uCnot2.mul uCnot2 = Mat4.scale 4 Mat4.one := by rfl

theorem pauli_anticommute :
    Mat4.add (matXI.mul matZX) (matZX.mul matXI) = Mat4.zero := by rfl

theorem pythagorean_345_pauli_norm :
    let v := Mat4.add (Mat4.scale 4 matXI) (Mat4.scale 3 matZX)
    v.mul v = Mat4.scale 25 Mat4.one := by rfl

theorem sigmaAB_unitary_eq_pauli :
    (uCnot2.mul sig1Tensor20).mul uCnot2 = Mat4.scale 4 sigAB20 := by rfl

theorem rhoAB_unitary_eq_pauli :
    (uCnot2.mul rho1Tensor20).mul uCnot2 = Mat4.scale 4 rhoAB20 := by rfl

theorem sigmaAB_trace_and_minpoly :
    sigAB20.trace = 20 ∧
    (Mat4.sub sigAB20 (Mat4.scale 8 Mat4.one)).mul
      (Mat4.sub sigAB20 (Mat4.scale 2 Mat4.one)) = Mat4.zero := by
  exact ⟨rfl, rfl⟩

theorem rhoAB_trace_and_minpoly :
    rhoAB20.trace = 20 ∧
    rhoAB20.mul (Mat4.sub rhoAB20 (Mat4.scale 10 Mat4.one)) = Mat4.zero := by
  exact ⟨rfl, rfl⟩

theorem sigmaAB_non_modular_invariant :
    sigAB20.mul matXI ≠ matXI.mul sigAB20 := by decide

theorem ptrace_sigmaAB_eq_maximally_mixed :
    sigAB20.ptraceB = { b00 := 10, b01 := 0, b10 := 0, b11 := 10 } := by rfl

theorem ptrace_rhoAB_eq_pinched :
    rhoAB20.ptraceB = { b00 := 10, b01 := 8, b10 := 8, b11 := 10 } := by rfl

theorem projP2_spectral_and_leading_block :
    projP2_2.mul projP2_2 = Mat4.scale 2 projP2_2 ∧
    sigAB20.mul projP2_2 = Mat4.scale 8 projP2_2 ∧
    (projP2_2.mul rhoAB20).mul projP2_2 = Mat4.scale 16 projP2_2 := by
  exact ⟨rfl, rfl, rfl⟩

theorem relative_density_minpoly_and_trace :
    sigABInv4.mul sigAB20 = Mat4.scale 80 Mat4.one ∧
    let M80 := sigABInv4.mul rhoAB20
    M80.mul M80 = Mat4.scale 160 M80 ∧ M80.trace = 320 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact integer inequality certifying Witness 1 (`r1=4/5, r2=1/5, eps=2/5`):
    `Delta S_sep = (1/10) log(2^4 * 5^10 / 9^9) < 0`. -/
theorem witness1_gsl_violation_int : (2 ^ 4) * (5 ^ 10) < 9 ^ 9 := by decide

/-- Exact integer inequality certifying Witness 2 (`r1=9/10, r2=1/10, eps=3/10`):
    `Delta S_sep = (1/5) log(5^5 / 2^12) < 0`. -/
theorem witness2_gsl_violation_int : 5 ^ 5 < 2 ^ 12 := by decide

/-- Exact integer inequality certifying Witness 3 (interior faithful state `r1=4/5, r2=1/5, eps=3/10`,
    `det(rho3) = 7/100 > 0`): `Delta S_sep = (1/20) log(7^7 * 5^20 / 2^68) < 0`. -/
theorem witness3_faithful_gsl_violation_int : (7 ^ 7) * (5 ^ 20) < 2 ^ 68 := by decide

/-- Cumulative prefix sum `acc + a_0 + ... + a_k` weighted by differences `r_k - r_{k+1}`. -/
def staircaseSum (acc : Int) : List (Int × Int) → Int
  | [] => 0
  | [(r, a)] => r * (acc + a)
  | (r, a) :: (rNext, aNext) :: rest =>
      (r - rNext) * (acc + a) + staircaseSum (acc + a) ((rNext, aNext) :: rest)

/-- Standard dot product `sum_i r_i * a_i`. -/
def dotSum : List (Int × Int) → Int
  | [] => 0
  | (r, a) :: rest => r * a + dotSum rest

/-- Auxiliary telescoping identity with arbitrary initial accumulator `acc`. -/
theorem staircaseSum_eq_acc_plus_dot (acc : Int) :
    ∀ xs : List (Int × Int),
      staircaseSum acc xs =
        (match xs with | [] => 0 | (r0, _) :: _ => r0 * acc) + dotSum xs
  | [] => by simp [staircaseSum, dotSum]
  | [(r, a)] => by
      simp [staircaseSum, dotSum]
      rw [Int.mul_add]
  | (r, a) :: (rNext, aNext) :: rest => by
      simp only [staircaseSum, dotSum]
      have ih := staircaseSum_eq_acc_plus_dot (acc + a) ((rNext, aNext) :: rest)
      rw [ih]
      dsimp only
      simp only [dotSum]
      have h1 : (r - rNext) * (acc + a) = r * acc + r * a - rNext * acc - rNext * a := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add]
        omega
      have h2 : rNext * (acc + a) = rNext * acc + rNext * a := Int.mul_add rNext acc a
      omega

/-- All-dimension telescoping trace normalization for the de Sitter layer-cake divergence. -/
theorem staircase_telescoping_sum (xs : List (Int × Int)) :
    staircaseSum 0 xs = dotSum xs := by
  rw [staircaseSum_eq_acc_plus_dot 0 xs]
  cases xs with
  | nil => simp
  | cons hd tl =>
      cases hd with
      | mk r0 a0 => simp

end F3B.DeSitterWitnesses
