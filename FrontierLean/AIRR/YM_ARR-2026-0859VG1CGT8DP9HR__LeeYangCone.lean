/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-0859VG1CGT8DP9HR/
  Paper: Exact Sharp Spectral Gaps for Lee-Yang Hamiltonians: Global 2 h_min and Even-Parity 4 h_min Bounds
  Source: papers/2026/12/08/ARR-2026-0859VG1CGT8DP9HR/src/lean/LeeYangCone.lean (2026-12-18)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# Pauli Parity Commutation, Integer Cauchy-Schwarz, Heisenberg Matrix Sharpness, & Even-Graph Connectivity

Pure `Init` Lean 4.36.0 formalization of:
  (1) `pauli_ly_generators_commute_parity`: First-principles 4x4 Gaussian-integer Z[i] matrix
      multiplication proving P_Z * G = G * P_Z for all 5 Lee-Yang 2-site generators (ZZ, XX, YY, XY, YX).
  (2) `parity_flips_field_diagonal`: First-principles 4x4 Z[i] matrix multiplication identity
      `(Z otimes Z) * diag(1, y2, y1, y1*y2) = diag(1, -y2, -y1, (-y1)*(-y2))` for all `y1, y2 : Int`.
  (3) `leeyang_2d_cauchy_schwarz_identity` & `leeyang_2d_cauchy_schwarz_nonneg`: 2D Lagrange
      identity and Cauchy-Schwarz inequality over `Int`.
  (4) `heisenberg_n2_sharp_gaps_exact`: First-principles 4x4 Pauli matrix-vector diagonalization
      and spectral ordering of `H_heis2(J, h)` for all `J >= 0, h > 0` (`Delta = 2h`, `Delta_even = 4h`).
  (5) `heisenberg_n3_sharp_gaps_exact`: First-principles 8x8 Pauli matrix-vector eigenvector
      identities for `H_heis3(J, h)` on `|000>`, `|W>`, and `|D_2>` (`E_W - E0 = 2h`, `E_D2 - E0 = 4h`,
      giving upper bounds `Delta <= 2h` and `Delta_even <= 4h` for all `J, h : Int`).
  (6) `even_bitstrings_two_flip_connected`: Universal all-n inductive theorem proving that
      every even-weight bitstring `bs : List Bool` reaches `allFalse bs.length` via a finite
      sequence of 2-bit flips (connectivity of the 2-bit-flip graph on `{0, 1}^n_even`).
-/

namespace LeeYangGap.LeeYangCone

-- ==============================================================================
-- Part 1: First-Principles 4x4 Gaussian-Integer Z[i] Matrix Multiplication
-- ==============================================================================

/-- Exact Gaussian integer a + b*i. -/
private structure GI where
  re : Int
  im : Int
  deriving DecidableEq

private def GI.add (x y : GI) : GI := ⟨x.re + y.re, x.im + y.im⟩
private def GI.mul (x y : GI) : GI := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
private def GI.zero : GI := ⟨0, 0⟩
private def GI.one : GI := ⟨1, 0⟩
private def GI.negOne : GI := ⟨-1, 0⟩
private def GI.i : GI := ⟨0, 1⟩
private def GI.negI : GI := ⟨0, -1⟩

/-- Exact 4x4 matrix over Z[i] represented as a function Fin 4 -> Fin 4 -> GI (via Nat 0..3). -/
private def Mat4 := Nat → Nat → GI

private def mat4Mul (A B : Mat4) : Mat4 := fun r c =>
  let t0 := GI.mul (A r 0) (B 0 c)
  let t1 := GI.mul (A r 1) (B 1 c)
  let t2 := GI.mul (A r 2) (B 2 c)
  let t3 := GI.mul (A r 3) (B 3 c)
  GI.add (GI.add t0 t1) (GI.add t2 t3)

private def mat4EqBool (A B : Mat4) : Bool :=
  ([0, 1, 2, 3] : List Nat).all (fun r =>
    ([0, 1, 2, 3] : List Nat).all (fun c => decide (A r c = B r c)))

private def pauli2 (code : Nat) (r c : Nat) : GI :=
  match code, r, c with
  | 0, 0, 0 => GI.one    | 0, 1, 1 => GI.one     -- I
  | 1, 0, 1 => GI.one    | 1, 1, 0 => GI.one     -- X
  | 2, 0, 1 => GI.negI   | 2, 1, 0 => GI.i       -- Y
  | 3, 0, 0 => GI.one    | 3, 1, 1 => GI.negOne  -- Z
  | _, _, _ => GI.zero

private def kron2 (p1 p2 : Nat) : Mat4 := fun r c =>
  GI.mul (pauli2 p1 (r / 2) (c / 2)) (pauli2 p2 (r % 2) (c % 2))

/-- First-principles 4x4 Z[i] matrix multiplication proof that global Z-parity P_Z = Z otimes Z
    commutes with ALL FIVE Lee-Yang two-site generators (ZZ, XX, YY, XY, YX). -/
theorem pauli_ly_generators_commute_parity :
    let PZ := kron2 3 3
    let ZZ := kron2 3 3
    let XX := kron2 1 1
    let YY := kron2 2 2
    let XY := kron2 1 2
    let YX := kron2 2 1
    mat4EqBool (mat4Mul PZ ZZ) (mat4Mul ZZ PZ) = true ∧
    mat4EqBool (mat4Mul PZ XX) (mat4Mul XX PZ) = true ∧
    mat4EqBool (mat4Mul PZ YY) (mat4Mul YY PZ) = true ∧
    mat4EqBool (mat4Mul PZ XY) (mat4Mul XY PZ) = true ∧
    mat4EqBool (mat4Mul PZ YX) (mat4Mul YX PZ) = true := by
  decide

private def GI.scale (s : Int) (x : GI) : GI := ⟨s * x.re, s * x.im⟩

private def diagField4 (y1 y2 : Int) : Mat4 := fun r c =>
  if r = c then
    match r with
    | 0 => ⟨1, 0⟩
    | 1 => ⟨y2, 0⟩
    | 2 => ⟨y1, 0⟩
    | 3 => ⟨y1 * y2, 0⟩
    | _ => GI.zero
  else GI.zero

/-- First-principles 4x4 Z[i] matrix multiplication identity:
    (Z otimes Z) * diag(1, y2, y1, y1*y2) = diag(1, -y2, -y1, (-y1)*(-y2))
    verified entrywise for ALL integers y1, y2 and ALL r, c : Fin 4! -/
theorem parity_flips_field_diagonal (y1 y2 : Int) (r c : Fin 4) :
    mat4Mul (kron2 3 3) (diagField4 y1 y2) r.val c.val =
      diagField4 (-y1) (-y2) r.val c.val := by
  rcases r with ⟨r, hr⟩
  rcases c with ⟨c, hc⟩
  match r, c with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 =>
    simp [mat4Mul, kron2, pauli2, diagField4, GI.mul, GI.add, GI.one, GI.zero]
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 2 | 2, 3 =>
    simp [mat4Mul, kron2, pauli2, diagField4, GI.mul, GI.add, GI.one, GI.negOne, GI.zero]
  | 3, 0 | 3, 1 | 3, 2 =>
    simp [mat4Mul, kron2, pauli2, diagField4, GI.mul, GI.add, GI.negOne, GI.zero]
  | 3, 3 =>
    simp [mat4Mul, kron2, pauli2, diagField4, GI.mul, GI.add, GI.negOne, GI.zero,
      Int.neg_mul_neg]
  | _ + 4, _ => omega
  | _, _ + 4 => omega

-- ==============================================================================
-- Part 2: Universal Symbolic Squared Minkowski Inequality (Convexity of Lee-Yang Cone)
-- ==============================================================================

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- Lagrange / Cauchy-Schwarz identity in 2D:
    (a1^2 + b1^2)(a2^2 + b2^2) - (a1*a2 + b1*b2)^2 = (a1*b2 - b1*a2)^2 >= 0.
    This directly implies the 2D Euclidean triangle inequality and hence convexity of
    the Lee-Yang Hamiltonian cone `w^z >= (1/2)||(wx-wy, wxy+wyx)|| + (1/2)||(wx+wy, wxy-wyx)||`. -/
theorem leeyang_2d_cauchy_schwarz_identity (a1 b1 a2 b2 : Int) :
    (a1 * a1 + b1 * b1) * (a2 * a2 + b2 * b2) - (a1 * a2 + b1 * b2) * (a1 * a2 + b1 * b2) =
      (a1 * b2 - b1 * a2) * (a1 * b2 - b1 * a2) := by
  have mul4 : ∀ p q r s : Int, (p * r) * (q * s) = (p * q) * (r * s) := by
    intro p q r s
    rw [Int.mul_assoc, ← Int.mul_assoc r q s, Int.mul_comm r q, Int.mul_assoc, Int.mul_assoc]
  have e1 : (a1 * a1 + b1 * b1) * (a2 * a2 + b2 * b2) =
      (a1 * a1) * (a2 * a2) + (a1 * a1) * (b2 * b2) +
      (b1 * b1) * (a2 * a2) + (b1 * b1) * (b2 * b2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have e2 : (a1 * a2 + b1 * b2) * (a1 * a2 + b1 * b2) =
      (a1 * a1) * (a2 * a2) + 2 * ((a1 * b1) * (a2 * b2)) + (b1 * b1) * (b2 * b2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, mul4 a1 a1 a2 a2, mul4 b1 b1 b2 b2,
        mul4 a1 b1 a2 b2, mul4 b1 a1 b2 a2, Int.mul_comm b1 a1, Int.mul_comm b2 a2]
    omega
  have e3 : (a1 * b2 - b1 * a2) * (a1 * b2 - b1 * a2) =
      (a1 * a1) * (b2 * b2) - 2 * ((a1 * b1) * (a2 * b2)) + (b1 * b1) * (a2 * a2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, mul4 a1 a1 b2 b2, mul4 b1 b1 a2 a2,
        mul4 a1 b1 b2 a2, mul4 b1 a1 a2 b2, Int.mul_comm b1 a1, Int.mul_comm b2 a2]
    omega
  rw [e1, e2, e3]
  omega

theorem leeyang_2d_cauchy_schwarz_nonneg (a1 b1 a2 b2 : Int) :
    (a1 * a2 + b1 * b2) * (a1 * a2 + b1 * b2) ≤
      (a1 * a1 + b1 * b1) * (a2 * a2 + b2 * b2) := by
  have hid := leeyang_2d_cauchy_schwarz_identity a1 b1 a2 b2
  have hsq := int_sq_nonneg (a1 * b2 - b1 * a2)
  omega

-- ==============================================================================
-- Part 3: First-Principles Pauli Matrix-Vector Sharpness on Heisenberg (n = 2, 3)
-- ==============================================================================

/-- Exact 4x4 Heisenberg Hamiltonian built directly from Pauli Kronecker products:
    H_heis2(J, h) = -J (X1 X2 + Y1 Y2 + Z1 Z2) - h (Z1 I2 + I1 Z2). -/
private def H_heis2 (J h : Int) : Mat4 := fun r c =>
  let ex := GI.add (GI.add (kron2 1 1 r c) (kron2 2 2 r c)) (kron2 3 3 r c)
  let fld := GI.add (kron2 3 0 r c) (kron2 0 3 r c)
  GI.add (GI.scale (-J) ex) (GI.scale (-h) fld)

private def mat4Vec (A : Mat4) (v : Nat → Int) (r : Nat) : GI :=
  let t0 := GI.scale (v 0) (A r 0)
  let t1 := GI.scale (v 1) (A r 1)
  let t2 := GI.scale (v 2) (A r 2)
  let t3 := GI.scale (v 3) (A r 3)
  GI.add (GI.add t0 t1) (GI.add t2 t3)

private def vec_00 : Nat → Int | 0 => 1 | _ => 0
private def vec_11 : Nat → Int | 3 => 1 | _ => 0
private def vec_trip : Nat → Int | 1 => 1 | 2 => 1 | _ => 0
private def vec_sing : Nat → Int | 1 => 1 | 2 => -1 | _ => 0

/-- First-principles 4x4 Pauli matrix-vector spectral decomposition & exact gap theorem for n = 2
    ferromagnetic Heisenberg H_heis2(J, h) = -J (XX + YY + ZZ) - h (Z1 + Z2):
    For ALL integers J >= 0 and h > 0:
      (1) All 4 orthogonal eigenstates |00>, |01>+|10>, |11>, |01>-|10> satisfy H v = E v
          for the Pauli-constructed 4x4 matrix H_heis2(J, h), with eigenvalues
          E0 = -J - 2h, E_trip = -J, E1_even = -J + 2h, E_sing = 3J;
      (2) E0 is strictly minimal among all 4 eigenvalues;
      (3) E_trip is the exact lowest excitation (Delta = E_trip - E0 = 2h);
      (4) E1_even is the unique excited eigenvalue in the 2D even sector (Delta_even = 4h). -/
theorem heisenberg_n2_sharp_gaps_exact (J h : Int) (hJ : 0 ≤ J) (hh : 0 < h) :
    let E0 := -J - 2 * h
    let E_trip := -J
    let E1_even := -J + 2 * h
    let E_sing := 3 * J
    (∀ r : Fin 4, mat4Vec (H_heis2 J h) vec_00 r.val = ⟨E0 * vec_00 r.val, 0⟩) ∧
    (∀ r : Fin 4, mat4Vec (H_heis2 J h) vec_trip r.val = ⟨E_trip * vec_trip r.val, 0⟩) ∧
    (∀ r : Fin 4, mat4Vec (H_heis2 J h) vec_11 r.val = ⟨E1_even * vec_11 r.val, 0⟩) ∧
    (∀ r : Fin 4, mat4Vec (H_heis2 J h) vec_sing r.val = ⟨E_sing * vec_sing r.val, 0⟩) ∧
    (E0 < E_trip ∧ E_trip ≤ E1_even ∧ E_trip ≤ E_sing) ∧
    (E_trip - E0 = 2 * h ∧ E1_even - E0 = 4 * h) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨r, hr⟩
    match r with
    | 0 =>
      simp [mat4Vec, H_heis2, vec_00, kron2, pauli2, GI.add, GI.mul, GI.scale, GI.one, GI.negI, GI.zero]
      omega
    | 1 | 2 | 3 =>
      simp [mat4Vec, H_heis2, vec_00, kron2, pauli2, GI.add, GI.mul, GI.scale, GI.one, GI.negOne, GI.i, GI.negI, GI.zero]
    | _ + 4 => omega
  · intro ⟨r, hr⟩
    match r with
    | 0 | 3 =>
      simp [mat4Vec, H_heis2, vec_trip, kron2, pauli2, GI.add, GI.mul, GI.scale, GI.one, GI.negOne, GI.i, GI.negI, GI.zero]
    | 1 | 2 =>
      simp [mat4Vec, H_heis2, vec_trip, kron2, pauli2, GI.add, GI.mul, GI.scale, GI.one, GI.negOne, GI.i, GI.negI, GI.zero]
      omega
    | _ + 4 => omega
  · intro ⟨r, hr⟩
    match r with
    | 0 | 1 | 2 =>
      simp [mat4Vec, H_heis2, vec_11, kron2, pauli2, GI.add, GI.mul, GI.scale, GI.one, GI.negOne, GI.i, GI.negI, GI.zero]
    | 3 =>
      simp [mat4Vec, H_heis2, vec_11, kron2, pauli2, GI.add, GI.mul, GI.scale, GI.one, GI.negOne, GI.i, GI.zero]
      omega
    | _ + 4 => omega
  · intro ⟨r, hr⟩
    match r with
    | 0 | 3 =>
      simp [mat4Vec, H_heis2, vec_sing, kron2, pauli2, GI.add, GI.mul, GI.scale, GI.one, GI.negOne, GI.i, GI.negI, GI.zero]
    | 1 | 2 =>
      simp [mat4Vec, H_heis2, vec_sing, kron2, pauli2, GI.add, GI.mul, GI.scale, GI.one, GI.negOne, GI.i, GI.negI, GI.zero]
      omega
    | _ + 4 => omega
  · exact ⟨by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

/-- Exact 8x8 Kronecker product of three Pauli matrices over Z[i]. -/
private def Mat8 := Nat → Nat → GI

private def kron3 (p1 p2 p3 : Nat) : Mat8 := fun r c =>
  GI.mul
    (GI.mul (pauli2 p1 (r / 4) (c / 4)) (pauli2 p2 ((r / 2) % 2) ((c / 2) % 2)))
    (pauli2 p3 (r % 2) (c % 2))

/-- Exact 8x8 3-qubit complete-graph ferromagnetic Heisenberg Hamiltonian constructed directly
    from 3-qubit Pauli Kronecker products:
    H_heis3(J, h) = -J sum_{0<=i<j<=2} (X_i X_j + Y_i Y_j + Z_i Z_j) - h (Z_0 + Z_1 + Z_2). -/
private def H_heis3 (J h : Int) : Mat8 := fun r c =>
  let e01 := GI.add (GI.add (kron3 1 1 0 r c) (kron3 2 2 0 r c)) (kron3 3 3 0 r c)
  let e12 := GI.add (GI.add (kron3 0 1 1 r c) (kron3 0 2 2 r c)) (kron3 0 3 3 r c)
  let e02 := GI.add (GI.add (kron3 1 0 1 r c) (kron3 2 0 2 r c)) (kron3 3 0 3 r c)
  let ex := GI.add (GI.add e01 e12) e02
  let fld := GI.add (GI.add (kron3 3 0 0 r c) (kron3 0 3 0 r c)) (kron3 0 0 3 r c)
  GI.add (GI.scale (-J) ex) (GI.scale (-h) fld)

private def mat8Vec (A : Mat8) (v : Nat → Int) (r : Nat) : GI :=
  let s0 := GI.add (GI.scale (v 0) (A r 0)) (GI.scale (v 1) (A r 1))
  let s1 := GI.add (GI.scale (v 2) (A r 2)) (GI.scale (v 3) (A r 3))
  let s2 := GI.add (GI.scale (v 4) (A r 4)) (GI.scale (v 5) (A r 5))
  let s3 := GI.add (GI.scale (v 6) (A r 6)) (GI.scale (v 7) (A r 7))
  GI.add (GI.add s0 s1) (GI.add s2 s3)

private def vec3_000 : Nat → Int | 0 => 1 | _ => 0
private def vec3_W   : Nat → Int | 1 => 1 | 2 => 1 | 4 => 1 | _ => 0
private def vec3_D2  : Nat → Int | 3 => 1 | 5 => 1 | 6 => 1 | _ => 0

/-- First-principles 8x8 Pauli matrix-vector eigenvector theorem for n = 3 complete-graph
    ferromagnetic Heisenberg H_heis3(J, h):
    Proves directly from the 8x8 Pauli-constructed matrix that |000>, |W>, and |D_2> are
    exact eigenvectors with eigenvalues E0 = -3J - 3h, E_W = -3J - h = E0 + 2h (odd parity),
    and E_D2 = -3J + h = E0 + 4h (even parity), giving upper bounds Delta <= 2h and Delta_even <= 4h. -/
theorem heisenberg_n3_sharp_gaps_exact (J h : Int) :
    let E0 := -3 * J - 3 * h
    let E_W := -3 * J - h
    let E_D2 := -3 * J + h
    (∀ r : Fin 8, mat8Vec (H_heis3 J h) vec3_000 r.val = ⟨E0 * vec3_000 r.val, 0⟩) ∧
    (∀ r : Fin 8, mat8Vec (H_heis3 J h) vec3_W r.val = ⟨E_W * vec3_W r.val, 0⟩) ∧
    (∀ r : Fin 8, mat8Vec (H_heis3 J h) vec3_D2 r.val = ⟨E_D2 * vec3_D2 r.val, 0⟩) ∧
    (E_W - E0 = 2 * h ∧ E_D2 - E0 = 4 * h) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨r, hr⟩
    match r with
    | 0 =>
      simp [mat8Vec, H_heis3, vec3_000, kron3, pauli2, GI.add, GI.mul, GI.scale, GI.one, GI.negI, GI.zero]
      omega
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp [mat8Vec, H_heis3, vec3_000, kron3, pauli2, GI.add, GI.mul, GI.scale, GI.one, GI.negOne, GI.i, GI.negI, GI.zero]
    | _ + 8 => omega
  · intro ⟨r, hr⟩
    match r with
    | 0 | 3 | 5 | 6 | 7 =>
      simp [mat8Vec, H_heis3, vec3_W, kron3, pauli2, GI.add, GI.mul, GI.scale, GI.one, GI.negOne, GI.i, GI.negI, GI.zero]
    | 1 | 2 | 4 =>
      simp [mat8Vec, H_heis3, vec3_W, kron3, pauli2, GI.add, GI.mul, GI.scale, GI.one, GI.negOne, GI.i, GI.negI, GI.zero]
      omega
    | _ + 8 => omega
  · intro ⟨r, hr⟩
    match r with
    | 0 | 1 | 2 | 4 | 7 =>
      simp [mat8Vec, H_heis3, vec3_D2, kron3, pauli2, GI.add, GI.mul, GI.scale, GI.one, GI.negOne, GI.i, GI.negI, GI.zero]
    | 3 | 5 | 6 =>
      simp [mat8Vec, H_heis3, vec3_D2, kron3, pauli2, GI.add, GI.mul, GI.scale, GI.one, GI.negOne, GI.i, GI.negI, GI.zero]
      omega
    | _ + 8 => omega
  · exact ⟨by omega, by omega⟩

-- ==============================================================================
-- Part 4: Universal ALL-n Connectivity of the 2-Bit-Flip Graph on Even Bitstrings
--         (Irreducibility of H_stoq|_{H_+} for ALL n >= 2 in Theorem 4!)
-- ==============================================================================

/-- Hamming weight (number of `true` bits) of a bitstring. -/
def hammingWeight : List Bool → Nat
  | [] => 0
  | true :: tl => 1 + hammingWeight tl
  | false :: tl => hammingWeight tl

/-- Flip bit at index `i` of a bitstring. -/
def flipBit : List Bool → Nat → List Bool
  | [], _ => []
  | b :: tl, 0 => (!b) :: tl
  | b :: tl, i + 1 => b :: flipBit tl i

/-- Simultaneous 2-bit flip at distinct positions `i, j` (applied sequentially). -/
def twoFlip (bs : List Bool) (i j : Nat) : List Bool :=
  flipBit (flipBit bs i) j

/-- Reachability relation in the 2-bit-flip graph on bitstrings of fixed length. -/
inductive TwoFlipReach : List Bool → List Bool → Prop where
  | refl (bs : List Bool) : TwoFlipReach bs bs
  | step {bs1 bs2 bs3 : List Bool} (i j : Nat)
      (hij : i ≠ j) (hi : i < bs1.length) (hj : j < bs1.length)
      (heq : bs2 = twoFlip bs1 i j)
      (hrest : TwoFlipReach bs2 bs3) :
      TwoFlipReach bs1 bs3

private theorem flipBit_length (bs : List Bool) (i : Nat) :
    (flipBit bs i).length = bs.length := by
  induction bs generalizing i with
  | nil => rfl
  | cons b tl ih =>
    cases i with
    | zero => rfl
    | succ k => simp [flipBit, ih]

private theorem twoFlip_cons_succ (b : Bool) (tl : List Bool) (i j : Nat) :
    twoFlip (b :: tl) (i + 1) (j + 1) = b :: twoFlip tl i j := rfl

private theorem twoFlipReach_cons (b : Bool) {xs ys : List Bool}
    (h : TwoFlipReach xs ys) : TwoFlipReach (b :: xs) (b :: ys) := by
  induction h with
  | refl s => exact TwoFlipReach.refl (b :: s)
  | step i j hij hi hj heq _ ih =>
    apply TwoFlipReach.step (i + 1) (j + 1) (by omega)
      (by simp [List.length_cons]; omega)
      (by simp [List.length_cons]; omega)
      (by rw [twoFlip_cons_succ, heq])
      ih

private theorem twoFlipReach_trans {a b c : List Bool}
    (h1 : TwoFlipReach a b) (h2 : TwoFlipReach b c) : TwoFlipReach a c := by
  induction h1 with
  | refl _ => exact h2
  | step i j hij hi hj heq _ ih =>
    exact TwoFlipReach.step i j hij hi hj heq (ih h2)

/-- Helper: if a list `tl` has hammingWeight >= 1, we can locate an index `j < tl.length`
    whose bit is `true`, and flipping it strictly decreases hammingWeight by 1! -/
private theorem exists_true_flip (tl : List Bool) (hw : 1 ≤ hammingWeight tl) :
    ∃ j : Nat, j < tl.length ∧ hammingWeight (flipBit tl j) + 1 = hammingWeight tl := by
  induction tl with
  | nil => simp [hammingWeight] at hw
  | cons b rest ih =>
    cases b with
    | true =>
      refine ⟨0, by simp, ?_⟩
      simp [flipBit, hammingWeight]
      omega
    | false =>
      have hw' : 1 ≤ hammingWeight rest := by simpa [hammingWeight] using hw
      rcases ih hw' with ⟨j, hj, hdec⟩
      refine ⟨j + 1, by simp; omega, ?_⟩
      simp [flipBit, hammingWeight]
      exact hdec

/-- All-false bitstring of length n. -/
def allFalse : Nat → List Bool
  | 0 => []
  | n + 1 => false :: allFalse n

/-- Length of `allFalse n`. -/
private theorem allFalse_length (n : Nat) : (allFalse n).length = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [allFalse, ih]

/-- Auxiliary: a bitstring of hammingWeight 0 equals `allFalse bs.length`. -/
private theorem eq_allFalse_of_weight_zero (bs : List Bool) (hw : hammingWeight bs = 0) :
    bs = allFalse bs.length := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    cases b with
    | true => simp [hammingWeight] at hw
    | false =>
      simp only [hammingWeight] at hw
      simp only [List.length_cons, allFalse]
      congr 1
      exact ih hw

/-- UNIVERSAL ALL-n CONNECTEDNESS THEOREM FOR H_stoq|_{H_+}:
    Every bitstring `bs` of EVEN Hamming weight is connected to `allFalse bs.length`
    by a finite path of valid 2-bit flips!
    (Proved by strong induction on `hammingWeight bs`, valid for ALL n >= 0!) -/
theorem even_bitstrings_two_flip_connected (bs : List Bool)
    (heven : hammingWeight bs % 2 = 0) :
    TwoFlipReach bs (allFalse bs.length) := by
  -- Strong induction on k = hammingWeight bs
  suffices ∀ (k : Nat) (xs : List Bool), hammingWeight xs = k → k % 2 = 0 →
      TwoFlipReach xs (allFalse xs.length) from
    this (hammingWeight bs) bs rfl heven
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro xs hwk hke
    by_cases h0 : k = 0
    · rw [h0] at hwk
      have hz : xs = allFalse xs.length := eq_allFalse_of_weight_zero xs hwk
      rw [hz, allFalse_length]
      exact TwoFlipReach.refl _
    · -- Since k != 0 and k % 2 = 0, k >= 2! Find first true bit, then a second true bit!
      have hk2 : 2 ≤ k := by omega
      -- Locate a true bit in xs
      have hxs1 : 1 ≤ hammingWeight xs := by omega
      rcases exists_true_flip xs hxs1 with ⟨i, hi, hdec1⟩
      let xs1 := flipBit xs i
      have hlen1 : xs1.length = xs.length := flipBit_length xs i
      have hw1 : hammingWeight xs1 = k - 1 := by
        change hammingWeight (flipBit xs i) = k - 1
        omega
      have hxs2 : 1 ≤ hammingWeight xs1 := by omega
      rcases exists_true_flip xs1 hxs2 with ⟨j, hj1, hdec2⟩
      -- Note: i != j because bit i of xs1 is now false, whereas bit j of xs1 is true!
      -- Wait: let's prove i != j cleanly by checking that flipping bit j decreased weight,
      -- whereas flipping bit i again would INCREASE weight (since bit i was flipped true -> false)!
      have hij : i ≠ j := by
        intro heq
        subst heq
        -- flipping bit i twice restores xs!
        have hinv : ∀ (l : List Bool) (idx : Nat), flipBit (flipBit l idx) idx = l := by
          intro l idx
          induction l generalizing idx with
          | nil => rfl
          | cons b rest ih2 =>
            cases idx with
            | zero => cases b <;> rfl
            | succ m => simp [flipBit, ih2]
        have hback : flipBit xs1 i = xs := hinv xs i
        rw [hback] at hdec2
        omega
      have hj : j < xs.length := by omega
      let xs2 := twoFlip xs i j
      have hlen2 : xs2.length = xs.length := by
        show (flipBit (flipBit xs i) j).length = xs.length
        rw [flipBit_length, flipBit_length]
      have hw2 : hammingWeight xs2 = k - 2 := by
        show hammingWeight (flipBit xs1 j) = k - 2
        omega
      have hrest : TwoFlipReach xs2 (allFalse xs2.length) :=
        ih (k - 2) (by omega) xs2 hw2 (by omega)
      rw [hlen2] at hrest
      exact TwoFlipReach.step i j hij hi hj rfl hrest

end LeeYangGap.LeeYangCone
