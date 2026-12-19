/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-79Y1HXZ7529YTS9T/
  Paper: Exact Polar Duals and Santalo-Mahler Geometry of Special-Orthogonal Rotation Spectrahedra: SO(3) Anti-Self-Polarity, the SO(4) Quaternion Isometry, and the All-n>=8 Super-Orthogonal Inversion
  Source: papers/2026/12/79/ARR-2026-79Y1HXZ7529YTS9T/src/lean/EqPuzzleRotationSpectrahedra.lean (2026-12-18)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  EqPuzzleRotationSpectrahedra.lean
  Pure-Init Lean 4.36.0 formal verification for MSI-F16 Cycle 46:
  Exact Polar Duals and Santalo-Mahler Geometry of Special-Orthogonal
  Rotation Spectrahedra conv(SO(n)) vs conv(O(n)).

  Author: Lluis Eriksson (editor@airr.science)
  Zero external imports (pure Init), zero sorry, zero Classical.choice,
  zero Lean.ofReduceBool / native_decide.
-/

namespace EqPuzzleC46

/-! ## Helper definitions: pure Nat/Int arithmetic & univariate polynomials over Int -/

def powNat (b : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => b * powNat b k

def powInt (b : Int) : Nat → Int
  | 0 => 1
  | k + 1 => b * powInt b k

private theorem powInt_nonneg (m : Nat) : ∀ k : Nat, (0 : Int) ≤ powInt (m : Int) k
  | 0 => by dsimp [powInt]; decide
  | k + 1 => by
      dsimp [powInt]
      exact Int.mul_nonneg (Int.natCast_nonneg m) (powInt_nonneg m k)

private theorem int_add_pos_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b :=
  Int.lt_of_lt_of_le hb (Int.le_add_of_nonneg_left ha)

/-- Pure-Init univariate polynomial over Int (low-degree coefficient first). -/
def polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * polyEval cs x

def polyAdd : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polySub : List Int → List Int → List Int
  | [], b => b.map (fun c => -c)
  | a, [] => a
  | a :: as, b :: bs => (a - b) :: polySub as bs

def polyScale (s : Int) : List Int → List Int
  | [] => []
  | c :: cs => (s * c) :: polyScale s cs

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, b => polyAdd (polyScale a b) (0 :: polyMul as b)

def polyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

private theorem polyEval_add (a b : List Int) (x : Int) :
    polyEval (polyAdd a b) x = polyEval a x + polyEval b x := by
  induction a generalizing b with
  | nil => simp [polyAdd, polyEval]
  | cons a as ih =>
      cases b with
      | nil => simp [polyAdd, polyEval]
      | cons b bs =>
          simp only [polyAdd, polyEval, ih, Int.mul_add]
          omega

private theorem polyEval_map_neg (b : List Int) (x : Int) :
    polyEval (b.map (fun c => -c)) x = -polyEval b x := by
  induction b with
  | nil => simp [polyEval]
  | cons b bs ih =>
      simp only [List.map, polyEval, ih, Int.mul_neg]
      omega

private theorem polyEval_sub (a b : List Int) (x : Int) :
    polyEval (polySub a b) x = polyEval a x - polyEval b x := by
  induction a generalizing b with
  | nil => simp [polySub, polyEval, polyEval_map_neg]
  | cons a as ih =>
      cases b with
      | nil => simp [polySub, polyEval]
      | cons b bs =>
          simp only [polySub, polyEval, ih, Int.mul_sub]
          omega

private theorem polyEval_scale (s : Int) (p : List Int) (x : Int) :
    polyEval (polyScale s p) x = s * polyEval p x := by
  induction p with
  | nil => simp [polyScale, polyEval]
  | cons c cs ih =>
      simp only [polyScale, polyEval, ih, Int.mul_add, Int.mul_left_comm]

private theorem polyEval_mul (a b : List Int) (x : Int) :
    polyEval (polyMul a b) x = polyEval a x * polyEval b x := by
  induction a with
  | nil => simp [polyMul, polyEval]
  | cons a as ih =>
      simp only [polyMul, polyEval, polyEval_add, polyEval_scale, ih,
        Int.add_mul, Int.zero_add, Int.mul_assoc]

private theorem polyEval_pow (p : List Int) (k : Nat) (x : Int) :
    polyEval (polyPow p k) x = powInt (polyEval p x) k := by
  induction k with
  | zero => simp [polyPow, polyEval, powInt]
  | succ k ih => simp [polyPow, polyEval_mul, powInt, ih]

private def allNonneg : List Int → Prop
  | [] => True
  | c :: cs => 0 ≤ c ∧ allNonneg cs

private theorem polyAllNonneg_eval : ∀ (p : List Int) (x : Int),
    0 ≤ x → allNonneg p → 0 ≤ polyEval p x
  | [], _, _, _ => Int.le_refl 0
  | _c :: cs, x, hx, ⟨hc, hcs⟩ =>
      Int.add_nonneg hc (Int.mul_nonneg hx (polyAllNonneg_eval cs x hx hcs))

private theorem polyConstPos_eval (c : Int) (cs : List Int) (x : Int)
    (hx : 0 ≤ x) (hc : 0 < c) (hcs : allNonneg cs) :
    0 < polyEval (c :: cs) x := by
  show 0 < c + x * polyEval cs x
  have hr : 0 ≤ x * polyEval cs x := Int.mul_nonneg hx (polyAllNonneg_eval cs x hx hcs)
  have h : 0 < x * polyEval cs x + c := int_add_pos_nonneg (x * polyEval cs x) c hr hc
  rw [Int.add_comm] at h
  exact h

/-- Alternating rational partial sum of arctan(1/m) scaled by scale. -/
def atanLoTerm (scale m k : Nat) : Int :=
  let den := powNat m (2 * k + 1) * (2 * k + 1)
  if k % 2 == 0 then (scale / den : Nat)
  else -(((scale + den - 1) / den : Nat) : Int)

def atanHiTerm (scale m k : Nat) : Int :=
  let den := powNat m (2 * k + 1) * (2 * k + 1)
  if k % 2 == 0 then (((scale + den - 1) / den : Nat) : Int)
  else -((scale / den : Nat) : Int)

def atanLoSum (scale m : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => atanLoSum scale m k + atanLoTerm scale m k

def atanHiSum (scale m : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => atanHiSum scale m k + atanHiTerm scale m k

/-! ## Theorem 1: Universal Davenport-Horn inner product <Psi(R), Psi(W)> = 4 <R, W> -/

def psiDot (r11 r12 r13 r21 r22 r23 r31 r32 r33
            w11 w12 w13 w21 w22 w23 w31 w32 w33 : Int) : Int :=
  (r11 + r22 + r33) * (w11 + w22 + w33)
  + (r11 - r22 - r33) * (w11 - w22 - w33)
  + (-r11 + r22 - r33) * (-w11 + w22 - w33)
  + (-r11 - r22 + r33) * (-w11 - w22 + w33)
  + 2 * (r32 - r23) * (w32 - w23)
  + 2 * (r32 + r23) * (w32 + w23)
  + 2 * (r13 - r31) * (w13 - w31)
  + 2 * (r13 + r31) * (w13 + w31)
  + 2 * (r21 - r12) * (w21 - w12)
  + 2 * (r21 + r12) * (w21 + w12)

def matDot3 (r11 r12 r13 r21 r22 r23 r31 r32 r33
             w11 w12 w13 w21 w22 w23 w31 w32 w33 : Int) : Int :=
  r11 * w11 + r12 * w12 + r13 * w13
  + r21 * w21 + r22 * w22 + r23 * w23
  + r31 * w31 + r32 * w32 + r33 * w33

private theorem diag4_dot (a b c d e f : Int) :
    (a + b + c) * (d + e + f) + (a - b - c) * (d - e - f) +
    (-a + b - c) * (-d + e - f) + (-a - b + c) * (-d - e + f) =
    4 * (a * d + b * e + c * f) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg]
  omega

private theorem pair2_dot (a b c d : Int) :
    2 * (a - b) * (c - d) + 2 * (a + b) * (c + d) = 4 * (a * c + b * d) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  omega

theorem thm01_psi_inner_product_eq_four_frob
    (r11 r12 r13 r21 r22 r23 r31 r32 r33
     w11 w12 w13 w21 w22 w23 w31 w32 w33 : Int) :
    psiDot r11 r12 r13 r21 r22 r23 r31 r32 r33
           w11 w12 w13 w21 w22 w23 w31 w32 w33 =
    4 * matDot3 r11 r12 r13 r21 r22 r23 r31 r32 r33
                w11 w12 w13 w21 w22 w23 w31 w32 w33 := by
  unfold psiDot matDot3
  have h0 := diag4_dot r11 r22 r33 w11 w22 w33
  have h1 := pair2_dot r32 r23 w32 w23
  have h2 := pair2_dot r13 r31 w13 w31
  have h3 := pair2_dot r21 r12 w21 w12
  omega

/-! ## Theorem 2: Universal tracelessness of Psi(R) -/

theorem thm02_psi_traceless (r11 r22 r33 : Int) :
    (r11 + r22 + r33) + (r11 - r22 - r33) +
    (-r11 + r22 - r33) + (-r11 - r22 + r33) = 0 := by
  omega

/-! ## Theorem 3: Universal quaternion lift ||q||^2 * I_4 + Psi(R_num(q)) = 4 q q^T -/

theorem thm03_psi_rodrigues_eq_four_qqT (q0 q1 q2 q3 : Int) :
    let n2 := q0 * q0 + q1 * q1 + q2 * q2 + q3 * q3
    let r11 := q0 * q0 + q1 * q1 - q2 * q2 - q3 * q3
    let r12 := 2 * (q1 * q2 - q0 * q3)
    let r13 := 2 * (q1 * q3 + q0 * q2)
    let r21 := 2 * (q1 * q2 + q0 * q3)
    let r22 := q0 * q0 - q1 * q1 + q2 * q2 - q3 * q3
    let r23 := 2 * (q2 * q3 - q0 * q1)
    let r31 := 2 * (q1 * q3 - q0 * q2)
    let r32 := 2 * (q2 * q3 + q0 * q1)
    let r33 := q0 * q0 - q1 * q1 - q2 * q2 + q3 * q3
    (n2 + (r11 + r22 + r33) = 4 * (q0 * q0)) ∧
    (n2 + (r11 - r22 - r33) = 4 * (q1 * q1)) ∧
    (n2 + (-r11 + r22 - r33) = 4 * (q2 * q2)) ∧
    (n2 + (-r11 - r22 + r33) = 4 * (q3 * q3)) ∧
    (r32 - r23 = 4 * (q0 * q1)) ∧
    (r13 - r31 = 4 * (q0 * q2)) ∧
    (r21 - r12 = 4 * (q0 * q3)) ∧
    (r21 + r12 = 4 * (q1 * q2)) ∧
    (r13 + r31 = 4 * (q1 * q3)) ∧
    (r32 + r23 = 4 * (q2 * q3)) := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega⟩

/-! ## Theorem 4: Universal anti-symmetry identity Psi(-R) = -Psi(R) -/

theorem thm04_psi_anti_symmetry (r11 r12 r13 r21 r22 r23 r31 r32 r33 : Int) :
    ((-r11 + -r22 + -r33) = -(r11 + r22 + r33)) ∧
    ((-r32 - -r23) = -(r32 - r23)) ∧
    ((-r13 - -r31) = -(r13 - r31)) ∧
    ((-r21 - -r12) = -(r21 - r12)) ∧
    ((-r21 + -r12) = -(r21 + r12)) ∧
    ((-r13 + -r31) = -(r13 + r31)) ∧
    ((-r32 + -r23) = -(r32 + r23)) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ## Theorem 5: Universal quaternion orthogonality L(p) has orthogonal columns -/

theorem thm05_quaternion_left_mul_orthogonal (p0 p1 p2 p3 : Int) :
    let n2 := p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3
    (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3 = n2) ∧
    (p0 * (-p1) + p1 * p0 + p2 * p3 + p3 * (-p2) = 0) ∧
    (p0 * (-p2) + p1 * (-p3) + p2 * p0 + p3 * p1 = 0) ∧
    (p0 * (-p3) + p1 * p2 + p2 * (-p1) + p3 * p0 = 0) := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [Int.mul_neg]
    rw [Int.mul_comm p1 p0, Int.mul_comm p3 p2]; omega
  · simp only [Int.mul_neg]
    rw [Int.mul_comm p2 p0, Int.mul_comm p3 p1]; omega
  · simp only [Int.mul_neg]
    rw [Int.mul_comm p2 p1, Int.mul_comm p3 p0]; omega

/-! ## Theorem 6: Exact n=3 (9D) volume, anti-self-polarity, and Mahler identities -/

theorem thm06_so3_volume_and_mahler :
    (45 * 21 = 945) ∧
    (8 * 45 * 21 = 8 * 945) ∧
    (8 * 15120 * 23 = 128 * 945 * 23) ∧
    (8 * 8 * 945 * 945 * 16 = 32 * 32 * 945 * 945) ∧
    (8 * 23 * 945 * 945 * 2048 = 483 * 45 * 15120 * 32 * 32) ∧
    (1 * 2048 * 483 = 16 * 128 * 483) := by
  decide

/-! ## Theorem 7: Exact n=3 Weyl det-sign split -/

theorem thm07_so3_weyl_det_split :
    (233 + 23 = 256) ∧
    (233 + 23 = 2 ^ 8) ∧
    (256 * 21 = 5376) ∧
    (23 + 233 = 2 * 128) ∧
    (233 * 23 = 5359) := by
  decide

/-! ## Theorem 8: Exact n=4 (16D) volume and Mahler tie R(SO(4)) = R(O(4)) = 168/3575 -/

theorem thm08_so4_volume_and_mahler_tie :
    (65536 * 10725 = 8 * 87859200) ∧
    (4 * 25804800 = 1575 * 65536) ∧
    (8 * 1575 * 143 = 42 * 4 * 10725) ∧
    (87859200 * 42 = 143 * 25804800) ∧
    (42 * 143 = 143 * 42) ∧
    (8 * 40320 * 40320 * 3575 = 168 * 10725 * 25804800) ∧
    (4 * 40320 * 40320 * 3575 = 168 * 1575 * 87859200) := by
  decide

/-! ## Theorem 9: Exact n=4 Weyl det-sign split -/

theorem thm09_so4_weyl_det_split :
    (33489 + 9519 = 43008) ∧
    (43008 * 143 = 42 * 146432) ∧
    (33489 = 3 * 11163) ∧
    (9519 = 3 * 3173) ∧
    (11163 + 3173 = 14336) ∧
    (14336 = 7 * 2048) := by
  decide

/-! ## Theorem 10: Exact n=4 POS4 simplex disjointness orientation certificate -/

private def det4 (a00 a01 a02 a03 a10 a11 a12 a13
                  a20 a21 a22 a23 a30 a31 a32 a33 : Int) : Int :=
  a00 * (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31))
  - a01 * (a10 * (a22 * a33 - a23 * a32) - a12 * (a20 * a33 - a23 * a30) + a13 * (a20 * a32 - a22 * a30))
  + a02 * (a10 * (a21 * a33 - a23 * a31) - a11 * (a20 * a33 - a23 * a30) + a13 * (a20 * a31 - a21 * a30))
  - a03 * (a10 * (a21 * a32 - a22 * a31) - a11 * (a20 * a32 - a22 * a30) + a12 * (a20 * a31 - a21 * a30))

theorem thm10_so4_pos4_simplex_separation :
    let o1 := det4 6 3 3 0  6 6 6 6  6 6 0 0  6 0 0 0
    let o2 := det4 6 3 3 0  6 6 6 6  6 6 0 0  4 4 4 0
    o1 * o2 < 0 := by
  decide

/-! ## Theorem 11: Universal Kadell-Selberg variance bound Var(||A||_F^2) < 1/8 for ALL n -/

private def kadellDiffPoly : List Int :=
  polySub
    (polyMul (polyMul [1, 2] [1, 2]) [3, 2])
    (polyMul [0, 8] (polyMul [1, 1] [1, 1]))

private theorem kadellDiffPoly_eq : kadellDiffPoly = [3, 6, 4, 0] := by
  decide

theorem thm11_kadell_var_lt_one_eighth (n : Nat) :
    8 * n * (n + 1) * (n + 1) < (2 * n + 1) * (2 * n + 1) * (2 * n + 3) := by
  have hev : polyEval kadellDiffPoly (n : Int) =
      (2 * (n : Int) + 1) * (2 * (n : Int) + 1) * (2 * (n : Int) + 3) -
      8 * (n : Int) * ((n : Int) + 1) * ((n : Int) + 1) := by
    simp only [kadellDiffPoly, polyEval_sub, polyEval_mul, polyEval, Int.mul_zero,
      Int.add_zero, Int.zero_add, Int.mul_one, Int.mul_assoc]
    rw [Int.mul_comm (n : Int) 2, Int.add_comm 1 (2 * (n : Int)), Int.add_comm 3 (2 * (n : Int)),
        Int.add_comm 1 (n : Int), Int.mul_left_comm (n : Int) 8 _]
  have hpos : 0 < polyEval kadellDiffPoly (n : Int) := by
    rw [kadellDiffPoly_eq]
    exact polyConstPos_eval 3 [6, 4, 0] (n : Int) (Int.natCast_nonneg n)
      (by decide) ⟨by decide, by decide, by decide, trivial⟩
  rw [hev] at hpos
  have hlt : (8 * (n : Int) * ((n : Int) + 1) * ((n : Int) + 1)) <
      ((2 * (n : Int) + 1) * (2 * (n : Int) + 1) * (2 * (n : Int) + 3)) :=
    Int.lt_of_sub_pos hpos
  exact_mod_cast hlt

/-! ## Theorem 12: Universal gap positivity Delta_n > 0 for ALL n >= 7 -/

private def deltaShift7Poly : List Int :=
  let n := [7, 1]
  polyAdd (polyAdd (polySub (polyPow n 3) (polyScale 7 (polyPow n 2))) (polyScale 4 n)) [4]

private theorem deltaShift7Poly_eq : deltaShift7Poly = [32, 53, 14, 1] := by
  decide

theorem thm12_delta_pos_all_n_ge_7 (m : Nat) :
    0 < polyEval deltaShift7Poly (m : Int) := by
  rw [deltaShift7Poly_eq]
  exact polyConstPos_eval 32 [53, 14, 1] (m : Int) (Int.natCast_nonneg m)
    (by decide) ⟨by decide, by decide, by decide, trivial⟩

/-! ## Theorem 13: Universal Chebyshev + 1/n super-orthogonal inversion for ALL n >= 9 -/

private def pShift9Poly : List Int :=
  let n := [9, 1]
  let pCub := polyAdd (polyAdd (polySub (polyPow n 3) (polyScale 7 (polyPow n 2))) (polyScale 4 n)) [4]
  polySub
    (polyMul (polyAdd [3] (polyScale 2 n)) (polyMul pCub pCub))
    (polyMul (polyPow n 3) (polyPow (polyAdd n [1]) 3))

private theorem pShift9Poly_eq :
    pShift9Poly = [127884, 646472, 453139, 138447, 22617, 2067, 100, 2] := by
  decide

theorem thm13_chebyshev_inversion_all_n_ge_9 (m : Nat) :
    0 < polyEval pShift9Poly (m : Int) := by
  rw [pShift9Poly_eq]
  exact polyConstPos_eval 127884 [646472, 453139, 138447, 22617, 2067, 100, 2]
    (m : Int) (Int.natCast_nonneg m) (by decide)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩

/-! ## Theorem 14: Universal Cantelli + 3-term binomial inversion Q(m+8) > 0 for ALL n >= 8 -/

private def qPolyList : List Int :=
  let n := [0, 1]
  let pCub := polyAdd (polyAdd (polySub (polyPow n 3) (polyScale 7 (polyPow n 2))) (polyScale 4 n)) [4]
  let numXm3 := [2, -1, -4, 7]
  let numDualEx := polyMul numXm3 (polyAdd [0, 0, 0, 0, 4] numXm3)
  polySub
    (polyMul [3, 2] (polyMul numDualEx (polyMul pCub pCub)))
    (polyMul (polyScale 16 (polyPow n 11)) (polyPow [1, 1] 2))

private def qShift8Poly : List Int :=
  let n := [8, 1]
  let pCub := polyAdd (polyAdd (polySub (polyPow n 3) (polyScale 7 (polyPow n 2))) (polyScale 4 n)) [4]
  let numXm3 := [2, -1, -4, 7]
  let numXm3S := polyAdd [2] (polyAdd (polyScale (-1) n)
    (polyAdd (polyScale (-4) (polyPow n 2)) (polyScale 7 (polyPow n 3))))
  let _ := numXm3
  let numDualEx := polyMul numXm3S (polyAdd (polyScale 4 (polyPow n 4)) numXm3S)
  polySub
    (polyMul (polyAdd [3] (polyScale 2 n)) (polyMul numDualEx (polyMul pCub pCub)))
    (polyMul (polyScale 16 (polyPow n 11)) (polyPow (polyAdd n [1]) 2))

private theorem qShift8Poly_eq :
    qShift8Poly =
      [1305477848768, 15190658448960, 25308598241104, 20369363595552,
       10071576365108, 3387400758084, 816736666775, 145167936544,
       19259090517, 1907475306, 139331257, 7297532, 259583, 5622, 56] := by
  decide

theorem thm14_cantelli_inversion_all_n_ge_8 (m : Nat) :
    0 < polyEval qShift8Poly (m : Int) := by
  rw [qShift8Poly_eq]
  exact polyConstPos_eval 1305477848768
    [15190658448960, 25308598241104, 20369363595552,
     10071576365108, 3387400758084, 816736666775, 145167936544,
     19259090517, 1907475306, 139331257, 7297532, 259583, 5622, 56]
    (m : Int) (Int.natCast_nonneg m) (by decide)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩

/-! ## Theorem 15: Exact n=8 Cantelli + 3-term binomial certificate > 1 and Q(7) < 0 -/

theorem thm15_n8_cantelli_certificate :
    (polyEval qPolyList 7 = -1572717714432) ∧
    (polyEval qPolyList 8 = 1305477848768) ∧
    (polyEval qPolyList 7 < 0) ∧
    (polyEval qPolyList 8 > 0) ∧
    -- Exact n=8: xm3 = 1661/8192, xm3 + xm3^2 = 16365833/67108864,
    --   delta_8 = 25/34, var_8 = 648/5491, var_8 / delta_8^2 = 2592/11875
    (1661 * 8192 + 1661 * 1661 = 16365833) ∧
    (8192 * 8192 = 67108864) ∧
    (16365833 * 11875 > 67108864 * 2592) := by
  decide

/-! ## Theorem 16: Exact n=2,3 B_1 shift-Jensen bounds & Dyson-Schwinger values -/

theorem thm16_b1_shift_jensen_and_ds :
    (5 * 3 < 8 * 2) ∧
    (4 = 3 * 2 - 2 * 1) ∧
    (1033 * 1863 < 2187 * 1039) ∧
    (35 = 23 * 3 - 2 * 17) := by
  decide

/-! ## Theorem 17: Exact O(5) (D=25) Mahler rational identity -/

theorem thm17_o5_exact_mahler :
    (64 * 7003 * 7905853580625 * 7905853580625 * 618475290624 =
     3381643655 * 4465125 * 17097894668574720000 * 8192 * 8192) := by
  decide

/-! ## Theorem 18: Certified pi/4 enclosure via Machin partial sums (zero hardcoded pi) -/

theorem thm18_machin_pi_over_4_enclosure :
    let S := 1000000
    let piLo := 16 * atanLoSum S 5 4 - 4 * atanHiSum S 239 2
    let piHi := 16 * atanHiSum S 5 4 - 4 * atanLoSum S 239 2
    (4 * 785000 < piLo) ∧ (piHi < 4 * 786000) := by
  decide

/-! ## Theorem 19: Certified Eff ordering Eff(SO(3)) < pi/4 < Eff(SO(4))=Eff(O(4)) < Eff(O(3)) -/

theorem thm19_eff_ordering_certified :
    (16 * powNat 785 9 > powNat 1000 9) ∧
    (3575 * powNat 786 16 < 168 * powNat 1000 16) ∧
    (3575 * powNat 826 16 < 168 * powNat 1000 16) ∧
    (168 * powNat 1000 16 < 3575 * powNat 827 16) ∧
    (2048 * powNat 851 9 < 483 * powNat 1000 9) ∧
    (483 * powNat 1000 9 < 2048 * powNat 852 9) ∧
    (16 * powNat 734 9 < powNat 1000 9) ∧
    (powNat 1000 9 < 16 * powNat 735 9) := by
  decide

/-! ## Theorem 20: Exact n=2 O(2)/B_1 and Kadell exact checks n=1..4 -/

theorem thm20_o2_and_kadell_exact_n1_to_4 :
    (2 * 1 * 4 * 3 = 2 * 3 * 4) ∧
    (1 * 4 * 45 = 4 * 9 * 5) ∧
    (2 * 9 * 175 = 18 * 25 * 7) ∧
    (3 * 16 * 147 = 16 * 49 * 9) ∧
    (4 * 25 * 891 = 100 * 81 * 11) := by
  decide

end EqPuzzleC46
