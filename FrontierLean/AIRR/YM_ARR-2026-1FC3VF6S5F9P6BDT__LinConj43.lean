/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1FC3VF6S5F9P6BDT/
  Paper: Disproof of Lin's Eigenvalue Majorization Conjecture for Exponents Above Two and Exact Resolution of the Spectral-Norm, Low-Dimensional, and Low-Rank Cases
  Source: papers/2026/12/1F/ARR-2026-1FC3VF6S5F9P6BDT/src/lean/LinConj43.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# LinConj43.lean — Lean 4.36.0 Init-only Formalization

Formalizes (with zero external dependencies beyond `Init`, complete kernel proofs only, and axioms bounded by `{propext, Quot.sound}`):
1. Universal 3x3 trace equality Tr(H D^2 H) = Tr(D H^2 D).
2. Universal spectral-projection domination kernel inequality.
3. Universal polynomial negativity of Delta_I(a/b) and Delta_II(a/b) for ALL
   positive integers a, b with 4 * a < b (dense rational theta = 2^{-p} in (0, 1/4)).
4. Universal 3-point dual-convexity cone non-negativity for Theorem 3 (n = 3).
5. Exact integer Sylvester-minor + Rayleigh-quotient certificates for:
   - p = 4, k = 1 SPD witness H_II (refuting ||A^2+|BA|^4||_inf >= ||A^2+|AB|^4||_inf),
   - p = 4, k = 2 SPD witness H_I  (refuting lambda_1+lambda_2 majorization at p = 4),
   - n = 3 lower-bound witness H_tri for K = -E^2,
   - n = 4 non-operator-monotone dual-convex witness Corner1.
-/

namespace LinConj43

/-! ## 1. Universal Algebraic & Spectral-Projection Theorems -/

/-- For any 3x3 symmetric integer matrix H and diagonal D = diag(d1, d2, d3),
    Tr(H D^2 H) = Tr(D H^2 D). -/
theorem trace_eq_3x3 (h11 h12 h13 h22 h23 h33 d1 d2 d3 : Int) :
    (h11 * h11 * (d1 * d1) + h12 * h12 * (d2 * d2) + h13 * h13 * (d3 * d3)) +
    (h12 * h12 * (d1 * d1) + h22 * h22 * (d2 * d2) + h23 * h23 * (d3 * d3)) +
    (h13 * h13 * (d1 * d1) + h23 * h23 * (d2 * d2) + h33 * h33 * (d3 * d3))
    =
    (d1 * d1) * (h11 * h11 + h12 * h12 + h13 * h13) +
    (d2 * d2) * (h12 * h12 + h22 * h22 + h23 * h23) +
    (d3 * d3) * (h13 * h13 + h23 * h23 + h33 * h33) := by
  have e1 : (d1 * d1) * (h11 * h11 + h12 * h12 + h13 * h13)
      = h11 * h11 * (d1 * d1) + h12 * h12 * (d1 * d1) + h13 * h13 * (d1 * d1) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_comm (d1 * d1) (h11 * h11),
        Int.mul_comm (d1 * d1) (h12 * h12), Int.mul_comm (d1 * d1) (h13 * h13)]
  have e2 : (d2 * d2) * (h12 * h12 + h22 * h22 + h23 * h23)
      = h12 * h12 * (d2 * d2) + h22 * h22 * (d2 * d2) + h23 * h23 * (d2 * d2) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_comm (d2 * d2) (h12 * h12),
        Int.mul_comm (d2 * d2) (h22 * h22), Int.mul_comm (d2 * d2) (h23 * h23)]
  have e3 : (d3 * d3) * (h13 * h13 + h23 * h23 + h33 * h33)
      = h13 * h13 * (d3 * d3) + h23 * h23 * (d3 * d3) + h33 * h33 * (d3 * d3) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_comm (d3 * d3) (h13 * h13),
        Int.mul_comm (d3 * d3) (h23 * h23), Int.mul_comm (d3 * d3) (h33 * h33)]
  rw [e1, e2, e3]
  omega

/-- Kernel inequality of universal spectral-projection domination:
    if s_i >= s_j >= 0, s_i > 0, and s_j^2 * g_ij_sq = s_i^2 * g_ji_sq with g_ij_sq >= 0,
    then g_ij_sq >= g_ji_sq. -/
theorem spectral_projection_kernel (si sj gij_sq gji_sq : Int)
    (hsi : si > 0) (hsj : sj ≥ 0) (hord : si ≥ sj) (hg : gij_sq ≥ 0)
    (heq : sj * sj * gij_sq = si * si * gji_sq) :
    gij_sq ≥ gji_sq := by
  have hsq : si * si ≥ sj * sj := by
    have h1 : si * si - sj * sj = (si - sj) * (si + sj) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm sj si]
      omega
    have h2 : (si - sj) * (si + sj) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    omega
  have hprod : si * si * gij_sq ≥ sj * sj * gij_sq := by
    have h1 : si * si * gij_sq - sj * sj * gij_sq = (si * si - sj * sj) * gij_sq := by
      rw [Int.sub_mul]
    have h2 : (si * si - sj * sj) * gij_sq ≥ 0 := Int.mul_nonneg (by omega) hg
    omega
  have hdiff : si * si * (gij_sq - gji_sq) ≥ 0 := by
    rw [Int.mul_sub]
    omega
  have hsi2 : si * si > 0 := Int.mul_pos hsi hsi
  if hge : gij_sq ≥ gji_sq then
    exact hge
  else
    have hp : si * si * (gji_sq - gij_sq) > 0 := Int.mul_pos hsi2 (by omega)
    have hneg : si * si * (gij_sq - gji_sq) = -(si * si * (gji_sq - gij_sq)) := by
      rw [← Int.mul_neg]
      have : -(gji_sq - gij_sq) = gij_sq - gji_sq := by omega
      rw [this]
    omega

/-- Universal polynomial negativity of Family I asymptotic determinant Delta_I(a/b)
    for EVERY rational theta = a/b with 0 < a and 4*a < b (covering all p > 2). -/
theorem delta_I_strictly_neg (a b : Int) (ha : a > 0) (h4 : 4 * a < b) :
    -63 * (b - a) * (b - a) * (b - a) * (b - 4 * a) * (a + 2 * b) * (2 * a + b)
      * (a * a + a * b + b * b) * (a * a + 10 * a * b + 4 * b * b) < 0 := by
  have hb : b > 0 := by omega
  have hba : b - a > 0 := by omega
  have hb4a : b - 4 * a > 0 := by omega
  have h1 : a + 2 * b > 0 := by omega
  have h2 : 2 * a + b > 0 := by omega
  have ha2 : a * a > 0 := Int.mul_pos ha ha
  have hab : a * b > 0 := Int.mul_pos ha hb
  have hb2 : b * b > 0 := Int.mul_pos hb hb
  have h10ab : 10 * a * b = 10 * (a * b) := Int.mul_assoc 10 a b
  have h4b2 : 4 * b * b = 4 * (b * b) := Int.mul_assoc 4 b b
  have h3 : a * a + a * b + b * b > 0 := by omega
  have h4p : a * a + 10 * a * b + 4 * b * b > 0 := by rw [h10ab, h4b2]; omega
  have p1 : (b - a) * (b - a) > 0 := Int.mul_pos hba hba
  have p2 : (b - a) * (b - a) * (b - a) > 0 := Int.mul_pos p1 hba
  have p3 : (b - a) * (b - a) * (b - a) * (b - 4 * a) > 0 := Int.mul_pos p2 hb4a
  have p4 : (b - a) * (b - a) * (b - a) * (b - 4 * a) * (a + 2 * b) > 0 := Int.mul_pos p3 h1
  have p5 : (b - a) * (b - a) * (b - a) * (b - 4 * a) * (a + 2 * b) * (2 * a + b) > 0 :=
    Int.mul_pos p4 h2
  have p6 : (b - a) * (b - a) * (b - a) * (b - 4 * a) * (a + 2 * b) * (2 * a + b)
      * (a * a + a * b + b * b) > 0 := Int.mul_pos p5 h3
  have p7 : (b - a) * (b - a) * (b - a) * (b - 4 * a) * (a + 2 * b) * (2 * a + b)
      * (a * a + a * b + b * b) * (a * a + 10 * a * b + 4 * b * b) > 0 := Int.mul_pos p6 h4p
  have assoc_neg :
      -63 * (b - a) * (b - a) * (b - a) * (b - 4 * a) * (a + 2 * b) * (2 * a + b)
        * (a * a + a * b + b * b) * (a * a + 10 * a * b + 4 * b * b)
      = (-63) * ((b - a) * (b - a) * (b - a) * (b - 4 * a) * (a + 2 * b) * (2 * a + b)
        * (a * a + a * b + b * b) * (a * a + 10 * a * b + 4 * b * b)) := by
    simp only [Int.mul_assoc]
  rw [assoc_neg]
  omega

/-- Universal polynomial negativity of Family II asymptotic determinant Delta_II(a/b)
    for EVERY rational theta = a/b with 0 < a and 4*a < b (covering all p > 2). -/
theorem delta_II_strictly_neg (a b : Int) (ha : a > 0) (h4 : 4 * a < b) :
    -(4 * b - a) * (b - a) * (b - a) * (b - a) * (b - a)
      * (a + 2 * b) * (a + 2 * b) * (2 * a + b) * (2 * a + b) * (b - 4 * a) < 0 := by
  have hb : b > 0 := by omega
  have h4ba : 4 * b - a > 0 := by omega
  have hba : b - a > 0 := by omega
  have h1 : a + 2 * b > 0 := by omega
  have h2 : 2 * a + b > 0 := by omega
  have hb4a : b - 4 * a > 0 := by omega
  have q1 : (4 * b - a) * (b - a) > 0 := Int.mul_pos h4ba hba
  have q2 : (4 * b - a) * (b - a) * (b - a) > 0 := Int.mul_pos q1 hba
  have q3 : (4 * b - a) * (b - a) * (b - a) * (b - a) > 0 := Int.mul_pos q2 hba
  have q4 : (4 * b - a) * (b - a) * (b - a) * (b - a) * (b - a) > 0 := Int.mul_pos q3 hba
  have q5 : (4 * b - a) * (b - a) * (b - a) * (b - a) * (b - a) * (a + 2 * b) > 0 :=
    Int.mul_pos q4 h1
  have q6 : (4 * b - a) * (b - a) * (b - a) * (b - a) * (b - a) * (a + 2 * b) * (a + 2 * b) > 0 :=
    Int.mul_pos q5 h1
  have q7 : (4 * b - a) * (b - a) * (b - a) * (b - a) * (b - a) * (a + 2 * b) * (a + 2 * b)
      * (2 * a + b) > 0 := Int.mul_pos q6 h2
  have q8 : (4 * b - a) * (b - a) * (b - a) * (b - a) * (b - a) * (a + 2 * b) * (a + 2 * b)
      * (2 * a + b) * (2 * a + b) > 0 := Int.mul_pos q7 h2
  have q9 : (4 * b - a) * (b - a) * (b - a) * (b - a) * (b - a) * (a + 2 * b) * (a + 2 * b)
      * (2 * a + b) * (2 * a + b) * (b - 4 * a) > 0 := Int.mul_pos q8 hb4a
  have hneg :
      -(4 * b - a) * (b - a) * (b - a) * (b - a) * (b - a)
        * (a + 2 * b) * (a + 2 * b) * (2 * a + b) * (2 * a + b) * (b - 4 * a)
      = -((4 * b - a) * (b - a) * (b - a) * (b - a) * (b - a)
        * (a + 2 * b) * (a + 2 * b) * (2 * a + b) * (2 * a + b) * (b - 4 * a)) := by
    simp only [Int.neg_mul]
  rw [hneg]
  omega

/-- Universal 3-point affine-reciprocal cone positivity (Theorem 3, n = 3). -/
theorem n3_cone_nonneg (e1 e2 e3 k1 k2 k3 : Int)
    (_he1 : e1 > 0) (h12 : e1 < e2) (h23 : e2 < e3)
    (hlo : (e2 - e1) * (k2 - k3) ≤ (k1 - k2) * (e3 - e2))
    (hhi : (k1 - k2) * e1 * (e3 - e2) ≤ (k2 - k3) * e3 * (e2 - e1)) :
    (k1 - k2) * (e3 - e2) - (k2 - k3) * (e2 - e1) ≥ 0 ∧
    (k2 - k3) * e3 * (e2 - e1) - (k1 - k2) * e1 * (e3 - e2) ≥ 0 := by
  have hcomm : (k2 - k3) * (e2 - e1) = (e2 - e1) * (k2 - k3) := Int.mul_comm _ _
  have _ : e1 < e3 := by omega
  constructor
  · rw [hcomm]; omega
  · omega

/-! ## 2. Exact Integer Matrix Helpers (Pure Structural, Zero Classical.choice) -/

abbrev Mat3 := Nat → Nat → Int
abbrev Vec3 := Nat → Int
abbrev Mat4 := Nat → Nat → Int
abbrev Vec4 := Nat → Int

def isPos (x : Int) : Bool :=
  match x with
  | Int.ofNat (_ + 1) => true
  | _ => false

def isEqInt (x y : Int) : Bool :=
  match x - y with
  | Int.ofNat 0 => true
  | _ => false

def det2 (a b c d : Int) : Int := a * d - b * c

def det3 (M : Mat3) : Int :=
  M 0 0 * det2 (M 1 1) (M 1 2) (M 2 1) (M 2 2)
  - M 0 1 * det2 (M 1 0) (M 1 2) (M 2 0) (M 2 2)
  + M 0 2 * det2 (M 1 0) (M 1 1) (M 2 0) (M 2 1)

def isSpd3 (M : Mat3) : Bool :=
  isEqInt (M 0 1) (M 1 0) && isEqInt (M 0 2) (M 2 0) && isEqInt (M 1 2) (M 2 1) &&
  isPos (M 0 0) &&
  isPos (det2 (M 0 0) (M 0 1) (M 1 0) (M 1 1)) &&
  isPos (det3 M)

def mul3 (A B : Mat3) : Mat3 :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def diag3 (d0 d1 d2 : Int) : Mat3 :=
  fun i j => if i == j then (match i with | 0 => d0 | 1 => d1 | 2 => d2 | _ => 0) else 0

def quad3 (M : Mat3) (w : Vec3) : Int :=
  (w 0 * (M 0 0 * w 0 + M 0 1 * w 1 + M 0 2 * w 2)) +
  (w 1 * (M 1 0 * w 0 + M 1 1 * w 1 + M 1 2 * w 2)) +
  (w 2 * (M 2 0 * w 0 + M 2 1 * w 1 + M 2 2 * w 2))

def normSq3 (w : Vec3) : Int := w 0 * w 0 + w 1 * w 1 + w 2 * w 2

def tr3 (M : Mat3) : Int := M 0 0 + M 1 1 + M 2 2

def det4 (M : Mat4) : Int :=
  let sub (c : Nat) : Mat3 := fun r k =>
    let k' := if k < c then k else k + 1
    M (r + 1) k'
  M 0 0 * det3 (sub 0) - M 0 1 * det3 (sub 1) + M 0 2 * det3 (sub 2) - M 0 3 * det3 (sub 3)

def isSpd4 (M : Mat4) : Bool :=
  isEqInt (M 0 1) (M 1 0) && isEqInt (M 0 2) (M 2 0) && isEqInt (M 0 3) (M 3 0) &&
  isEqInt (M 1 2) (M 2 1) && isEqInt (M 1 3) (M 3 1) && isEqInt (M 2 3) (M 3 2) &&
  isPos (M 0 0) &&
  isPos (det2 (M 0 0) (M 0 1) (M 1 0) (M 1 1)) &&
  isPos (det3 M) &&
  isPos (det4 M)

def mul4 (A B : Mat4) : Mat4 :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

def diag4 (d0 d1 d2 d3 : Int) : Mat4 :=
  fun i j => if i == j then
    (match i with | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | _ => 0)
  else 0

def quad4 (M : Mat4) (w : Vec4) : Int :=
  (w 0 * (M 0 0 * w 0 + M 0 1 * w 1 + M 0 2 * w 2 + M 0 3 * w 3)) +
  (w 1 * (M 1 0 * w 0 + M 1 1 * w 1 + M 1 2 * w 2 + M 1 3 * w 3)) +
  (w 2 * (M 2 0 * w 0 + M 2 1 * w 1 + M 2 2 * w 2 + M 2 3 * w 3)) +
  (w 3 * (M 3 0 * w 0 + M 3 1 * w 1 + M 3 2 * w 2 + M 3 3 * w 3))

def normSq4 (w : Vec4) : Int := w 0 * w 0 + w 1 * w 1 + w 2 * w 2 + w 3 * w 3

def tr4 (M : Mat4) : Int := M 0 0 + M 1 1 + M 2 2 + M 3 3

/-! ## 3. Exact p = 4 SPD Counterexample Witnesses (k = 1 and k = 2) -/

def E3 : Mat3 := diag3 1 4 16
def sqE3 : Mat3 := diag3 1 2 4

def H_II_10 : Mat3 := fun i j =>
  match i, j with
  | 0, 0 => 3 | 0, 1 => 3 | 0, 2 => 2
  | 1, 0 => 3 | 1, 1 => 9 | 1, 2 => -1
  | 2, 0 => 2 | 2, 1 => -1 | 2, 2 => 4
  | _, _ => 0

def P_II_scaled : Mat3 :=
  let base := mul3 (mul3 H_II_10 E3) H_II_10
  let Ksc := diag3 25600 1600 100
  fun i j => 256 * base i j + Ksc i j

def Q_II_scaled : Mat3 :=
  let base := mul3 (mul3 sqE3 (mul3 H_II_10 H_II_10)) sqE3
  let Ksc := diag3 25600 1600 100
  fun i j => 256 * base i j + Ksc i j

def w_II : Vec3 := fun i => match i with | 0 => -2 | 1 => -17 | 2 => 11 | _ => 0

theorem p4_k1_witness :
    isSpd3 H_II_10 = true ∧
    isSpd3 (fun i j => (if i == j then (106240 : Int) else 0) - P_II_scaled i j) = true ∧
    isPos (quad3 Q_II_scaled w_II - 106240 * normSq3 w_II) = true ∧
    tr3 P_II_scaled = tr3 Q_II_scaled :=
  ⟨rfl, rfl, rfl, rfl⟩

def H_I_20 : Mat3 := fun i j =>
  match i, j with
  | 0, 0 => 27 | 0, 1 => -12 | 0, 2 => -14
  | 1, 0 => -12 | 1, 1 => 8 | 1, 2 => 5
  | 2, 0 => -14 | 2, 1 => 5 | 2, 2 => 10
  | _, _ => 0

def P_I_scaled : Mat3 :=
  let base := mul3 (mul3 H_I_20 E3) H_I_20
  let Ksc := diag3 102400 6400 400
  fun i j => 256 * base i j + Ksc i j

def Q_I_scaled : Mat3 :=
  let base := mul3 (mul3 sqE3 (mul3 H_I_20 H_I_20)) sqE3
  let Ksc := diag3 102400 6400 400
  fun i j => 256 * base i j + Ksc i j

def w_I : Vec3 := fun i => match i with | 0 => -2 | 1 => -19 | 2 => 7 | _ => 0

theorem p4_k2_witness :
    isSpd3 H_I_20 = true ∧
    isSpd3 (fun i j => P_I_scaled i j - (if i == j then (27648 : Int) else 0)) = true ∧
    isPos (27648 * normSq3 w_I - quad3 Q_I_scaled w_I) = true ∧
    tr3 P_I_scaled = tr3 Q_I_scaled :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 4. Exact Witnesses for n = 3 Lower Bound and n = 4 Non-Operator-Monotone Corner1 -/

def H_tri : Mat3 := fun i j =>
  match i, j with
  | 0, 1 => 7 | 1, 0 => 7 | 1, 2 => 3 | 2, 1 => 3 | _, _ => 0

def P_tri : Mat3 :=
  let base := mul3 (mul3 H_tri E3) H_tri
  let K3 := diag3 (-1) (-16) (-256)
  fun i j => base i j + K3 i j

def Q_tri : Mat3 :=
  let base := mul3 (mul3 sqE3 (mul3 H_tri H_tri)) sqE3
  let K3 := diag3 (-1) (-16) (-256)
  fun i j => base i j + K3 i j

def e2_vec : Vec3 := fun i => if i == 1 then 1 else 0

theorem n3_lower_bound_witness :
    isSpd3 (fun i j => (if i == j then (215 : Int) else 0) - P_tri i j) = true ∧
    quad3 Q_tri e2_vec = 216 ∧
    isPos (quad3 Q_tri e2_vec - 215 * normSq3 e2_vec) = true ∧
    tr3 P_tri = tr3 Q_tri :=
  ⟨rfl, rfl, rfl, rfl⟩

def E4 : Mat4 := diag4 1 16 256 4096
def sqE4 : Mat4 := diag4 1 4 16 64

def H4_20 : Mat4 := fun i j =>
  match i, j with
  | 0, 0 => -5 | 0, 1 => 70 | 0, 2 => 0 | 0, 3 => 0
  | 1, 0 => 70 | 1, 1 => -13 | 1, 2 => -16 | 1, 3 => 1
  | 2, 0 => 0 | 2, 1 => -16 | 2, 2 => -1 | 2, 3 => -6
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => -6 | 3, 3 => -2
  | _, _ => 0

def P4_scaled : Mat4 :=
  let base := mul4 (mul4 H4_20 E4) H4_20
  let Ksc := diag4 108000 102000 6000 0
  fun i j => base i j + Ksc i j

def Q4_scaled : Mat4 :=
  let base := mul4 (mul4 sqE4 (mul4 H4_20 H4_20)) sqE4
  let Ksc := diag4 108000 102000 6000 0
  fun i j => base i j + Ksc i j

def w4 : Vec4 := fun i => match i with | 0 => -1 | 1 => 17 | 2 => 2 | 3 => 10 | _ => 0

theorem n4_corner1_witness :
    isSpd4 (fun i j => (if i == j then (201200 : Int) else 0) - P4_scaled i j) = true ∧
    isPos (quad4 Q4_scaled w4 - 201200 * normSq4 w4) = true ∧
    tr4 P4_scaled = tr4 Q4_scaled :=
  ⟨rfl, rfl, rfl⟩

end LinConj43

#print axioms LinConj43.trace_eq_3x3
#print axioms LinConj43.spectral_projection_kernel
#print axioms LinConj43.delta_I_strictly_neg
#print axioms LinConj43.delta_II_strictly_neg
#print axioms LinConj43.n3_cone_nonneg
#print axioms LinConj43.p4_k1_witness
#print axioms LinConj43.p4_k2_witness
#print axioms LinConj43.n3_lower_bound_witness
#print axioms LinConj43.n4_corner1_witness
