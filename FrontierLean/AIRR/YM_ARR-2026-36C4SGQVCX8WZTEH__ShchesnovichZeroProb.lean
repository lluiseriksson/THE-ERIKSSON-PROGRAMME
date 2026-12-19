/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-36C4SGQVCX8WZTEH/
  Paper: Sharp All-Dimension Resolution of Shchesnovich's Zero-Output-Probability Conjecture in Multi-Photon Linear Optics
  Source: papers/2026/12/36/ARR-2026-36C4SGQVCX8WZTEH/src/lean/ShchesnovichZeroProb.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  ShchesnovichZeroProb.lean
  Standalone Init-only Lean 4.36.0 formalization of the core algebraic theorems
  underlying the sharp all-dimension resolution of Shchesnovich's (PRA 2015)
  zero-output-probability conjecture in multi-photon linear optics.
  Constructive kernel axioms: subset of {propext, Quot.sound} (zero Classical.choice,
  zero sorry, zero admit, zero native_decide).
  Author: Lluis Eriksson
-/

namespace ShchesnovichZeroProb

/-- 2D determinant det(u, v) = u.1 * v.2 - u.2 * v.1 over Int. -/
def det2 (u v : Int × Int) : Int :=
  u.1 * v.2 - u.2 * v.1

/-- Theorem 1 (Plucker identity in Z^2):
    det(v1, v3)*det(v4, v2) - det(v4, v3)*det(v1, v2) = -det(v1, v4)*det(v2, v3). -/
theorem plucker_identity_int (v1 v2 v3 v4 : Int × Int) :
    det2 v1 v3 * det2 v4 v2 - det2 v4 v3 * det2 v1 v2 =
    -(det2 v1 v4 * det2 v2 v3) := by
  unfold det2
  rcases v1 with ⟨x1, y1⟩; rcases v2 with ⟨x2, y2⟩
  rcases v3 with ⟨x3, y3⟩; rcases v4 with ⟨x4, y4⟩
  simp only [Int.sub_mul, Int.mul_sub]
  have t1 : x1 * y3 * (x4 * y2) = x4 * y3 * (x1 * y2) := by ac_rfl
  have t2 : y1 * x3 * (y4 * x2) = y4 * x3 * (y1 * x2) := by ac_rfl
  have t3 : x1 * y3 * (y4 * x2) = x1 * y4 * (x2 * y3) := by ac_rfl
  have t4 : y1 * x3 * (x4 * y2) = y1 * x4 * (y2 * x3) := by ac_rfl
  have t5 : x4 * y3 * (y1 * x2) = y1 * x4 * (x2 * y3) := by ac_rfl
  have t6 : y4 * x3 * (x1 * y2) = x1 * y4 * (y2 * x3) := by ac_rfl
  omega

/-- Action of a 2x2 integer matrix (a, b; c, d) on v : Int x Int. -/
def mat2Act (a b c d : Int) (v : Int × Int) : Int × Int :=
  (a * v.1 + b * v.2, c * v.1 + d * v.2)

/-- Theorem 2 (GL(2) determinant covariance):
    det(L u, L v) = det(L) * det(u, v) for all 2x2 matrices L and vectors u, v. -/
theorem gl2_det_covariance (a b c d : Int) (u v : Int × Int) :
    det2 (mat2Act a b c d u) (mat2Act a b c d v) =
    (a * d - b * c) * det2 u v := by
  unfold det2 mat2Act
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have e1 : a * u1 * (c * v1) = c * u1 * (a * v1) := by ac_rfl
  have e2 : b * u2 * (d * v2) = d * u2 * (b * v2) := by ac_rfl
  have e3 : a * u1 * (d * v2) = a * d * (u1 * v2) := by ac_rfl
  have e4 : b * u2 * (c * v1) = b * c * (u2 * v1) := by ac_rfl
  have e5 : c * u1 * (b * v2) = b * c * (u1 * v2) := by ac_rfl
  have e6 : d * u2 * (a * v1) = a * d * (u2 * v1) := by ac_rfl
  omega

/-- Helper: in Int, x^3 = -x^3 implies x = 0. -/
private theorem int_cube_neg_self (x : Int) (h : x * x * x = -(x * x * x)) : x = 0 := by
  have h2 : x * x * x = 0 := by omega
  rcases Int.mul_eq_zero.mp h2 with hxy | hx
  · rcases Int.mul_eq_zero.mp hxy with hx1 | hx2
    · exact hx1
    · exact hx2
  · exact hx

/-- Theorem 3 (Sign-sector obstruction for 3x3 matrices, engine of Theorem 2 for all N >= 3, r = N - 1):
    For any 3x3 integer matrix B and any C : Int, if all 6 permutation products
    satisfy b_pi = sgn(pi) * C, then C = 0. -/
theorem sign_sector_obstruction_3x3
    (b00 b01 b02 b10 b11 b12 b20 b21 b22 C : Int)
    (h123 : b00 * b11 * b22 = C)
    (h231 : b01 * b12 * b20 = C)
    (h312 : b02 * b10 * b21 = C)
    (h132 : b00 * b12 * b21 = -C)
    (h213 : b01 * b10 * b22 = -C)
    (h321 : b02 * b11 * b20 = -C) : C = 0 := by
  have heven : (b00 * b11 * b22) * (b01 * b12 * b20) * (b02 * b10 * b21) = C * C * C := by
    rw [h123, h231, h312]
  have hodd : (b00 * b12 * b21) * (b01 * b10 * b22) * (b02 * b11 * b20) = -(C * C * C) := by
    rw [h132, h213, h321]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have heq : (b00 * b11 * b22) * (b01 * b12 * b20) * (b02 * b10 * b21) =
             (b00 * b12 * b21) * (b01 * b10 * b22) * (b02 * b11 * b20) := by
    ac_rfl
  have hcube : C * C * C = -(C * C * C) := by
    calc C * C * C
      _ = (b00 * b11 * b22) * (b01 * b12 * b20) * (b02 * b10 * b21) := heven.symm
      _ = (b00 * b12 * b21) * (b01 * b10 * b22) * (b02 * b11 * b20) := heq
      _ = -(C * C * C) := hodd
  exact int_cube_neg_self C hcube

/-- Theorem 4 (Complete N = 3, r = 2 codimension-1 theorem for ALL 3x3 matrices over Int):
    If all 6 basis-tensor coordinates of |Psi(B, e_0, e_1, c1*e_0 + c2*e_1)> vanish
    with c1 != 0 and c2 != 0, then all 6 permutation amplitudes of B vanish identically. -/
theorem n3_codim1_zero_implies_all_paths_zero
    (b00 b01 b02 b10 b11 b12 b20 b21 b22 c1 c2 : Int)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (h001 : c1 * (b00 * b12 * b21 + b02 * b10 * b21) = 0)
    (h010 : c1 * (b00 * b11 * b22 + b02 * b11 * b20) = 0)
    (h100 : c1 * (b01 * b10 * b22 + b01 * b12 * b20) = 0)
    (h011 : c2 * (b00 * b11 * b22 + b00 * b12 * b21) = 0)
    (h101 : c2 * (b01 * b10 * b22 + b02 * b10 * b21) = 0)
    (h110 : c2 * (b01 * b12 * b20 + b02 * b11 * b20) = 0) :
    b00 * b11 * b22 = 0 ∧ b01 * b12 * b20 = 0 ∧ b02 * b10 * b21 = 0 ∧
    b00 * b12 * b21 = 0 ∧ b01 * b10 * b22 = 0 ∧ b02 * b11 * b20 = 0 := by
  have q001 : b00 * b12 * b21 + b02 * b10 * b21 = 0 := (Int.mul_eq_zero.mp h001).resolve_left hc1
  have q010 : b00 * b11 * b22 + b02 * b11 * b20 = 0 := (Int.mul_eq_zero.mp h010).resolve_left hc1
  have q100 : b01 * b10 * b22 + b01 * b12 * b20 = 0 := (Int.mul_eq_zero.mp h100).resolve_left hc1
  have q011 : b00 * b11 * b22 + b00 * b12 * b21 = 0 := (Int.mul_eq_zero.mp h011).resolve_left hc2
  have q101 : b01 * b10 * b22 + b02 * b10 * b21 = 0 := (Int.mul_eq_zero.mp h101).resolve_left hc2
  have q110 : b01 * b12 * b20 + b02 * b11 * b20 = 0 := (Int.mul_eq_zero.mp h110).resolve_left hc2
  let C := b00 * b11 * b22
  have h132 : b00 * b12 * b21 = -C := by omega
  have h312 : b02 * b10 * b21 = C := by omega
  have h213 : b01 * b10 * b22 = -C := by omega
  have h231 : b01 * b12 * b20 = C := by omega
  have h321 : b02 * b11 * b20 = -C := by omega
  have hC : C = 0 :=
    sign_sector_obstruction_3x3 b00 b01 b02 b10 b11 b12 b20 b21 b22 C
      rfl h231 h312 h132 h213 h321
  refine ⟨hC, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Scaled 4x4 interferometer matrix M4(c, s, r) = sqrt(2) * r * U4(c/r, s/r). -/
def M4 (c s r : Int) (i j : Fin 4) : Int :=
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => c   | ⟨0, _⟩, ⟨1, _⟩ => 0  | ⟨0, _⟩, ⟨2, _⟩ => -r | ⟨0, _⟩, ⟨3, _⟩ => -s
  | ⟨1, _⟩, ⟨0, _⟩ => s   | ⟨1, _⟩, ⟨1, _⟩ => r  | ⟨1, _⟩, ⟨2, _⟩ => 0  | ⟨1, _⟩, ⟨3, _⟩ => c
  | ⟨2, _⟩, ⟨0, _⟩ => -c  | ⟨2, _⟩, ⟨1, _⟩ => 0  | ⟨2, _⟩, ⟨2, _⟩ => -r | ⟨2, _⟩, ⟨3, _⟩ => s
  | ⟨3, _⟩, ⟨0, _⟩ => -s  | ⟨3, _⟩, ⟨1, _⟩ => r  | ⟨3, _⟩, ⟨2, _⟩ => 0  | ⟨3, _⟩, ⟨3, _⟩ => -c

/-- Column inner product of M4(c, s, r). -/
def M4_col_dot (c s r : Int) (j k : Fin 4) : Int :=
  M4 c s r ⟨0, by decide⟩ j * M4 c s r ⟨0, by decide⟩ k +
  M4 c s r ⟨1, by decide⟩ j * M4 c s r ⟨1, by decide⟩ k +
  M4 c s r ⟨2, by decide⟩ j * M4 c s r ⟨2, by decide⟩ k +
  M4 c s r ⟨3, by decide⟩ j * M4 c s r ⟨3, by decide⟩ k

/-- Theorem 5 (Universal orthogonality of Family I interferometer U4):
    For ALL c, s, r : Int with c^2 + s^2 = r^2, M4^T * M4 = 2 * r^2 * I_4. -/
theorem u4_orthogonality_all_cs (c s r : Int) (hcs : c * c + s * s = r * r) (j k : Fin 4) :
    M4_col_dot c s r j k = if j = k then 2 * (r * r) else 0 := by
  have hsc : s * c = c * s := Int.mul_comm s c
  have hrc : r * c = c * r := Int.mul_comm r c
  have hrs : r * s = s * r := Int.mul_comm r s
  rcases j with ⟨jv, hj⟩
  rcases k with ⟨kv, hk⟩
  match jv, kv with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [M4_col_dot, M4, Int.neg_mul, Int.mul_neg, Int.neg_neg,
               Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Fin.mk.injEq]
    split <;> first | omega | (exfalso; simp_all)

/-- All 24 permutations of Fin 4. -/
private abbrev f0 : Fin 4 := ⟨0, by decide⟩
private abbrev f1 : Fin 4 := ⟨1, by decide⟩
private abbrev f2 : Fin 4 := ⟨2, by decide⟩
private abbrev f3 : Fin 4 := ⟨3, by decide⟩

def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [ (f0,f1,f2,f3), (f0,f1,f3,f2), (f0,f2,f1,f3), (f0,f2,f3,f1), (f0,f3,f1,f2), (f0,f3,f2,f1),
    (f1,f0,f2,f3), (f1,f0,f3,f2), (f1,f2,f0,f3), (f1,f2,f3,f0), (f1,f3,f0,f2), (f1,f3,f2,f0),
    (f2,f0,f1,f3), (f2,f0,f3,f1), (f2,f1,f0,f3), (f2,f1,f3,f0), (f2,f3,f0,f1), (f2,f3,f1,f0),
    (f3,f0,f1,f2), (f3,f0,f2,f1), (f3,f1,f0,f2), (f3,f1,f2,f0), (f3,f2,f0,f1), (f3,f2,f1,f0) ]

/-- Exact permanent of M4(c, s, r). -/
def per_M4 (c s r : Int) : Int :=
  perms4.foldl (fun acc p =>
    acc + M4 c s r f0 p.1 * M4 c s r f1 p.2.1 * M4 c s r f2 p.2.2.1 * M4 c s r f3 p.2.2.2) 0

/-- Exact permanent of entrywise-squared M4(c, s, r), equal to 4 * r^4 * P_dist(U4). -/
def per_M4_sq (c s r : Int) : Int :=
  perms4.foldl (fun acc p =>
    let a := M4 c s r f0 p.1 * M4 c s r f1 p.2.1 * M4 c s r f2 p.2.2.1 * M4 c s r f3 p.2.2.2
    acc + a * a) 0

/-- Theorem 6 (Universal permanent and distinguishable probability of U4):
    For ALL c, s, r : Int, per(M4) = 0 and per(|M4|^2) = 4 * r^4 * (c^4 + s^4). -/
theorem u4_permanent_and_pdist_all_cs (c s r : Int) :
    per_M4 c s r = 0 ∧
    per_M4_sq c s r = 4 * (r * r * r * r) * (c * c * c * c + s * s * s * s) := by
  have hc1 : c * r * r * c = c * c * r * r := by ac_rfl
  have hc2 : r * r * c * c = c * c * r * r := by ac_rfl
  have hc3 : r * c * c * r = c * c * r * r := by ac_rfl
  have hs1 : r * s * s * r = s * s * r * r := by ac_rfl
  have hs2 : r * r * s * s = s * s * r * r := by ac_rfl
  have hs3 : s * r * r * s = s * s * r * r := by ac_rfl
  constructor
  · dsimp only [per_M4, perms4, List.foldl, M4]
    simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
               Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega
  · dsimp only [per_M4_sq, perms4, List.foldl, M4]
    simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
               Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_add]
    have q1 : c * c * r * r * (c * c * r * r) = r * r * r * r * (c * c * c * c) := by ac_rfl
    have q2 : s * s * r * r * (s * s * r * r) = r * r * r * r * (s * s * s * s) := by ac_rfl
    rw [hc1, hc2, hc3, hs1, hs2, hs3, q1, q2, Int.mul_assoc 4, Int.mul_assoc 4]
    omega

/-- Coordinate (b0, b1, b2, b3) in {0, 1}^4 of |Psi(M4(c, s, r), v1, v2, v3, v4)>. -/
def vComp (v : Int × Int) (b : Bool) : Int :=
  if b then v.2 else v.1

def pickVec (v1 v2 v3 v4 : Int × Int) (i : Fin 4) : Int × Int :=
  match i with
  | ⟨0, _⟩ => v1
  | ⟨1, _⟩ => v2
  | ⟨2, _⟩ => v3
  | ⟨3, _⟩ => v4

def u4_out_coord (c s r : Int) (v1 v2 v3 v4 : Int × Int) (b0 b1 b2 b3 : Bool) : Int :=
  perms4.foldl (fun acc p =>
    let amp := M4 c s r f0 p.1 * M4 c s r f1 p.2.1 * M4 c s r f2 p.2.2.1 * M4 c s r f3 p.2.2.2
    let t := vComp (pickVec v1 v2 v3 v4 p.1) b0 *
             vComp (pickVec v1 v2 v3 v4 p.2.1) b1 *
             vComp (pickVec v1 v2 v3 v4 p.2.2.1) b2 *
             vComp (pickVec v1 v2 v3 v4 p.2.2.2) b3
    acc + amp * t) 0

/-- Exact scalar amplitude governing the singlet-product output of U4(c, s, r). -/
def u4_singlet_amp (c s : Int) (v1 v2 v3 v4 : Int × Int) : Int :=
  c * c * det2 v1 v3 * det2 v4 v2 - s * s * det2 v4 v3 * det2 v1 v2

/-- Helper reduction: expand u4_out_coord into the 8 nonzero permutations of M4(c, s, r). -/
private theorem u4_out_coord_eq_8terms (c s r : Int) (v1 v2 v3 v4 : Int × Int) (b0 b1 b2 b3 : Bool) :
    u4_out_coord c s r v1 v2 v3 v4 b0 b1 b2 b3 =
      (r * r) * (
        (c * c) * (
          vComp v1 b0 * vComp v2 b1 * vComp v3 b2 * vComp v4 b3 -
          vComp v1 b0 * vComp v4 b1 * vComp v3 b2 * vComp v2 b3 -
          vComp v3 b0 * vComp v2 b1 * vComp v1 b2 * vComp v4 b3 +
          vComp v3 b0 * vComp v4 b1 * vComp v1 b2 * vComp v2 b3) +
        (s * s) * (
          -vComp v3 b0 * vComp v1 b1 * vComp v4 b2 * vComp v2 b3 +
          vComp v3 b0 * vComp v2 b1 * vComp v4 b2 * vComp v1 b3 +
          vComp v4 b0 * vComp v1 b1 * vComp v3 b2 * vComp v2 b3 -
          vComp v4 b0 * vComp v2 b1 * vComp v3 b2 * vComp v1 b3)) := by
  dsimp only [u4_out_coord, perms4, List.foldl, M4, pickVec]
  simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
             Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_add, Int.mul_sub]
  have e1 : c * r * r * c * (vComp v1 b0 * vComp v2 b1 * vComp v3 b2 * vComp v4 b3) =
            r * r * (c * c * (vComp v1 b0 * vComp v2 b1 * vComp v3 b2 * vComp v4 b3)) := by ac_rfl
  have e2 : c * c * r * r * (vComp v1 b0 * vComp v4 b1 * vComp v3 b2 * vComp v2 b3) =
            r * r * (c * c * (vComp v1 b0 * vComp v4 b1 * vComp v3 b2 * vComp v2 b3)) := by ac_rfl
  have e3 : r * r * c * c * (vComp v3 b0 * vComp v2 b1 * vComp v1 b2 * vComp v4 b3) =
            r * r * (c * c * (vComp v3 b0 * vComp v2 b1 * vComp v1 b2 * vComp v4 b3)) := by ac_rfl
  have e4 : r * c * c * r * (vComp v3 b0 * vComp v4 b1 * vComp v1 b2 * vComp v2 b3) =
            r * r * (c * c * (vComp v3 b0 * vComp v4 b1 * vComp v1 b2 * vComp v2 b3)) := by ac_rfl
  have e5 : r * s * s * r * (vComp v3 b0 * vComp v1 b1 * vComp v4 b2 * vComp v2 b3) =
            r * r * (s * s * (vComp v3 b0 * vComp v1 b1 * vComp v4 b2 * vComp v2 b3)) := by ac_rfl
  have e6 : r * r * s * s * (vComp v3 b0 * vComp v2 b1 * vComp v4 b2 * vComp v1 b3) =
            r * r * (s * s * (vComp v3 b0 * vComp v2 b1 * vComp v4 b2 * vComp v1 b3)) := by ac_rfl
  have e7 : s * s * r * r * (vComp v4 b0 * vComp v1 b1 * vComp v3 b2 * vComp v2 b3) =
            r * r * (s * s * (vComp v4 b0 * vComp v1 b1 * vComp v3 b2 * vComp v2 b3)) := by ac_rfl
  have e8 : s * r * r * s * (vComp v4 b0 * vComp v2 b1 * vComp v3 b2 * vComp v1 b3) =
            r * r * (s * s * (vComp v4 b0 * vComp v2 b1 * vComp v3 b2 * vComp v1 b3)) := by ac_rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  omega

/-- Helper: factored form of the 4-term antisymmetric product. -/
private theorem factor_4term (a1 a2 b1 b2 : Int) :
    a1 * b1 * a2 * b2 - a1 * b2 * a2 * b1 - a2 * b1 * a1 * b2 + a2 * b2 * a1 * b1 = 0 := by
  have h1 : a1 * b1 * a2 * b2 = a2 * b2 * a1 * b1 := by ac_rfl
  have h2 : a1 * b2 * a2 * b1 = a2 * b1 * a1 * b2 := by ac_rfl
  have h3 : a1 * b1 * a2 * b2 = a1 * b2 * a2 * b1 := by ac_rfl
  omega

private theorem factor_det_prod (u0 u1 v0 v1 w0 w1 z0 z1 : Int) :
    u0 * w0 * v1 * z1 - u0 * z0 * v1 * w1 - v0 * w0 * u1 * z1 + v0 * z0 * u1 * w1 =
    -((u0 * v1 - u1 * v0) * (z0 * w1 - z1 * w0)) := by
  simp only [Int.sub_mul, Int.mul_sub]
  have e1 : u0 * w0 * v1 * z1 = u0 * v1 * (z1 * w0) := by ac_rfl
  have e2 : u0 * z0 * v1 * w1 = u0 * v1 * (z0 * w1) := by ac_rfl
  have e3 : v0 * w0 * u1 * z1 = u1 * v0 * (z1 * w0) := by ac_rfl
  have e4 : v0 * z0 * u1 * w1 = u1 * v0 * (z0 * w1) := by ac_rfl
  omega

private theorem combine_singlet_neg (c s r A B : Int) :
    r * r * (c * c * (-A) + s * s * B) = -1 * (r * r) * (c * c * A - s * s * B) := by
  simp only [Int.mul_neg, Int.neg_mul, Int.mul_add, Int.mul_sub, Int.one_mul]
  omega

private theorem combine_singlet_pos (c s r A B : Int) :
    r * r * (c * c * A + s * s * (-B)) = 1 * (r * r) * (c * c * A - s * s * B) := by
  simp only [Int.mul_neg, Int.mul_add, Int.mul_sub, Int.one_mul]
  omega

/-- Theorem 7 (Exact 16-component output state of U4(c, s, r) for ALL c, s, r and ALL 4 states in Z^2):
    All 12 non-singlet coordinates vanish identically, and the 4 singlet-product coordinates
    equal plus/minus r^2 * u4_singlet_amp(c, s, v1, v2, v3, v4). -/
theorem u4_output_exact_all_states (c s r : Int) (v1 v2 v3 v4 : Int × Int) (b0 b1 b2 b3 : Bool) :
    u4_out_coord c s r v1 v2 v3 v4 b0 b1 b2 b3 =
    if b0 == b2 || b1 == b3 then 0
    else
      let sgn : Int := (if b0 then 1 else -1) * (if b1 then -1 else 1)
      sgn * (r * r) * u4_singlet_amp c s v1 v2 v3 v4 := by
  rw [u4_out_coord_eq_8terms]
  rcases v1 with ⟨x1, y1⟩; rcases v2 with ⟨x2, y2⟩
  rcases v3 with ⟨x3, y3⟩; rcases v4 with ⟨x4, y4⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  all_goals
    simp only [vComp, u4_singlet_amp, det2, beq_self_eq_true, Bool.true_or, Bool.or_true,
               Bool.false_eq_true, ite_true, ite_false]
  · -- F F F F
    have h1 := factor_4term x1 x3 x2 x4
    have h2 : -x3 * x1 * x4 * x2 + x3 * x2 * x4 * x1 + x4 * x1 * x3 * x2 - x4 * x2 * x3 * x1 = 0 := by
      have p := factor_4term x4 x3 x1 x2; simp only [Int.neg_mul]; omega
    rw [h1, h2]; simp
  · -- F F F T
    have h1 : x1 * x2 * x3 * y4 - x1 * x4 * x3 * y2 - x3 * x2 * x1 * y4 + x3 * x4 * x1 * y2 = 0 := by
      have a : x1 * x2 * x3 * y4 = x3 * x2 * x1 * y4 := by ac_rfl
      have b : x1 * x4 * x3 * y2 = x3 * x4 * x1 * y2 := by ac_rfl
      omega
    have h2 : -x3 * x1 * x4 * y2 + x3 * x2 * x4 * y1 + x4 * x1 * x3 * y2 - x4 * x2 * x3 * y1 = 0 := by
      have a : x3 * x1 * x4 * y2 = x4 * x1 * x3 * y2 := by ac_rfl
      have b : x3 * x2 * x4 * y1 = x4 * x2 * x3 * y1 := by ac_rfl
      simp only [Int.neg_mul]; omega
    rw [h1, h2]; simp
  · -- F F T F
    have h1 : x1 * x2 * y3 * x4 - x1 * x4 * y3 * x2 - x3 * x2 * y1 * x4 + x3 * x4 * y1 * x2 = 0 := by
      have a : x1 * x2 * y3 * x4 = x1 * x4 * y3 * x2 := by ac_rfl
      have b : x3 * x2 * y1 * x4 = x3 * x4 * y1 * x2 := by ac_rfl
      omega
    have h2 : -x3 * x1 * y4 * x2 + x3 * x2 * y4 * x1 + x4 * x1 * y3 * x2 - x4 * x2 * y3 * x1 = 0 := by
      have a : x3 * x1 * y4 * x2 = x3 * x2 * y4 * x1 := by ac_rfl
      have b : x4 * x1 * y3 * x2 = x4 * x2 * y3 * x1 := by ac_rfl
      simp only [Int.neg_mul]; omega
    rw [h1, h2]; simp
  · -- F F T T (singlet, sgn = -1)
    have p1 := factor_det_prod x1 y1 x3 y3 x2 y2 x4 y4
    have p2 : -x3 * x1 * y4 * y2 + x3 * x2 * y4 * y1 + x4 * x1 * y3 * y2 - x4 * x2 * y3 * y1 =
              (x4 * y3 - y4 * x3) * (x1 * y2 - y1 * x2) := by
      have h2 := factor_det_prod x4 y4 x3 y3 x2 y2 x1 y1
      simp only [Int.neg_mul] at *; omega
    rw [p1, p2]
    have hcomb := combine_singlet_neg c s r ((x1 * y3 - y1 * x3) * (x4 * y2 - y4 * x2))
                                            ((x4 * y3 - y4 * x3) * (x1 * y2 - y1 * x2))
    rw [Int.mul_assoc (c * c), Int.mul_assoc (s * s)]
    exact hcomb
  · -- F T F F
    have h1 : x1 * y2 * x3 * x4 - x1 * y4 * x3 * x2 - x3 * y2 * x1 * x4 + x3 * y4 * x1 * x2 = 0 := by
      have a : x1 * y2 * x3 * x4 = x3 * y2 * x1 * x4 := by ac_rfl
      have b : x1 * y4 * x3 * x2 = x3 * y4 * x1 * x2 := by ac_rfl
      omega
    have h2 : -x3 * y1 * x4 * x2 + x3 * y2 * x4 * x1 + x4 * y1 * x3 * x2 - x4 * y2 * x3 * x1 = 0 := by
      have a : x3 * y1 * x4 * x2 = x4 * y1 * x3 * x2 := by ac_rfl
      have b : x3 * y2 * x4 * x1 = x4 * y2 * x3 * x1 := by ac_rfl
      simp only [Int.neg_mul]; omega
    rw [h1, h2]; simp
  · -- F T F T
    have h1 : x1 * y2 * x3 * y4 - x1 * y4 * x3 * y2 - x3 * y2 * x1 * y4 + x3 * y4 * x1 * y2 = 0 := by
      have a : x1 * y2 * x3 * y4 = x3 * y2 * x1 * y4 := by ac_rfl
      have b : x1 * y4 * x3 * y2 = x3 * y4 * x1 * y2 := by ac_rfl
      omega
    have h2 : -x3 * y1 * x4 * y2 + x3 * y2 * x4 * y1 + x4 * y1 * x3 * y2 - x4 * y2 * x3 * y1 = 0 := by
      have a : x3 * y1 * x4 * y2 = x4 * y1 * x3 * y2 := by ac_rfl
      have b : x3 * y2 * x4 * y1 = x4 * y2 * x3 * y1 := by ac_rfl
      simp only [Int.neg_mul]; omega
    rw [h1, h2]; simp
  · -- F T T F (singlet, sgn = +1)
    have p1 : x1 * y2 * y3 * x4 - x1 * y4 * y3 * x2 - x3 * y2 * y1 * x4 + x3 * y4 * y1 * x2 =
              (x1 * y3 - y1 * x3) * (x4 * y2 - y4 * x2) := by
      have h1 := factor_det_prod x1 y1 x3 y3 x2 y2 x4 y4
      have a1 : x1 * y2 * y3 * x4 = x1 * x4 * y3 * y2 := by ac_rfl
      have a2 : x1 * y4 * y3 * x2 = x1 * x2 * y3 * y4 := by ac_rfl
      have a3 : x3 * y2 * y1 * x4 = x3 * x4 * y1 * y2 := by ac_rfl
      have a4 : x3 * y4 * y1 * x2 = x3 * x2 * y1 * y4 := by ac_rfl
      omega
    have p2 : -x3 * y1 * y4 * x2 + x3 * y2 * y4 * x1 + x4 * y1 * y3 * x2 - x4 * y2 * y3 * x1 =
              -((x4 * y3 - y4 * x3) * (x1 * y2 - y1 * x2)) := by
      have h2 := factor_det_prod x4 y4 x3 y3 x2 y2 x1 y1
      have a1 : x3 * y1 * y4 * x2 = x3 * x2 * y4 * y1 := by ac_rfl
      have a2 : x3 * y2 * y4 * x1 = x3 * x1 * y4 * y2 := by ac_rfl
      have a3 : x4 * y1 * y3 * x2 = x4 * x2 * y3 * y1 := by ac_rfl
      have a4 : x4 * y2 * y3 * x1 = x4 * x1 * y3 * y2 := by ac_rfl
      simp only [Int.neg_mul] at *; omega
    rw [p1, p2]
    have hcomb := combine_singlet_pos c s r ((x1 * y3 - y1 * x3) * (x4 * y2 - y4 * x2))
                                            ((x4 * y3 - y4 * x3) * (x1 * y2 - y1 * x2))
    rw [Int.mul_assoc (c * c), Int.mul_assoc (s * s)]
    exact hcomb
  · -- F T T T
    have h1 : x1 * y2 * y3 * y4 - x1 * y4 * y3 * y2 - x3 * y2 * y1 * y4 + x3 * y4 * y1 * y2 = 0 := by
      have a : x1 * y2 * y3 * y4 = x1 * y4 * y3 * y2 := by ac_rfl
      have b : x3 * y2 * y1 * y4 = x3 * y4 * y1 * y2 := by ac_rfl
      omega
    have h2 : -x3 * y1 * y4 * y2 + x3 * y2 * y4 * y1 + x4 * y1 * y3 * y2 - x4 * y2 * y3 * y1 = 0 := by
      have a : x3 * y1 * y4 * y2 = x3 * y2 * y4 * y1 := by ac_rfl
      have b : x4 * y1 * y3 * y2 = x4 * y2 * y3 * y1 := by ac_rfl
      simp only [Int.neg_mul]; omega
    rw [h1, h2]; simp
  · -- T F F F
    have h1 : y1 * x2 * x3 * x4 - y1 * x4 * x3 * x2 - y3 * x2 * x1 * x4 + y3 * x4 * x1 * x2 = 0 := by
      have a : y1 * x2 * x3 * x4 = y1 * x4 * x3 * x2 := by ac_rfl
      have b : y3 * x2 * x1 * x4 = y3 * x4 * x1 * x2 := by ac_rfl
      omega
    have h2 : -y3 * x1 * x4 * x2 + y3 * x2 * x4 * x1 + y4 * x1 * x3 * x2 - y4 * x2 * x3 * x1 = 0 := by
      have a : y3 * x1 * x4 * x2 = y3 * x2 * x4 * x1 := by ac_rfl
      have b : y4 * x1 * x3 * x2 = y4 * x2 * x3 * x1 := by ac_rfl
      simp only [Int.neg_mul]; omega
    rw [h1, h2]; simp
  · -- T F F T (singlet, sgn = +1)
    have p1 : y1 * x2 * x3 * y4 - y1 * x4 * x3 * y2 - y3 * x2 * x1 * y4 + y3 * x4 * x1 * y2 =
              (x1 * y3 - y1 * x3) * (x4 * y2 - y4 * x2) := by
      have h1 := factor_det_prod x1 y1 x3 y3 x2 y2 x4 y4
      have a1 : y1 * x2 * x3 * y4 = x3 * x2 * y1 * y4 := by ac_rfl
      have a2 : y1 * x4 * x3 * y2 = x3 * x4 * y1 * y2 := by ac_rfl
      have a3 : y3 * x2 * x1 * y4 = x1 * x2 * y3 * y4 := by ac_rfl
      have a4 : y3 * x4 * x1 * y2 = x1 * x4 * y3 * y2 := by ac_rfl
      omega
    have p2 : -y3 * x1 * x4 * y2 + y3 * x2 * x4 * y1 + y4 * x1 * x3 * y2 - y4 * x2 * x3 * y1 =
              -((x4 * y3 - y4 * x3) * (x1 * y2 - y1 * x2)) := by
      have h2 := factor_det_prod x4 y4 x3 y3 x2 y2 x1 y1
      have a1 : y3 * x1 * x4 * y2 = x4 * x1 * y3 * y2 := by ac_rfl
      have a2 : y3 * x2 * x4 * y1 = x4 * x2 * y3 * y1 := by ac_rfl
      have a3 : y4 * x1 * x3 * y2 = x3 * x1 * y4 * y2 := by ac_rfl
      have a4 : y4 * x2 * x3 * y1 = x3 * x2 * y4 * y1 := by ac_rfl
      simp only [Int.neg_mul] at *; omega
    rw [p1, p2]
    have hcomb := combine_singlet_pos c s r ((x1 * y3 - y1 * x3) * (x4 * y2 - y4 * x2))
                                            ((x4 * y3 - y4 * x3) * (x1 * y2 - y1 * x2))
    rw [Int.mul_assoc (c * c), Int.mul_assoc (s * s)]
    exact hcomb
  · -- T F T F
    have h1 : y1 * x2 * y3 * x4 - y1 * x4 * y3 * x2 - y3 * x2 * y1 * x4 + y3 * x4 * y1 * x2 = 0 := by
      have a : y1 * x2 * y3 * x4 = y3 * x2 * y1 * x4 := by ac_rfl
      have b : y1 * x4 * y3 * x2 = y3 * x4 * y1 * x2 := by ac_rfl
      omega
    have h2 : -y3 * x1 * y4 * x2 + y3 * x2 * y4 * x1 + y4 * x1 * y3 * x2 - y4 * x2 * y3 * x1 = 0 := by
      have a : y3 * x1 * y4 * x2 = y4 * x1 * y3 * x2 := by ac_rfl
      have b : y3 * x2 * y4 * x1 = y4 * x2 * y3 * x1 := by ac_rfl
      simp only [Int.neg_mul]; omega
    rw [h1, h2]; simp
  · -- T F T T
    have h1 : y1 * x2 * y3 * y4 - y1 * x4 * y3 * y2 - y3 * x2 * y1 * y4 + y3 * x4 * y1 * y2 = 0 := by
      have a : y1 * x2 * y3 * y4 = y3 * x2 * y1 * y4 := by ac_rfl
      have b : y1 * x4 * y3 * y2 = y3 * x4 * y1 * y2 := by ac_rfl
      omega
    have h2 : -y3 * x1 * y4 * y2 + y3 * x2 * y4 * y1 + y4 * x1 * y3 * y2 - y4 * x2 * y3 * y1 = 0 := by
      have a : y3 * x1 * y4 * y2 = y4 * x1 * y3 * y2 := by ac_rfl
      have b : y3 * x2 * y4 * y1 = y4 * x2 * y3 * y1 := by ac_rfl
      simp only [Int.neg_mul]; omega
    rw [h1, h2]; simp
  · -- T T F F (singlet, sgn = -1)
    have p1 : y1 * y2 * x3 * x4 - y1 * y4 * x3 * x2 - y3 * y2 * x1 * x4 + y3 * y4 * x1 * x2 =
              -((x1 * y3 - y1 * x3) * (x4 * y2 - y4 * x2)) := by
      have h1 := factor_det_prod x1 y1 x3 y3 x2 y2 x4 y4
      have a1 : y1 * y2 * x3 * x4 = x3 * x4 * y1 * y2 := by ac_rfl
      have a2 : y1 * y4 * x3 * x2 = x3 * x2 * y1 * y4 := by ac_rfl
      have a3 : y3 * y2 * x1 * x4 = x1 * x4 * y3 * y2 := by ac_rfl
      have a4 : y3 * y4 * x1 * x2 = x1 * x2 * y3 * y4 := by ac_rfl
      omega
    have p2 : -y3 * y1 * x4 * x2 + y3 * y2 * x4 * x1 + y4 * y1 * x3 * x2 - y4 * y2 * x3 * x1 =
              (x4 * y3 - y4 * x3) * (x1 * y2 - y1 * x2) := by
      have h2 := factor_det_prod x4 y4 x3 y3 x2 y2 x1 y1
      have a1 : y3 * y1 * x4 * x2 = x4 * x2 * y3 * y1 := by ac_rfl
      have a2 : y3 * y2 * x4 * x1 = x4 * x1 * y3 * y2 := by ac_rfl
      have a3 : y4 * y1 * x3 * x2 = x3 * x2 * y4 * y1 := by ac_rfl
      have a4 : y4 * y2 * x3 * x1 = x3 * x1 * y4 * y2 := by ac_rfl
      simp only [Int.neg_mul] at *; omega
    rw [p1, p2]
    have hcomb := combine_singlet_neg c s r ((x1 * y3 - y1 * x3) * (x4 * y2 - y4 * x2))
                                            ((x4 * y3 - y4 * x3) * (x1 * y2 - y1 * x2))
    rw [Int.mul_assoc (c * c), Int.mul_assoc (s * s)]
    exact hcomb
  · -- T T F T
    have h1 : y1 * y2 * x3 * y4 - y1 * y4 * x3 * y2 - y3 * y2 * x1 * y4 + y3 * y4 * x1 * y2 = 0 := by
      have a : y1 * y2 * x3 * y4 = y1 * y4 * x3 * y2 := by ac_rfl
      have b : y3 * y2 * x1 * y4 = y3 * y4 * x1 * y2 := by ac_rfl
      omega
    have h2 : -y3 * y1 * x4 * y2 + y3 * y2 * x4 * y1 + y4 * y1 * x3 * y2 - y4 * y2 * x3 * y1 = 0 := by
      have a : y3 * y1 * x4 * y2 = y3 * y2 * x4 * y1 := by ac_rfl
      have b : y4 * y1 * x3 * y2 = y4 * y2 * x3 * y1 := by ac_rfl
      simp only [Int.neg_mul]; omega
    rw [h1, h2]; simp
  · -- T T T F
    have h1 : y1 * y2 * y3 * x4 - y1 * y4 * y3 * x2 - y3 * y2 * y1 * x4 + y3 * y4 * y1 * x2 = 0 := by
      have a : y1 * y2 * y3 * x4 = y3 * y2 * y1 * x4 := by ac_rfl
      have b : y1 * y4 * y3 * x2 = y3 * y4 * y1 * x2 := by ac_rfl
      omega
    have h2 : -y3 * y1 * y4 * x2 + y3 * y2 * y4 * x1 + y4 * y1 * y3 * x2 - y4 * y2 * y3 * x1 = 0 := by
      have a : y3 * y1 * y4 * x2 = y4 * y1 * y3 * x2 := by ac_rfl
      have b : y3 * y2 * y4 * x1 = y4 * y2 * y3 * x1 := by ac_rfl
      simp only [Int.neg_mul]; omega
    rw [h1, h2]; simp
  · -- T T T T
    have h1 := factor_4term y1 y3 y2 y4
    have h2 : -y3 * y1 * y4 * y2 + y3 * y2 * y4 * y1 + y4 * y1 * y3 * y2 - y4 * y2 * y3 * y1 = 0 := by
      have p := factor_4term y4 y3 y1 y2; simp only [Int.neg_mul]; omega
    rw [h1, h2]; simp

/-- Theorem 8 (Universal zero-probability iff cross-ratio criterion for U4):
    For ALL c, s, r with r != 0 and ALL v1, v2, v3, v4 in Z^2,
    all 16 output coordinates vanish iff c^2*det(v1,v3)*det(v4,v2) = s^2*det(v4,v3)*det(v1,v2). -/
theorem u4_zero_iff_cross_ratio (c s r : Int) (hr : r ≠ 0) (v1 v2 v3 v4 : Int × Int) :
    (∀ b0 b1 b2 b3 : Bool, u4_out_coord c s r v1 v2 v3 v4 b0 b1 b2 b3 = 0) ↔
    u4_singlet_amp c s v1 v2 v3 v4 = 0 := by
  constructor
  · intro hall
    have h0 := hall true false false true
    rw [u4_output_exact_all_states] at h0
    simp at h0
    rcases Int.mul_eq_zero.mp h0 with hr2 | hamp
    · rcases Int.mul_eq_zero.mp hr2 with h1 | h1 <;> exact absurd h1 hr
    · exact hamp
  · intro hamp b0 b1 b2 b3
    rw [u4_output_exact_all_states, hamp]
    split <;> simp

/-- Theorem 9 (Balanced Layer-1 obstruction via Plucker identity):
    When c^2 = s^2 != 0 and r != 0 (i.e., 50:50 beam splitter alpha = pi/4),
    the output vanishes iff det(v1, v4) = 0 or det(v2, v3) = 0 (an indistinguishable pair exists). -/
theorem u4_balanced_forces_indistinguishable
    (c s r : Int) (hr : r ≠ 0) (hc : c ≠ 0) (hbal : c * c = s * s)
    (v1 v2 v3 v4 : Int × Int) :
    (∀ b0 b1 b2 b3 : Bool, u4_out_coord c s r v1 v2 v3 v4 b0 b1 b2 b3 = 0) ↔
    (det2 v1 v4 = 0 ∨ det2 v2 v3 = 0) := by
  rw [u4_zero_iff_cross_ratio c s r hr v1 v2 v3 v4]
  have hamp : u4_singlet_amp c s v1 v2 v3 v4 = -(c * c) * (det2 v1 v4 * det2 v2 v3) := by
    unfold u4_singlet_amp
    rw [← hbal]
    have hp := plucker_identity_int v1 v2 v3 v4
    have e1 : c * c * det2 v1 v3 * det2 v4 v2 - c * c * det2 v4 v3 * det2 v1 v2 =
              (c * c) * (det2 v1 v3 * det2 v4 v2 - det2 v4 v3 * det2 v1 v2) := by
      rw [Int.mul_sub, Int.mul_assoc (c * c), Int.mul_assoc (c * c)]
    rw [e1, hp, Int.mul_neg, Int.neg_mul]
  rw [hamp]
  have hc2 : -(c * c) ≠ 0 := by
    intro h0
    have h1 : c * c = 0 := by omega
    rcases Int.mul_eq_zero.mp h1 with h2 | h2 <;> exact hc h2
  constructor
  · intro h0
    have hprod : det2 v1 v4 * det2 v2 v3 = 0 := (Int.mul_eq_zero.mp h0).resolve_left hc2
    exact Int.mul_eq_zero.mp hprod
  · intro h0
    rcases h0 with h1 | h2
    · rw [h1]; simp
    · rw [h2]; simp

/-- Theorem 10 (Exact N=4 Pythagorean 3-4-5 witness, perturbation fragility for ALL delta in Z,
    and anti-HOM restoration):
    With (c, s, r) = (4, 3, 5) and v1=(1,0), v2=(1,2), v3(delta)=(1,9+delta), v4=(1,1):
    (a) For ALL delta in Int, output vanishes iff delta = 0;
    (b) Singlet amplitude is -2 * delta;
    (c) Making photons 1 and 4 indistinguishable (v4 = v1) gives nonzero amplitude 126 != 0. -/
theorem u4_pythagorean_witness_and_fragility (delta : Int) :
    ((∀ b0 b1 b2 b3 : Bool, u4_out_coord 4 3 5 (1, 0) (1, 2) (1, 9 + delta) (1, 1) b0 b1 b2 b3 = 0) ↔ delta = 0) ∧
    (u4_singlet_amp 4 3 (1, 0) (1, 2) (1, 9 + delta) (1, 1) = -2 * delta) ∧
    (u4_singlet_amp 4 3 (1, 0) (1, 2) (1, 9) (1, 0) = 126) := by
  have h1 : u4_singlet_amp 4 3 (1, 0) (1, 2) (1, 9 + delta) (1, 1) = -2 * delta := by
    unfold u4_singlet_amp det2; omega
  have h2 : u4_singlet_amp 4 3 (1, 0) (1, 2) (1, 9) (1, 0) = 126 := by
    unfold u4_singlet_amp det2; omega
  refine ⟨?_, h1, h2⟩
  rw [u4_zero_iff_cross_ratio 4 3 5 (by decide)]
  rw [h1]
  constructor
  · intro h; omega
  · intro h; omega

/-- Scaled 3x3 circulant matrix 7 * W3 in M_3(Z) for the genuinely 6-photon collective Family III. -/
def W3_int (i j : Fin 3) : Int :=
  match i.val, j.val with
  | 0, 0 => 3  | 0, 1 => -2 | 0, 2 => 6
  | 1, 0 => 6  | 1, 1 => 3  | 1, 2 => -2
  | 2, 0 => -2 | 2, 1 => 6  | 2, 2 => 3
  | _, _ => 0

def W3_col_dot (j k : Fin 3) : Int :=
  W3_int 0 j * W3_int 0 k + W3_int 1 j * W3_int 1 k + W3_int 2 j * W3_int 2 k

/-- Theorem 11 (N=6 genuinely collective rational circulant W3 in SO(3, Q)):
    (a) (7*W3)^T (7*W3) = 49 * I_3;
    (b) All 6 permutation terms of (7*W3) o (44*D) are strictly nonzero and sum to 0;
    (c) per(|7*W3|^2) = 51337 > 0 (so P_dist(U6) = 51337/(8*7^6) = 51337/941192 > 0). -/
theorem w3_circulant_n6_collective_zero :
    (∀ j k : Fin 3, W3_col_dot j k = if j = k then 49 else 0) ∧
    (let d (k j : Fin 3) : Int :=
       let yk : Int := match k.val with | 0 => 132 | 1 => 220 | _ => 57
       let xj : Int := match j.val with | 0 => 0 | 1 => 44 | _ => 88
       W3_int k j * (yk - xj)
     let t0 := d 0 0 * d 1 1 * d 2 2
     let t1 := d 0 0 * d 1 2 * d 2 1
     let t2 := d 0 1 * d 1 0 * d 2 2
     let t3 := d 0 1 * d 1 2 * d 2 0
     let t4 := d 0 2 * d 1 0 * d 2 1
     let t5 := d 0 2 * d 1 1 * d 2 0
     t0 ≠ 0 ∧ t1 ≠ 0 ∧ t2 ≠ 0 ∧ t3 ≠ 0 ∧ t4 ≠ 0 ∧ t5 ≠ 0 ∧
     t0 + t1 + t2 + t3 + t4 + t5 = 0) ∧
    (let sq (k j : Fin 3) : Int := W3_int k j * W3_int k j
     sq 0 0 * sq 1 1 * sq 2 2 + sq 0 0 * sq 1 2 * sq 2 1 +
     sq 0 1 * sq 1 0 * sq 2 2 + sq 0 1 * sq 1 2 * sq 2 0 +
     sq 0 2 * sq 1 0 * sq 2 1 + sq 0 2 * sq 1 1 * sq 2 0 = 51337) := by
  refine ⟨by decide, by decide, by decide⟩

/-- Theorem 12 (Universal Mobius contraction step for ALL m >= 2 in Family III with (c, s) = (12/13, 5/13)):
    In cleared-denominator integer form (multiplying rationals r, y, x by common positive denominator q > 0):
    If m >= 2, q > 0, (3m - 1)*q <= R <= (3m + 2)*q, 3m*q <= Y <= (3m + 1)*q, and 0 <= X <= (m - 2)*q,
    then D := 144*(R - X) - 25*(Y - X) > 0 and |25*(Y - X)*(R - Y)| < q * D (so |r_next - y| < 1). -/
theorem mobius_contraction_step_all_m
    (m q R Y X : Int)
    (hm : m ≥ 2) (hq : q > 0)
    (hR_lo : (3 * m - 1) * q ≤ R) (hR_hi : R ≤ (3 * m + 2) * q)
    (hY_lo : 3 * m * q ≤ Y) (hY_hi : Y ≤ (3 * m + 1) * q)
    (hX_lo : 0 ≤ X) (hX_hi : X ≤ (m - 2) * q) :
    let D := 144 * (R - X) - 25 * (Y - X)
    let N := 25 * (Y - X) * (R - Y)
    D > 0 ∧ -q * D < N ∧ N < q * D := by
  intro D N
  have h3mq : 3 * m * q = 3 * (m * q) := Int.mul_assoc 3 m q
  have h2mq : 2 * m * q = 2 * (m * q) := Int.mul_assoc 2 m q
  have hRX_lb : (2 * m + 1) * q ≤ R - X := by
    have h1 : (3 * m - 1) * q - (m - 2) * q = (2 * m + 1) * q := by
      simp only [Int.sub_mul, Int.add_mul, Int.one_mul]; rw [h3mq, h2mq]; omega
    omega
  have hYX_ub : Y - X ≤ (3 * m + 1) * q := by omega
  have hYX_lb : (2 * m + 2) * q ≤ Y - X := by
    have h1 : 3 * m * q - (m - 2) * q = (2 * m + 2) * q := by
      simp only [Int.sub_mul, Int.add_mul]; rw [h3mq, h2mq]; omega
    omega
  have hratio : 2 * (Y - X) ≤ 3 * (R - X) := by
    have hdiff : 3 * ((2 * m + 1) * q) - 2 * ((3 * m + 1) * q) = q := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul]; rw [h3mq, h2mq]; omega
    omega
  have hRX_pos : 0 < R - X := by
    have h1 : 0 < (2 * m + 1) * q := Int.mul_pos (by omega) hq
    omega
  have hYX_pos : 0 < Y - X := by
    have h1 : 0 < (2 * m + 2) * q := Int.mul_pos (by omega) hq
    omega
  have hD_lb : 213 * (R - X) ≤ 2 * D := by
    have hDdef : D = 144 * (R - X) - 25 * (Y - X) := rfl
    omega
  have hD_pos : D > 0 := by omega
  have hRY_hi : R - Y ≤ 2 * q := by
    have h1 : (3 * m + 2) * q - 3 * m * q = 2 * q := by
      simp only [Int.add_mul]; omega
    omega
  have hRY_lo : -2 * q ≤ R - Y := by
    have h1 : (3 * m - 1) * q - (3 * m + 1) * q = -2 * q := by
      simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.neg_mul]; omega
    omega
  have hN_ub1 : N ≤ 25 * (Y - X) * (2 * q) := by
    have hcoeff : 0 ≤ 25 * (Y - X) := by omega
    exact Int.mul_le_mul_of_nonneg_left hRY_hi hcoeff
  have hN_lb1 : 25 * (Y - X) * (-2 * q) ≤ N := by
    have hcoeff : 0 ≤ 25 * (Y - X) := by omega
    exact Int.mul_le_mul_of_nonneg_left hRY_lo hcoeff
  have h25_ratio : 50 * q * (2 * (Y - X)) ≤ 50 * q * (3 * (R - X)) := by
    have h50 : 0 ≤ 50 * q := by omega
    exact Int.mul_le_mul_of_nonneg_left hratio h50
  have hqD_lb : q * (213 * (R - X)) ≤ q * (2 * D) :=
    Int.mul_le_mul_of_nonneg_left hD_lb (by omega)
  have hqRX_pos : 0 < q * (R - X) := Int.mul_pos hq hRX_pos
  have e2 : 50 * q * (3 * (R - X)) = 150 * (q * (R - X)) := by
    have : (50 : Int) * 3 = 150 := by decide
    rw [← this]; ac_rfl
  have e3 : q * (213 * (R - X)) = 213 * (q * (R - X)) := by ac_rfl
  have e4 : q * (2 * D) = 2 * (q * D) := by ac_rfl
  have hN_hi : N < q * D := by
    have e1 : 2 * (25 * (Y - X) * (2 * q)) = 50 * q * (2 * (Y - X)) := by
      have : (2 : Int) * 25 = 50 := by decide
      rw [← this]; ac_rfl
    omega
  have hN_lo : -q * D < N := by
    have e1 : 2 * (25 * (Y - X) * (-2 * q)) = -(50 * q * (2 * (Y - X))) := by
      have : (2 : Int) * 25 = 50 := by decide
      simp only [Int.neg_mul, Int.mul_neg]
      rw [← this]; congr 1; ac_rfl
    have e5 : -q * D = -(q * D) := Int.neg_mul q D
    omega
  exact ⟨hD_pos, hN_lo, hN_hi⟩

end ShchesnovichZeroProb
