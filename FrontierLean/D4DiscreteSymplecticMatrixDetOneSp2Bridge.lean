/-
  D4DiscreteSymplecticMatrixDetOneSp2Bridge.lean
  Constructive Flagship Bridge #218 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact symplectic group Sp(2, Z) = SL(2, Z) underpinning HMC phase-space volume preservation:
  - Standard canonical symplectic form J = [[0, 1], [-1, 0]] satisfies J^2 = -I_2 and J^T = -J,
  - Exact UNIVERSAL identity for ALL 2x2 matrices M over Int:
      M^T * J * M = det(M) * J!
  - Direct consequence: M preserves the symplectic 2-form (M^T J M = J) IF AND ONLY IF
    det(M) = 1 (Liouville volume preservation <=> symplecticity in 2D phase space!),
  - Exact group closure of Sp(2, Z) under matrix multiplication (composition of HMC leapfrog steps!).
-/

namespace D4DiscreteSymplecticMatrixDetOneSp2Bridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def M2.id : M2 := ⟨1, 0, 0, 1⟩
def M2.negId : M2 := ⟨-1, 0, 0, -1⟩
def M2.J : M2 := ⟨0, 1, -1, 0⟩
def M2.det (X : M2) : Int := X.a * X.d - X.b * X.c
def M2.trp (X : M2) : M2 := ⟨X.a, X.c, X.b, X.d⟩
def M2.scale (k : Int) (X : M2) : M2 := ⟨k * X.a, k * X.b, k * X.c, k * X.d⟩
def M2.mul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

private theorem M2.ext {X Y : M2} (ha : X.a = Y.a) (hb : X.b = Y.b)
    (hc : X.c = Y.c) (hd : X.d = Y.d) : X = Y := by
  cases X; cases Y; simp only at ha hb hc hd; rw [ha, hb, hc, hd]

/-- Theorem 1: Exact canonical symplectic form properties J^2 = -I_2 and det(J) = 1. -/
theorem symplectic_form_J_properties :
    (M2.mul M2.J M2.J = M2.negId) ∧ (M2.det M2.J = 1) := by
  exact ⟨rfl, rfl⟩

/-- Theorem 2: Exact universal identity M^T * J * M = det(M) * J for ALL 2x2 matrices M! -/
theorem sp2_transpose_J_mul_exact (M : M2) :
    M2.mul (M2.mul (M2.trp M) M2.J) M = M2.scale (M2.det M) M2.J := by
  cases M with
  | mk a b c d =>
    apply M2.ext
    · simp only [M2.mul, M2.trp, M2.J, M2.scale, M2.det,
                 Int.mul_zero, Int.mul_one, Int.mul_neg, Int.neg_mul, Int.add_zero, Int.zero_add]
      rw [Int.mul_comm c a]; omega
    · simp only [M2.mul, M2.trp, M2.J, M2.scale, M2.det,
                 Int.mul_zero, Int.mul_one, Int.mul_neg, Int.neg_mul, Int.add_zero, Int.zero_add]
      rw [Int.mul_comm c b]; omega
    · simp only [M2.mul, M2.trp, M2.J, M2.scale, M2.det,
                 Int.mul_zero, Int.mul_one, Int.mul_neg, Int.neg_mul, Int.add_zero, Int.zero_add]
      rw [Int.mul_comm d a]; omega
    · simp only [M2.mul, M2.trp, M2.J, M2.scale, M2.det,
                 Int.mul_zero, Int.mul_one, Int.mul_neg, Int.neg_mul, Int.add_zero, Int.zero_add]
      rw [Int.mul_comm d b]; omega

/-- Theorem 3: Exact equivalence M ∈ Sp(2, Z)  <==>  det(M) = 1! -/
theorem sp2_iff_det_eq_one (M : M2) :
    M2.mul (M2.mul (M2.trp M) M2.J) M = M2.J ↔ M2.det M = 1 := by
  rw [sp2_transpose_J_mul_exact]
  constructor
  · intro h
    have hb := congrArg M2.b h
    simp only [M2.scale, M2.J, Int.mul_one] at hb
    exact hb
  · intro h
    rw [h]
    rfl

/-- Theorem 4: Exact Sp(2, Z) closure under matrix multiplication (every multi-step
    symplectic HMC trajectory remains strictly symplectic with det = 1!). -/
theorem sp2_closed_under_composition (A B : M2)
    (hA : M2.mul (M2.mul (M2.trp A) M2.J) A = M2.J)
    (hB : M2.mul (M2.mul (M2.trp B) M2.J) B = M2.J) :
    M2.mul (M2.mul (M2.trp (M2.mul A B)) M2.J) (M2.mul A B) = M2.J := by
  have hdA : M2.det A = 1 := (sp2_iff_det_eq_one A).mp hA
  have hdB : M2.det B = 1 := (sp2_iff_det_eq_one B).mp hB
  apply (sp2_iff_det_eq_one (M2.mul A B)).mpr
  have hmul : M2.det (M2.mul A B) = M2.det A * M2.det B := by
    cases A with
    | mk a1 b1 c1 d1 =>
      cases B with
      | mk a2 b2 c2 d2 =>
        simp only [M2.det, M2.mul, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
        have h1 : a1 * a2 * (c1 * b2) = a1 * b2 * (c1 * a2) := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm a2 c1 b2, Int.mul_comm a2 b2, Int.mul_left_comm b2 c1 a2]
        have h2 : b1 * c2 * (d1 * d2) = b1 * d2 * (d1 * c2) := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm c2 d1 d2, Int.mul_comm c2 d2, Int.mul_left_comm d2 d1 c2]
        have h3 : a1 * a2 * (d1 * d2) = a1 * d1 * (a2 * d2) := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm a2 d1 d2]
        have h4 : b1 * c2 * (c1 * b2) = b1 * c1 * (b2 * c2) := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm c2 c1 b2, Int.mul_comm c2 b2]
        have h5 : a1 * b2 * (d1 * c2) = a1 * d1 * (b2 * c2) := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm b2 d1 c2]
        have h6 : b1 * d2 * (c1 * a2) = b1 * c1 * (a2 * d2) := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm d2 c1 a2, Int.mul_comm d2 a2]
        rw [h1, h2, h3, h4, h5, h6]
        omega
  rw [hmul, hdA, hdB]
  rfl

end D4DiscreteSymplecticMatrixDetOneSp2Bridge
