/-
  D4DiscreteCauchyBinetDeterminantMultiplicativityBridge.lean
  Constructive Flagship Bridge #238 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x2 matrix algebra underlying Wilson-loop gauge invariance & SL(2) volume preservation:
  - Exact determinant multiplicativity det(A * B) = det(A) * det(B) for ALL A, B ∈ M_2(Z),
  - Exact adjugate inverse identity A * adj(A) = det(A) * I_2 (Cramer's rule / SL(2) inverse!),
  - Exact trace cyclicity tr(A * B) = tr(B * A) and transpose invariance det(A^T) = det(A)
    (exact gauge-invariance of Wilson loops tr(g U g^{-1}) = tr(U)!).
-/

namespace D4DiscreteCauchyBinetDeterminantMultiplicativityBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

private theorem M2.ext {x y : M2}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only at ha hb hc hd; rw [ha, hb, hc, hd]

def M2.mul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def M2.det (x : M2) : Int := x.a * x.d - x.b * x.c
def M2.tr (x : M2) : Int := x.a + x.d
def M2.adj (x : M2) : M2 := ⟨x.d, -x.b, -x.c, x.a⟩
def M2.transp (x : M2) : M2 := ⟨x.a, x.c, x.b, x.d⟩
def M2.scaleId (s : Int) : M2 := ⟨s, 0, 0, s⟩

/-- Theorem 1: Exact 2x2 determinant multiplicativity det(A * B) = det(A) * det(B)
    for ALL A, B ∈ M_2(Z)! -/
theorem m2_det_multiplicative (A B : M2) :
    M2.det (M2.mul A B) = M2.det A * M2.det B := by
  cases A with
  | mk a1 b1 c1 d1 =>
    cases B with
    | mk a2 b2 c2 d2 =>
      simp only [M2.det, M2.mul, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      have cr : ∀ u1 u2 v1 v2 : Int, (u1 * v1) * (u2 * v2) = (u1 * u2) * (v1 * v2) := by
        intro u1 u2 v1 v2
        rw [Int.mul_assoc u1 v1 (u2 * v2), Int.mul_left_comm v1 u2 v2, ← Int.mul_assoc u1 u2 (v1 * v2)]
      rw [cr a1 c1 a2 b2, cr a1 d1 a2 d2, cr b1 c1 c2 b2, cr b1 d1 c2 d2,
          cr a1 c1 b2 a2, cr a1 d1 b2 c2, cr b1 c1 d2 a2, cr b1 d1 d2 c2]
      rw [Int.mul_comm b2 a2, Int.mul_comm c2 b2, Int.mul_comm d2 a2, Int.mul_comm d2 c2]
      omega

/-- Theorem 2: Exact adjugate identity A * adj(A) = det(A) * I_2 and adj(A) * A = det(A) * I_2! -/
theorem m2_adjugate_cramer_identity (A : M2) :
    (M2.mul A (M2.adj A) = M2.scaleId (M2.det A)) ∧
    (M2.mul (M2.adj A) A = M2.scaleId (M2.det A)) := by
  cases A with
  | mk a b c d =>
    constructor
    · apply M2.ext
      · simp only [M2.mul, M2.adj, M2.scaleId, M2.det, Int.mul_neg]; omega
      · simp only [M2.mul, M2.adj, M2.scaleId, Int.mul_neg]; rw [Int.mul_comm b a]; omega
      · simp only [M2.mul, M2.adj, M2.scaleId, Int.mul_neg]; rw [Int.mul_comm d c]; omega
      · simp only [M2.mul, M2.adj, M2.scaleId, M2.det, Int.mul_neg]
        rw [Int.mul_comm c b, Int.mul_comm d a]; omega
    · apply M2.ext
      · simp only [M2.mul, M2.adj, M2.scaleId, M2.det, Int.neg_mul]
        rw [Int.mul_comm d a]; omega
      · simp only [M2.mul, M2.adj, M2.scaleId, Int.neg_mul]; rw [Int.mul_comm d b]; omega
      · simp only [M2.mul, M2.adj, M2.scaleId, Int.neg_mul]; rw [Int.mul_comm c a]; omega
      · simp only [M2.mul, M2.adj, M2.scaleId, M2.det, Int.neg_mul]
        rw [Int.mul_comm c b]; omega

/-- Theorem 3: Exact trace cyclicity tr(A * B) = tr(B * A) and transpose determinant invariance
    det(A^T) = det(A) (Wilson-loop gauge invariance foundation)! -/
theorem m2_trace_cyclicity_and_det_transpose (A B : M2) :
    (M2.tr (M2.mul A B) = M2.tr (M2.mul B A)) ∧
    (M2.det (M2.transp A) = M2.det A) := by
  cases A with
  | mk a1 b1 c1 d1 =>
    cases B with
    | mk a2 b2 c2 d2 =>
      constructor
      · simp only [M2.tr, M2.mul]
        rw [Int.mul_comm a2 a1, Int.mul_comm b2 c1, Int.mul_comm c2 b1, Int.mul_comm d2 d1]
        omega
      · simp only [M2.det, M2.transp]
        rw [Int.mul_comm c1 b1]

end D4DiscreteCauchyBinetDeterminantMultiplicativityBridge
