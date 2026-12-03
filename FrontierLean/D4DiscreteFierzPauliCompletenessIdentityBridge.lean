/-
  D4DiscreteFierzPauliCompletenessIdentityBridge.lean
  Constructive Flagship Bridge #242 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x2 Pauli / SU(2) Fierz completeness & Mandelstam Wilson-loop trace identities over Z:
  - Basis {I, σ_1, σ_3, ε} of M_2(Z),
  - Exact Frobenius completeness identity for ALL A, B ∈ M_2(Z):
      2 * tr(A^T B) = tr(A) tr(B) + tr(A σ1) tr(B σ1) + tr(A σ3) tr(B σ3) + tr(A ε^T) tr(B ε^T)!
  - Exact traceless su(2) Fierz identity when tr(A) = tr(B) = 0,
  - Exact Mandelstam / SU(2) Wilson-loop trace-product identity:
      tr(A) * tr(B) = tr(A * B) + tr(A * adj(B)) for ALL A, B ∈ M_2(Z)!
-/

namespace D4DiscreteFierzPauliCompletenessIdentityBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def M2.mul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def M2.tr (x : M2) : Int := x.a + x.d
def M2.transp (x : M2) : M2 := ⟨x.a, x.c, x.b, x.d⟩
def M2.adj (x : M2) : M2 := ⟨x.d, -x.b, -x.c, x.a⟩

def sig1 : M2 := ⟨0, 1, 1, 0⟩
def sig3 : M2 := ⟨1, 0, 0, -1⟩
def epsT : M2 := ⟨0, 1, -1, 0⟩

/-- Theorem 1: Exact 2x2 Pauli / Fierz completeness identity for ALL A, B ∈ M_2(Z):
    2 * tr(A^T B) = tr(A) tr(B) + tr(A σ1) tr(B σ1) + tr(A σ3) tr(B σ3) + tr(A ε^T) tr(B ε^T)! -/
theorem pauli_fierz_completeness_exact (A B : M2) :
    2 * M2.tr (M2.mul (M2.transp A) B) =
    M2.tr A * M2.tr B +
    M2.tr (M2.mul A sig1) * M2.tr (M2.mul B sig1) +
    M2.tr (M2.mul A sig3) * M2.tr (M2.mul B sig3) +
    M2.tr (M2.mul A epsT) * M2.tr (M2.mul B epsT) := by
  cases A with
  | mk a1 b1 c1 d1 =>
    cases B with
    | mk a2 b2 c2 d2 =>
      simp only [M2.tr, M2.mul, M2.transp, sig1, sig3, epsT,
                 Int.mul_one, Int.mul_zero, Int.neg_mul, Int.mul_neg,
                 Int.add_zero, Int.zero_add, Int.mul_add, Int.add_mul]
      omega

/-- Theorem 2: Exact traceless su(2) Fierz contraction (when tr(A) = 0 and tr(B) = 0):
    2 * tr(A^T B) = tr(A σ1) tr(B σ1) + tr(A σ3) tr(B σ3) + tr(A ε^T) tr(B ε^T)! -/
theorem traceless_su2_fierz_contraction (A B : M2) (hA : M2.tr A = 0) (hB : M2.tr B = 0) :
    2 * M2.tr (M2.mul (M2.transp A) B) =
    M2.tr (M2.mul A sig1) * M2.tr (M2.mul B sig1) +
    M2.tr (M2.mul A sig3) * M2.tr (M2.mul B sig3) +
    M2.tr (M2.mul A epsT) * M2.tr (M2.mul B epsT) := by
  have hf := pauli_fierz_completeness_exact A B
  rw [hA, hB, Int.zero_mul, Int.zero_add] at hf
  exact hf

/-- Theorem 3: Exact Mandelstam / SU(2) Wilson-loop trace-product identity:
    tr(A) * tr(B) = tr(A * B) + tr(A * adj(B)) for ALL A, B ∈ M_2(Z)
    (specializes to tr(U) tr(V) = tr(U V) + tr(U V^{-1}) on SL(2)/SU(2)!) -/
theorem mandelstam_wilson_loop_trace_product (A B : M2) :
    M2.tr A * M2.tr B = M2.tr (M2.mul A B) + M2.tr (M2.mul A (M2.adj B)) := by
  cases A with
  | mk a1 b1 c1 d1 =>
    cases B with
    | mk a2 b2 c2 d2 =>
      simp only [M2.tr, M2.mul, M2.adj, Int.mul_neg, Int.mul_add, Int.add_mul]
      omega

end D4DiscreteFierzPauliCompletenessIdentityBridge
