/-
  D4DiscreteDiscreteDiscrete2x2MatrixExponentialNilpotentTraceBridge.lean
  Constructive Flagship Bridge #377 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x2 Traceless Matrix Algebra (Universal Algebraic Origin of su(2) Exponential & Pauli Clifford Law!):
  For ANY traceless 2x2 matrices A = [[a, b], [c, -a]] and B = [[p, q], [r, -p]] ∈ sl_2(Z):
  - Exact square law: A^2 = -det(A) I_2 = (a^2 + b c) I_2 (basis of exp(θ A) = cos(θ) I + sin(θ) A!),
  - Exact universal Clifford anticommutator: A B + B A = Tr(A B) I_2 = (2 a p + b r + c q) I_2,
  - Exact nilpotent criterion: a^2 + b c = 0 ⟹ A^2 = 0!
-/

namespace D4DiscreteDiscreteDiscrete2x2MatrixExponentialNilpotentTraceBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mAdd (X Y : M2) : M2 := ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩
def mMul (X Y : M2) : M2 :=
  ⟨ X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
    X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d ⟩
def mTr (X : M2) : Int := X.a + X.d
def mDet (X : M2) : Int := X.a * X.d - X.b * X.c
def mScalar (k : Int) : M2 := ⟨k, 0, 0, k⟩

/-- Theorem 1: Exact traceless 2x2 square identity A^2 = -det(A) I_2 for ALL A = [[a,b],[c,-a]] ∈ sl_2(Z)! -/
theorem traceless_mat2_square_equals_neg_det_id (a b c : Int) :
    let A : M2 := ⟨a, b, c, -a⟩
    mMul A A = mScalar (-mDet A) := by
  simp only [mMul, mScalar, mDet]; grind

/-- Theorem 2: Exact universal 2x2 traceless Clifford anticommutator law
    A B + B A = Tr(A B) I_2 for ALL traceless A, B ∈ sl_2(Z)! -/
theorem traceless_mat2_clifford_anticommutator (a b c p q r : Int) :
    let A : M2 := ⟨a, b, c, -a⟩
    let B : M2 := ⟨p, q, r, -p⟩
    mAdd (mMul A B) (mMul B A) = mScalar (mTr (mMul A B)) := by
  simp only [mAdd, mMul, mScalar, mTr]; grind

/-- Theorem 3: Exact nilpotent 2x2 square-zero law: Tr(A) = 0 ∧ det(A) = 0 ⟹ A^2 = 0! -/
theorem traceless_mat2_nilpotent_square_zero (a b c : Int) (hdet : -a * a - b * c = 0) :
    let A : M2 := ⟨a, b, c, -a⟩
    mMul A A = mScalar 0 := by
  simp only []
  have h := traceless_mat2_square_equals_neg_det_id a b c
  simp only [mDet] at h
  have hd : -(a * (-a) - b * c) = 0 := by grind
  rw [h, hd]

end D4DiscreteDiscreteDiscrete2x2MatrixExponentialNilpotentTraceBridge
