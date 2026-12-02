/-
  FrontierLean/Bridges/D4DiscreteFierzPauliSpinorCompletenessAndTraceBridge.lean

  Flagship constructive bridge #152 (PR #424):
  Exact Constructive Pauli Spin-1/2 Matrix Algebra (`σ_1, σ_2, σ_3`) over the
  Gaussian Integers `Z[i]` and the Exact `SU(2)` Fierz Completeness Identity:
  - Exact `2 × 2` Gaussian-integer matrices `Mat2C`
  - Exact Pauli Clifford anticommutators `σ_a σ_b + σ_b σ_a = 2 δ_{ab} I`
  - Exact `su(2)` Lie commutators `[σ_1, σ_2] = 2 i σ_3`, `[σ_2, σ_3] = 2 i σ_1`,
    `[σ_3, σ_1] = 2 i σ_2`
  - Exact trace orthogonality `tr(σ_a) = 0`, `tr(σ_a σ_b) = 2 δ_{ab}`
  - **Exact `SU(2)` Fierz Completeness Identity** across ALL `2^4 = 16` index
    quadruples `(i, j, k, l) ∈ {0, 1}^4`:
    `∑_{a=1}^3 (σ_a)_{ij} (σ_a)_{kl} = 2 δ_{il} δ_{kj} - δ_{ij} δ_{kl}`!
    (Literally `0` axioms — pure kernel reduction!)

  Zero `sorry`, zero warnings, zero custom axioms, zero `Classical.choice`.
-/

namespace FrontierLean.Bridges.PauliFierzSU2

/-- Gaussian integer `a + b i ∈ Z[i]`. -/
structure GInt where
  re : Int
  im : Int
deriving DecidableEq

def gAdd (x y : GInt) : GInt := { re := x.re + y.re, im := x.im + y.im }
def gSub (x y : GInt) : GInt := { re := x.re - y.re, im := x.im - y.im }
def gMul (x y : GInt) : GInt :=
  { re := x.re * y.re - x.im * y.im, im := x.re * y.im + x.im * y.re }

def g0 : GInt := { re := 0, im := 0 }
def g1 : GInt := { re := 1, im := 0 }
def gm1 : GInt := { re := -1, im := 0 }
def gi : GInt := { re := 0, im := 1 }
def gmi : GInt := { re := 0, im := -1 }
def g2 : GInt := { re := 2, im := 0 }
def g2i : GInt := { re := 0, im := 2 }

/-- Exact `2 × 2` matrix over `Z[i]`. -/
structure Mat2C where
  m00 : GInt
  m01 : GInt
  m10 : GInt
  m11 : GInt
deriving DecidableEq

def mAdd (A B : Mat2C) : Mat2C :=
  { m00 := gAdd A.m00 B.m00, m01 := gAdd A.m01 B.m01
    m10 := gAdd A.m10 B.m10, m11 := gAdd A.m11 B.m11 }

def mSub (A B : Mat2C) : Mat2C :=
  { m00 := gSub A.m00 B.m00, m01 := gSub A.m01 B.m01
    m10 := gSub A.m10 B.m10, m11 := gSub A.m11 B.m11 }

def mMul (A B : Mat2C) : Mat2C :=
  { m00 := gAdd (gMul A.m00 B.m00) (gMul A.m01 B.m10)
    m01 := gAdd (gMul A.m00 B.m01) (gMul A.m01 B.m11)
    m10 := gAdd (gMul A.m10 B.m00) (gMul A.m11 B.m10)
    m11 := gAdd (gMul A.m10 B.m01) (gMul A.m11 B.m11) }

def mScale (c : GInt) (A : Mat2C) : Mat2C :=
  { m00 := gMul c A.m00, m01 := gMul c A.m01
    m10 := gMul c A.m10, m11 := gMul c A.m11 }

def mTr (A : Mat2C) : GInt := gAdd A.m00 A.m11

def mZero : Mat2C := { m00 := g0, m01 := g0, m10 := g0, m11 := g0 }
def mId   : Mat2C := { m00 := g1, m01 := g0, m10 := g0, m11 := g1 }

/-- Exact Pauli matrices `σ_1, σ_2, σ_3`. -/
def sig1 : Mat2C := { m00 := g0, m01 := g1,  m10 := g1,  m11 := g0 }
def sig2 : Mat2C := { m00 := g0, m01 := gmi, m10 := gi,  m11 := g0 }
def sig3 : Mat2C := { m00 := g1, m01 := g0,  m10 := g0,  m11 := gm1 }

/-- Matrix entry accessor `(A)_{ij}` for `i, j ∈ Bool`. -/
def mEntry (A : Mat2C) (i j : Bool) : GInt :=
  match i, j with
  | false, false => A.m00
  | false, true  => A.m01
  | true,  false => A.m10
  | true,  true  => A.m11

/-- Kronecker delta `δ_{ij}` in `Z[i]`. -/
def gDelta (i j : Bool) : GInt :=
  if i == j then g1 else g0

/-- **Exact Pauli Clifford Anticommutation Relations (`{σ_a, σ_b} = 2 δ_{ab} I`)**
    (literally `0` axioms!):
    `σ_a^2 = I` for `a = 1, 2, 3`, and `σ_a σ_b + σ_b σ_a = 0` for `a ≠ b`. -/
theorem pauli_clifford_anticommutators :
    mMul sig1 sig1 = mId ∧
    mMul sig2 sig2 = mId ∧
    mMul sig3 sig3 = mId ∧
    mAdd (mMul sig1 sig2) (mMul sig2 sig1) = mZero ∧
    mAdd (mMul sig2 sig3) (mMul sig3 sig2) = mZero ∧
    mAdd (mMul sig3 sig1) (mMul sig1 sig3) = mZero :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Exact `su(2)` Lie-Algebra Commutation Relations (`[σ_a, σ_b] = 2 i ε_{abc} σ_c`)**
    (literally `0` axioms!). -/
theorem pauli_su2_lie_commutators :
    mSub (mMul sig1 sig2) (mMul sig2 sig1) = mScale g2i sig3 ∧
    mSub (mMul sig2 sig3) (mMul sig3 sig2) = mScale g2i sig1 ∧
    mSub (mMul sig3 sig1) (mMul sig1 sig3) = mScale g2i sig2 :=
  ⟨rfl, rfl, rfl⟩

/-- **Exact Pauli Trace Orthogonality (`tr(σ_a) = 0`, `tr(σ_a σ_b) = 2 δ_{ab}`)**
    (literally `0` axioms!). -/
theorem pauli_trace_orthogonality :
    mTr sig1 = g0 ∧ mTr sig2 = g0 ∧ mTr sig3 = g0 ∧
    mTr (mMul sig1 sig1) = g2 ∧ mTr (mMul sig2 sig2) = g2 ∧ mTr (mMul sig3 sig3) = g2 ∧
    mTr (mMul sig1 sig2) = g0 ∧ mTr (mMul sig2 sig3) = g0 ∧ mTr (mMul sig3 sig1) = g0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Exact `SU(2)` Fierz Completeness Identity** for ALL `i, j, k, l ∈ {0, 1}`
    (`2^4 = 16` spinor index quadruples, literally `0` axioms!):
    `∑_{a=1}^3 (σ_a)_{ij} (σ_a)_{kl} = 2 δ_{il} δ_{kj} - δ_{ij} δ_{kl}`! -/
theorem su2_fierz_completeness_identity (i j k l : Bool) :
    gAdd (gAdd (gMul (mEntry sig1 i j) (mEntry sig1 k l))
               (gMul (mEntry sig2 i j) (mEntry sig2 k l)))
         (gMul (mEntry sig3 i j) (mEntry sig3 k l)) =
    gSub (gMul g2 (gMul (gDelta i l) (gDelta k j)))
         (gMul (gDelta i j) (gDelta k l)) := by
  cases i <;> cases j <;> cases k <;> cases l <;> rfl

#print axioms pauli_clifford_anticommutators
#print axioms pauli_su2_lie_commutators
#print axioms pauli_trace_orthogonality
#print axioms su2_fierz_completeness_identity

end FrontierLean.Bridges.PauliFierzSU2
