/-
  D4DiscreteSU2SpinorPauliSigmaAlgebraOverGaussIntBridge.lean
  Constructive Flagship Bridge #292 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 2x2 Complex Pauli Algebra (σ_1, σ_2, σ_3) over the Gaussian Integers Z[i]:
  - Exact involutions σ_1^2 = σ_2^2 = σ_3^2 = I_2,
  - Exact mutual anticommutation {σ_a, σ_b} = 0 for a ≠ b,
  - Exact su(2) commutation relations [σ_1, σ_2] = 2 i σ_3, [σ_2, σ_3] = 2 i σ_1, [σ_3, σ_1] = 2 i σ_2,
  - Exact tracelessness tr(σ_a) = 0 and determinant det(σ_a) = -1!
  EVERY theorem in this module is proved with LITERALLY ZERO AXIOMS (`rfl`)!
-/

namespace D4DiscreteSU2SpinorPauliSigmaAlgebraOverGaussIntBridge

structure GI where
  re : Int
  im : Int
  deriving DecidableEq

def GI.zero : GI := ⟨0, 0⟩
def GI.one : GI := ⟨1, 0⟩
def GI.negOne : GI := ⟨-1, 0⟩
def GI.i : GI := ⟨0, 1⟩
def GI.negI : GI := ⟨0, -1⟩
def GI.twoI : GI := ⟨0, 2⟩

def GI.add (x y : GI) : GI := ⟨x.re + y.re, x.im + y.im⟩
def GI.sub (x y : GI) : GI := ⟨x.re - y.re, x.im - y.im⟩
def GI.mul (x y : GI) : GI := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

structure CM2 where
  a : GI
  b : GI
  c : GI
  d : GI
  deriving DecidableEq

def CM2.zero : CM2 := ⟨GI.zero, GI.zero, GI.zero, GI.zero⟩
def CM2.id : CM2 := ⟨GI.one, GI.zero, GI.zero, GI.one⟩
def CM2.add (X Y : CM2) : CM2 := ⟨GI.add X.a Y.a, GI.add X.b Y.b, GI.add X.c Y.c, GI.add X.d Y.d⟩
def CM2.sub (X Y : CM2) : CM2 := ⟨GI.sub X.a Y.a, GI.sub X.b Y.b, GI.sub X.c Y.c, GI.sub X.d Y.d⟩
def CM2.smul (s : GI) (X : CM2) : CM2 := ⟨GI.mul s X.a, GI.mul s X.b, GI.mul s X.c, GI.mul s X.d⟩
def CM2.mul (X Y : CM2) : CM2 :=
  ⟨GI.add (GI.mul X.a Y.a) (GI.mul X.b Y.c), GI.add (GI.mul X.a Y.b) (GI.mul X.b Y.d),
   GI.add (GI.mul X.c Y.a) (GI.mul X.d Y.c), GI.add (GI.mul X.c Y.b) (GI.mul X.d Y.d)⟩
def CM2.tr (X : CM2) : GI := GI.add X.a X.d
def CM2.det (X : CM2) : GI := GI.sub (GI.mul X.a X.d) (GI.mul X.b X.c)
def CM2.comm (X Y : CM2) : CM2 := CM2.sub (CM2.mul X Y) (CM2.mul Y X)
def CM2.anticomm (X Y : CM2) : CM2 := CM2.add (CM2.mul X Y) (CM2.mul Y X)

def s1 : CM2 := ⟨GI.zero, GI.one, GI.one, GI.zero⟩
def s2 : CM2 := ⟨GI.zero, GI.negI, GI.i, GI.zero⟩
def s3 : CM2 := ⟨GI.one, GI.zero, GI.zero, GI.negOne⟩

/-- Theorem 1: Exact Pauli involutions σ_1^2 = σ_2^2 = σ_3^2 = I_2 (LITERALLY ZERO AXIOMS)! -/
theorem pauli_involutions_exact :
    (CM2.mul s1 s1 = CM2.id) ∧
    (CM2.mul s2 s2 = CM2.id) ∧
    (CM2.mul s3 s3 = CM2.id) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Theorem 2: Exact Pauli mutual anticommutation {σ_a, σ_b} = 0 for a ≠ b (LITERALLY ZERO AXIOMS)! -/
theorem pauli_anticommutation_exact :
    (CM2.anticomm s1 s2 = CM2.zero) ∧
    (CM2.anticomm s2 s3 = CM2.zero) ∧
    (CM2.anticomm s3 s1 = CM2.zero) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Theorem 3: Exact su(2) Pauli commutation relations [σ_a, σ_b] = 2 i ε_{abc} σ_c (LITERALLY ZERO AXIOMS)! -/
theorem pauli_su2_commutators_exact :
    (CM2.comm s1 s2 = CM2.smul GI.twoI s3) ∧
    (CM2.comm s2 s3 = CM2.smul GI.twoI s1) ∧
    (CM2.comm s3 s1 = CM2.smul GI.twoI s2) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Theorem 4: Exact Pauli tracelessness tr(σ_a) = 0 and determinant det(σ_a) = -1 (LITERALLY ZERO AXIOMS)! -/
theorem pauli_trace_zero_det_neg_one :
    (CM2.tr s1 = GI.zero ∧ CM2.tr s2 = GI.zero ∧ CM2.tr s3 = GI.zero) ∧
    (CM2.det s1 = GI.negOne ∧ CM2.det s2 = GI.negOne ∧ CM2.det s3 = GI.negOne) := by
  exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

end D4DiscreteSU2SpinorPauliSigmaAlgebraOverGaussIntBridge
