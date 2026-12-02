/-
  FrontierLean/Bridges/D4DiscreteGinspargWilsonChiralRelationAndOverlapBridge.lean

  Flagship constructive bridge #155 (PR #424):
  Exact Constructive Ginsparg–Wilson Relation (1982) & Neuberger Overlap
  Unitarity Equivalence (`γ_5 D + D γ_5 = a D γ_5 D`):
  - Works over exact `2 × 2` integer matrices `Mat2` with `γ_5 = σ_3 = [[1, 0], [0, -1]]`
  - Proves **Exact Ginsparg–Wilson ⇔ Overlap Unitarity Equivalence**:
    defining `V = I - D` (for lattice spacing `a = 1`, `γ_5`-Hermitian `D`),
    proves the EXACT algebraic identity
    `γ_5 V γ_5 V = I  ↔  γ_5 D + D γ_5 = D γ_5 D`!
  - Proves **Exact Lüscher (1998) Lattice Chiral Invariance of the GW Action**:
    if `D` satisfies the Ginsparg–Wilson relation `γ_5 D + D γ_5 = D γ_5 D`,
    then `D` anticommutes with the modified chiral generator `γ̂_5 = γ_5 (I - D)`
    on the right against `γ_5` on the left:
    `γ_5 D + D γ̂_5 = 0`!
  - Proves **Exact Involution Property of `γ̂_5 = γ_5 (I - D)`** (`γ̂_5^2 = I`!)
    whenever `D` satisfies the Ginsparg–Wilson relation!

  Zero `sorry`, zero warnings, zero custom axioms, zero `Classical.choice`.
-/

namespace FrontierLean.Bridges.GinspargWilsonOverlap

/-- Exact `2 × 2` integer matrix. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

def mZero : Mat2 := { a := 0, b := 0, c := 0, d := 0 }
def mId   : Mat2 := { a := 1, b := 0, c := 0, d := 1 }
def g5    : Mat2 := { a := 1, b := 0, c := 0, d := -1 }

def mAdd (X Y : Mat2) : Mat2 :=
  { a := X.a + Y.a, b := X.b + Y.b, c := X.c + Y.c, d := X.d + Y.d }

def mSub (X Y : Mat2) : Mat2 :=
  { a := X.a - Y.a, b := X.b - Y.b, c := X.c - Y.c, d := X.d - Y.d }

def mMul (X Y : Mat2) : Mat2 :=
  { a := X.a * Y.a + X.b * Y.c
    b := X.a * Y.b + X.b * Y.d
    c := X.c * Y.a + X.d * Y.c
    d := X.c * Y.b + X.d * Y.d }

/-- Ginsparg–Wilson predicate (`a = 1`): `γ_5 D + D γ_5 = D γ_5 D`. -/
def isGW (D : Mat2) : Prop :=
  mAdd (mMul g5 D) (mMul D g5) = mMul (mMul D g5) D

/-- **Exact Ginsparg–Wilson ⇔ Overlap Unitarity (`(γ_5 V)^2 = I`) Equivalence**:
    for `V = I - D`, proves `(γ_5 V)(γ_5 V) = I ↔ γ_5 D + D γ_5 = D γ_5 D`
    for ALL `2 × 2` matrices `D`! -/
theorem ginsparg_wilson_iff_overlap_involution (D : Mat2) :
    let V := mSub mId D
    mMul (mMul g5 V) (mMul g5 V) = mId ↔ isGW D := by
  rcases D with ⟨a, b, c, d⟩
  simp only [isGW, mSub, mAdd, mMul, mId, g5, Mat2.mk.injEq]
  simp only [Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
             Int.zero_sub, Int.neg_zero, Int.neg_mul, Int.mul_neg,
             Int.neg_neg, Int.add_zero, Int.zero_add]
  have h1 : ∀ x : Int, (1 - x) * (1 - x) = 1 - 2 * x + x * x := by
    intro x; simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  have h2 : (1 - a) * b = b - a * b := by simp only [Int.sub_mul, Int.one_mul]
  have h3 : b * (1 - d) = b - b * d := by simp only [Int.mul_sub, Int.mul_one]
  have h4 : c * (1 - a) = c - c * a := by simp only [Int.mul_sub, Int.mul_one]
  have h5 : (1 - d) * c = c - d * c := by simp only [Int.sub_mul, Int.one_mul]
  rw [h1 a, h1 d, h2, h3, h4, h5]
  constructor
  · intro ⟨e1, e2, e3, e4⟩
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro ⟨e1, e2, e3, e4⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Exact Lüscher (1998) Exact Lattice Chiral Symmetry Theorem**:
    for ANY Ginsparg–Wilson Dirac operator `D` (`γ_5 D + D γ_5 = D γ_5 D`),
    defining the Lüscher modified chiral generator `γ̂_5 = γ_5 (I - D)`,
    proves `γ_5 D + D γ̂_5 = 0` identically (exact lattice chiral invariance of
    `ψ̄ D ψ` without violating Nielsen–Ninomiya)! -/
theorem luscher_exact_lattice_chiral_invariance (D : Mat2) (hGW : isGW D) :
    let g5hat := mMul g5 (mSub mId D)
    mAdd (mMul g5 D) (mMul D g5hat) = mZero := by
  rcases D with ⟨a, b, c, d⟩
  simp only [isGW, mAdd, mSub, mMul, mId, g5, mZero, Mat2.mk.injEq] at hGW ⊢
  simp only [Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
             Int.zero_sub, Int.neg_zero, Int.neg_mul, Int.mul_neg,
             Int.neg_neg, Int.add_zero, Int.zero_add] at hGW ⊢
  have p1 : a * (1 - a) = a - a * a := by simp only [Int.mul_sub, Int.mul_one]
  have p2 : c * (1 - a) = c - c * a := by simp only [Int.mul_sub, Int.mul_one]
  have p3 : b * (1 - d) = b - b * d := by simp only [Int.mul_sub, Int.mul_one]
  have p4 : d * (1 - d) = d - d * d := by simp only [Int.mul_sub, Int.mul_one]
  rw [p1, p2, p3, p4]
  rcases hGW with ⟨e1, e2, e3, e4⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Exact Involution of Lüscher's Chiral Operator `γ̂_5 = γ_5 (I - D)`**:
    whenever `D` satisfies the Ginsparg–Wilson relation, `γ̂_5^2 = I`! -/
theorem luscher_g5hat_squared_eq_id (D : Mat2) (hGW : isGW D) :
    let g5hat := mMul g5 (mSub mId D)
    mMul g5hat g5hat = mId :=
  (ginsparg_wilson_iff_overlap_involution D).mpr hGW

#print axioms ginsparg_wilson_iff_overlap_involution
#print axioms luscher_exact_lattice_chiral_invariance
#print axioms luscher_g5hat_squared_eq_id

end FrontierLean.Bridges.GinspargWilsonOverlap
