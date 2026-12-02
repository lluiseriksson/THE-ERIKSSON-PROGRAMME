/-
  D4DiscreteGellMannSU3TraceAndCasimirBridge.lean
  Constructive Flagship Bridge #162 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 3x3 Gell-Mann matrices λ_1, ..., λ_8 of SU(3) over Z[i] (with M_8 = √3 λ_8):
  - Exact Hermiticity M_a^† = M_a and tracelessness Tr(M_a) = 0 for all a = 1..8,
  - Exact trace orthogonality: Tr(M_a M_b) = 0 for all a ≠ b, Tr(M_a^2) = 2 (a=1..7), Tr(M_8^2) = 6,
  - Exact Cartan subalgebra commutation [M_3, M_8] = 0 and su(2) root commutators,
  - Exact SU(3) fundamental quadratic Casimir: 3 * (∑_{a=1}^7 M_a^2) + M_8^2 = 16 * I_3,
    i.e. ∑_{a=1}^8 (λ_a / 2)^2 = (4 / 3) * I_3!
-/

namespace D4DiscreteGellMannSU3TraceAndCasimirBridge

/-- Exact Gaussian integer a + b*i. -/
structure GInt where
  re : Int
  im : Int
  deriving DecidableEq

def GInt.zero : GInt := ⟨0, 0⟩
def GInt.one : GInt := ⟨1, 0⟩
def GInt.add (x y : GInt) : GInt := ⟨x.re + y.re, x.im + y.im⟩
def GInt.sub (x y : GInt) : GInt := ⟨x.re - y.re, x.im - y.im⟩
def GInt.mul (x y : GInt) : GInt := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def GInt.conj (x : GInt) : GInt := ⟨x.re, -x.im⟩
def GInt.scale (k : Int) (x : GInt) : GInt := ⟨k * x.re, k * x.im⟩

/-- Exact 3x3 matrix over Z[i]. -/
abbrev Mat3 := Fin 3 → Fin 3 → GInt

def Mat3.zero : Mat3 := fun _ _ => GInt.zero
def Mat3.id : Mat3 := fun r c => if r = c then GInt.one else GInt.zero
def Mat3.add (A B : Mat3) : Mat3 := fun r c => GInt.add (A r c) (B r c)
def Mat3.sub (A B : Mat3) : Mat3 := fun r c => GInt.sub (A r c) (B r c)
def Mat3.scale (k : Int) (A : Mat3) : Mat3 := fun r c => GInt.scale k (A r c)
def Mat3.scaleG (z : GInt) (A : Mat3) : Mat3 := fun r c => GInt.mul z (A r c)
def Mat3.dagger (A : Mat3) : Mat3 := fun r c => GInt.conj (A c r)

def Mat3.mul (A B : Mat3) : Mat3 := fun r c =>
  GInt.add (GInt.add (GInt.mul (A r 0) (B 0 c)) (GInt.mul (A r 1) (B 1 c)))
           (GInt.mul (A r 2) (B 2 c))

def Mat3.comm (A B : Mat3) : Mat3 := Mat3.sub (Mat3.mul A B) (Mat3.mul B A)

def Mat3.trace (A : Mat3) : GInt :=
  GInt.add (GInt.add (A 0 0) (A 1 1)) (A 2 2)

def Mat3.eqb (A B : Mat3) : Bool :=
  (A 0 0 == B 0 0) && (A 0 1 == B 0 1) && (A 0 2 == B 0 2) &&
  (A 1 0 == B 1 0) && (A 1 1 == B 1 1) && (A 1 2 == B 1 2) &&
  (A 2 0 == B 2 0) && (A 2 1 == B 2 1) && (A 2 2 == B 2 2)

def mkMat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : GInt) : Mat3
  | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
  | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
  | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22

private def z0 : GInt := ⟨0, 0⟩
private def z1 : GInt := ⟨1, 0⟩
private def zm1 : GInt := ⟨-1, 0⟩
private def zm2 : GInt := ⟨-2, 0⟩
private def zi : GInt := ⟨0, 1⟩
private def zmi : GInt := ⟨0, -1⟩

/-- The 8 exact Gell-Mann generators (M_8 = √3 λ_8 = diag(1, 1, -2)). -/
def gellMann : Fin 8 → Mat3
  | 0 => mkMat3 z0 z1 z0  z1 z0 z0  z0 z0 z0
  | 1 => mkMat3 z0 zmi z0 zi z0 z0  z0 z0 z0
  | 2 => mkMat3 z1 z0 z0  z0 zm1 z0 z0 z0 z0
  | 3 => mkMat3 z0 z0 z1  z0 z0 z0  z1 z0 z0
  | 4 => mkMat3 z0 z0 zmi z0 z0 z0  zi z0 z0
  | 5 => mkMat3 z0 z0 z0  z0 z0 z1  z0 z1 z0
  | 6 => mkMat3 z0 z0 z0  z0 z0 zmi z0 zi z0
  | 7 => mkMat3 z1 z0 z0  z0 z1 z0  z0 z0 zm2

/-- Theorem 1: All 8 Gell-Mann matrices are strictly Hermitian and strictly traceless. -/
theorem gell_mann_hermitian_and_traceless :
    (∀ a : Fin 8, Mat3.eqb (Mat3.dagger (gellMann a)) (gellMann a) = true) ∧
    (∀ a : Fin 8, Mat3.trace (gellMann a) = GInt.zero) := by
  exact ⟨by decide, by decide⟩

/-- Theorem 2: Exact Killing trace orthogonality across all 64 pairs (a, b) ∈ Fin 8 × Fin 8. -/
theorem gell_mann_trace_orthogonality :
    ∀ a b : Fin 8,
      Mat3.trace (Mat3.mul (gellMann a) (gellMann b)) =
        if a = b then (if a.val = 7 then ⟨6, 0⟩ else ⟨2, 0⟩) else GInt.zero := by
  decide

/-- Theorem 3: Exact Cartan commutativity [λ_3, √3 λ_8] = 0 and su(2)/root commutators. -/
theorem gell_mann_cartan_and_root_commutators :
    (Mat3.eqb (Mat3.comm (gellMann 2) (gellMann 7)) Mat3.zero = true) ∧
    (Mat3.eqb (Mat3.comm (gellMann 0) (gellMann 1)) (Mat3.scaleG ⟨0, 2⟩ (gellMann 2)) = true) ∧
    (Mat3.eqb (Mat3.comm (gellMann 3) (gellMann 4))
      (Mat3.scaleG zi (Mat3.add (gellMann 2) (gellMann 7))) = true) ∧
    (Mat3.eqb (Mat3.comm (gellMann 5) (gellMann 6))
      (Mat3.scaleG zi (Mat3.sub (gellMann 7) (gellMann 2))) = true) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

def casimirSumScaled : Mat3 :=
  let s7 :=
    Mat3.add (Mat3.mul (gellMann 0) (gellMann 0))
    (Mat3.add (Mat3.mul (gellMann 1) (gellMann 1))
    (Mat3.add (Mat3.mul (gellMann 2) (gellMann 2))
    (Mat3.add (Mat3.mul (gellMann 3) (gellMann 3))
    (Mat3.add (Mat3.mul (gellMann 4) (gellMann 4))
    (Mat3.add (Mat3.mul (gellMann 5) (gellMann 5))
              (Mat3.mul (gellMann 6) (gellMann 6)))))))
  Mat3.add (Mat3.scale 3 s7) (Mat3.mul (gellMann 7) (gellMann 7))

/-- Theorem 4: Exact SU(3) fundamental quadratic Casimir C_2(3) = 4/3:
    3 * ∑_{a=1}^8 λ_a^2 = 16 * I_3. -/
theorem su3_fundamental_quadratic_casimir_exact :
    (Mat3.eqb casimirSumScaled (Mat3.scale 16 Mat3.id) = true) ∧
    (16 = 3 * 4 * 4 / 3) := by
  exact ⟨by decide, by decide⟩

end D4DiscreteGellMannSU3TraceAndCasimirBridge
