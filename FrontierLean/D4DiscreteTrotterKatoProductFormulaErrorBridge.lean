/-
  D4DiscreteTrotterKatoProductFormulaErrorBridge.lean
  Constructive Flagship Bridge #163 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact algebraic Trotter-Kato-Suzuki product formula on arbitrary non-commuting 2x2
  matrices A, B over Int (kinetic + potential Hamiltonians in Lattice QCD / HMC):
  - Asymmetric Lie-Trotter leaves exact O(ε^2) commutator error 4 [A, B],
  - Symmetric Strang-Suzuki exp(ε A) exp(2 ε B) exp(ε A) cancels the O(ε^2) commutator
    defect IDENTICALLY to zero for all 2x2 matrices A, B!
-/

namespace D4DiscreteTrotterKatoProductFormulaErrorBridge

/-- Exact 2x2 matrix over Int. -/
structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def M2.zero : M2 := ⟨0, 0, 0, 0⟩
def M2.add (X Y : M2) : M2 := ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩
def M2.sub (X Y : M2) : M2 := ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩
def M2.scale (k : Int) (X : M2) : M2 := ⟨k * X.a, k * X.b, k * X.c, k * X.d⟩
def M2.mul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩
def M2.comm (X Y : M2) : M2 := M2.sub (M2.mul X Y) (M2.mul Y X)

private theorem M2.ext {X Y : M2} (ha : X.a = Y.a) (hb : X.b = Y.b)
    (hc : X.c = Y.c) (hd : X.d = Y.d) : X = Y := by
  cases X; cases Y; simp only at ha hb hc hd; rw [ha, hb, hc, hd]

/-- Order-2 truncated exponential series coefficients of (ε, ε^2 / 2). -/
structure Jet2 where
  c1 : M2
  c2 : M2
  deriving DecidableEq

private theorem Jet2.ext {U V : Jet2} (h1 : U.c1 = V.c1) (h2 : U.c2 = V.c2) : U = V := by
  cases U; cases V; simp only at h1 h2; rw [h1, h2]

def Jet2.mul (U V : Jet2) : Jet2 :=
  ⟨M2.add U.c1 V.c1,
   M2.add (M2.add U.c2 (M2.scale 2 (M2.mul U.c1 V.c1))) V.c2⟩

/-- Exact 2-jet of exp(ε X): c1 = X, c2 = X^2. -/
def expJet2 (X : M2) : Jet2 := ⟨X, M2.mul X X⟩

private theorem mul_two_right (x y : Int) : x * (2 * y) = 2 * (x * y) := by
  rw [Int.mul_left_comm]

/-- Theorem 1: Exact O(ε^2) commutator defect of asymmetric Lie-Trotter
    exp(2 ε A) exp(2 ε B) vs exp(2 ε (A + B)) equals 4 [A, B] for ALL 2x2 matrices A, B. -/
theorem lie_trotter_asymmetric_exact_commutator_defect (A B : M2) :
    let exact := expJet2 (M2.scale 2 (M2.add A B))
    let trotter := Jet2.mul (expJet2 (M2.scale 2 A)) (expJet2 (M2.scale 2 B))
    trotter.c1 = exact.c1 ∧
    M2.sub trotter.c2 exact.c2 = M2.scale 4 (M2.comm A B) := by
  cases A; cases B
  constructor
  · apply M2.ext <;>
    · simp only [expJet2, Jet2.mul, M2.scale, M2.add]
      omega
  · apply M2.ext <;>
    · simp only [expJet2, Jet2.mul, M2.scale, M2.add, M2.sub, M2.mul, M2.comm,
                 Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_assoc,
                 mul_two_right]
      omega

/-- Theorem 2: Exact Strang-Suzuki symmetric splitting exp(ε A) exp(2 ε B) exp(ε A)
    matches exp(2 ε (A + B)) IDENTICALLY through O(ε^2) for ALL 2x2 matrices A, B! -/
theorem strang_suzuki_symmetric_exact_second_order (A B : M2) :
    let exact := expJet2 (M2.scale 2 (M2.add A B))
    let suzuki := Jet2.mul (Jet2.mul (expJet2 A) (expJet2 (M2.scale 2 B))) (expJet2 A)
    suzuki = exact := by
  cases A; cases B
  apply Jet2.ext
  · apply M2.ext <;>
    · simp only [expJet2, Jet2.mul, M2.scale, M2.add]
      omega
  · apply M2.ext <;>
    · simp only [expJet2, Jet2.mul, M2.scale, M2.add, M2.mul,
                 Int.mul_add, Int.add_mul, Int.mul_assoc, mul_two_right]
      omega

/-- Theorem 3: Non-triviality witness for non-commuting matrices A = [[0,1],[0,0]], B = [[0,0],[1,0]]. -/
theorem trotter_vs_suzuki_noncommuting_witness :
    let A : M2 := ⟨0, 1, 0, 0⟩
    let B : M2 := ⟨0, 0, 1, 0⟩
    (M2.sub (Jet2.mul (expJet2 (M2.scale 2 A)) (expJet2 (M2.scale 2 B))).c2
            (expJet2 (M2.scale 2 (M2.add A B))).c2 = ⟨4, 0, 0, -4⟩) ∧
    (M2.sub (Jet2.mul (Jet2.mul (expJet2 A) (expJet2 (M2.scale 2 B))) (expJet2 A)).c2
            (expJet2 (M2.scale 2 (M2.add A B))).c2 = M2.zero) := by
  exact ⟨by decide, by decide⟩

end D4DiscreteTrotterKatoProductFormulaErrorBridge
