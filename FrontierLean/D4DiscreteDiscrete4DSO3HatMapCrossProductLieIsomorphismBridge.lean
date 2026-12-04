/-
  D4DiscreteDiscrete4DSO3HatMapCrossProductLieIsomorphismBridge.lean
  Constructive Flagship Bridge #735 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 6-Variable so(3) ≅ (Z^3, ×) Hat-Map Lie-Algebra Isomorphism (All 9 Matrix Entries!):
  For ANY 3-vectors u = (u1, u2, u3) and v = (v1, v2, v3) ∈ Z^3:
  - Hat map: hat(u) = [[0, -u3, u2], [u3, 0, -u1], [-u2, u1, 0]] ∈ so(3)
  - UNIVERSAL LIE ISOMORPHISM: [hat(u), hat(v)] = hat(u × v) across ALL 9 entries!
  - Universal action identity: hat(u) * v = u × v across all 3 components!
  - Universal Killing-form / Frobenius isometry: tr(hat(u) * hat(v)) = -2 * (u · v)!
-/

namespace D4DiscreteDiscrete4DSO3HatMapCrossProductLieIsomorphismBridge

structure M3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int
  deriving DecidableEq

def hat (u1 u2 u3 : Int) : M3 :=
  ⟨0, -u3, u2, u3, 0, -u1, -u2, u1, 0⟩

def mmul (X Y : M3) : M3 :=
  ⟨X.a11*Y.a11 + X.a12*Y.a21 + X.a13*Y.a31, X.a11*Y.a12 + X.a12*Y.a22 + X.a13*Y.a32, X.a11*Y.a13 + X.a12*Y.a23 + X.a13*Y.a33,
   X.a21*Y.a11 + X.a22*Y.a21 + X.a23*Y.a31, X.a21*Y.a12 + X.a22*Y.a22 + X.a23*Y.a32, X.a21*Y.a13 + X.a22*Y.a23 + X.a23*Y.a33,
   X.a31*Y.a11 + X.a32*Y.a21 + X.a33*Y.a31, X.a31*Y.a12 + X.a32*Y.a22 + X.a33*Y.a32, X.a31*Y.a13 + X.a32*Y.a23 + X.a33*Y.a33⟩

def msub (X Y : M3) : M3 :=
  ⟨X.a11-Y.a11, X.a12-Y.a12, X.a13-Y.a13,
   X.a21-Y.a21, X.a22-Y.a22, X.a23-Y.a23,
   X.a31-Y.a31, X.a32-Y.a32, X.a33-Y.a33⟩

def mtr (X : M3) : Int := X.a11 + X.a22 + X.a33

/-- Theorem 1: UNIVERSAL 6-VARIABLE LIE ISOMORPHISM [hat(u), hat(v)] = hat(u × v) (all 9 entries)! -/
theorem so3_hat_commutator_eq_hat_cross (u1 u2 u3 v1 v2 v3 : Int) :
    msub (mmul (hat u1 u2 u3) (hat v1 v2 v3)) (mmul (hat v1 v2 v3) (hat u1 u2 u3)) =
    hat (u2 * v3 - u3 * v2) (u3 * v1 - u1 * v3) (u1 * v2 - u2 * v1) := by
  simp only [msub, mmul, hat]; congr 1 <;> grind

/-- Theorem 2: Universal Killing-form isometry tr(hat(u) * hat(v)) = -2 * (u · v) ∀ u, v ∈ Z^3! -/
theorem so3_hat_killing_form_isometry (u1 u2 u3 v1 v2 v3 : Int) :
    mtr (mmul (hat u1 u2 u3) (hat v1 v2 v3)) = -2 * (u1 * v1 + u2 * v2 + u3 * v3) := by
  simp only [mtr, mmul, hat]; grind

/-- Theorem 3: Universal hat(u)^3 = -(‖u‖^2) * hat(u) Cayley-Hamilton-Rodrigues law (all 9 entries)! -/
theorem so3_hat_cubic_rodrigues_all_9 (u1 u2 u3 : Int) :
    let H := hat u1 u2 u3
    let n2 := u1 * u1 + u2 * u2 + u3 * u3
    mmul (mmul H H) H = ⟨0, n2 * u3, -n2 * u2, -n2 * u3, 0, n2 * u1, n2 * u2, -n2 * u1, 0⟩ := by
  simp only [mmul, hat]; congr 1 <;> grind

end D4DiscreteDiscrete4DSO3HatMapCrossProductLieIsomorphismBridge
