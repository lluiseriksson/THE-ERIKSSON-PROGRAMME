/-
  D4DiscreteFermiDiracPauliExclusionAntisymmetryBridge.lean
  Constructive Flagship Bridge #224 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact fermionic Slater determinant antisymmetry & Pauli Exclusion Principle:
  - 2-fermion Slater amplitude Ψ(x, y) = f(x) g(y) - f(y) g(x):
    * Exact exchange antisymmetry Ψ(y, x) = -Ψ(x, y),
    * Exact Pauli Exclusion Principle Ψ(x, x) = 0 (identical states vanish identically!),
  - 3-fermion Slater determinant det3(u, v, w):
    * Exact row-swap antisymmetry det3(v, u, w) = -det3(u, v, w) and
    * Exact 3-fermion Pauli Exclusion det3(u, u, w) = 0!
-/

namespace D4DiscreteFermiDiracPauliExclusionAntisymmetryBridge

/-- 2-fermion Slater determinant amplitude. -/
def slater2 (fx gx fy gy : Int) : Int := fx * gy - fy * gx

/-- Theorem 1: Exact 2-fermion exchange antisymmetry Ψ(y, x) = -Ψ(x, y) and
    Pauli Exclusion Principle Ψ(x, x) = 0! -/
theorem slater2_antisymmetric_and_pauli_exclusion (fx gx fy gy : Int) :
    (slater2 fy gy fx gx = -slater2 fx gx fy gy) ∧
    (slater2 fx gx fx gx = 0) := by
  simp only [slater2]
  exact ⟨by omega, by omega⟩

/-- 3-component orbital vector for a 3-fermion Slater determinant. -/
structure Orb3 where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

/-- 3x3 Slater determinant. -/
def slater3 (u v w : Orb3) : Int :=
  u.a * (v.b * w.c - v.c * w.b) -
  u.b * (v.a * w.c - v.c * w.a) +
  u.c * (v.a * w.b - v.b * w.a)

/-- Theorem 2: Exact 3-fermion exchange antisymmetry det3(v, u, w) = -det3(u, v, w)
    (e.g. color-singlet baryon ε_{abc} q_a q_b q_c antisymmetry in Lattice QCD!). -/
theorem slater3_exchange_antisymmetric (u v w : Orb3) :
    slater3 v u w = -slater3 u v w := by
  cases u with
  | mk ua ub uc =>
    cases v with
    | mk va vb vc =>
      cases w with
      | mk wa wb wc =>
        simp only [slater3, Int.mul_sub]
        have s : ∀ p q r : Int, p * (q * r) = q * (p * r) := Int.mul_left_comm
        rw [s va ub wc, s va uc wb, s vb ua wc, s vb uc wa, s vc ua wb, s vc ub wa]
        omega

/-- Theorem 3: Exact 3-fermion Pauli Exclusion Principle: identical orbitals vanish det3(u, u, w) = 0! -/
theorem slater3_pauli_exclusion (u w : Orb3) :
    slater3 u u w = 0 := by
  have h := slater3_exchange_antisymmetric u u w
  omega

end D4DiscreteFermiDiracPauliExclusionAntisymmetryBridge
