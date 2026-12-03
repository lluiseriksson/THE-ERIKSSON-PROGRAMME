/-
  D4DiscreteDiscrete4DSU3ColorSingletBaryonDetGaugeInvarianceBridge.lean
  Constructive Flagship Bridge #668 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal SU(3) 3-Quark Color-Singlet Baryon Operator B(q_1, q_2, q_3) = ε_{abc} q_1^a q_2^b q_3^c = det([q_1, q_2, q_3]):
  - Exact total color antisymmetry: swapping ANY two quarks flips sign B(q_2, q_1, q_3) = -B(q_1, q_2, q_3)!
  - Exact Pauli color exclusion: identical color vectors yield B(q, q, r) = 0!
  - Exact SU(3) / SL(3, Z) local gauge invariance:
      B(U q_1, U q_2, U q_3) = det(U) * B(q_1, q_2, q_3)   (so det(U) = 1 ==> STRICTLY GAUGE INVARIANT!)!
-/

namespace D4DiscreteDiscrete4DSU3ColorSingletBaryonDetGaugeInvarianceBridge

structure ColorVec where
  r : Int
  g : Int
  b : Int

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

def baryonDet (u v w : ColorVec) : Int :=
  u.r * (v.g * w.b - v.b * w.g) -
  u.g * (v.r * w.b - v.b * w.r) +
  u.b * (v.r * w.g - v.g * w.r)

def detM3 (U : M3) : Int :=
  U.a11 * (U.a22 * U.a33 - U.a23 * U.a32) -
  U.a12 * (U.a21 * U.a33 - U.a23 * U.a31) +
  U.a13 * (U.a21 * U.a32 - U.a22 * U.a31)

def actM3 (U : M3) (q : ColorVec) : ColorVec :=
  ⟨U.a11 * q.r + U.a12 * q.g + U.a13 * q.b,
   U.a21 * q.r + U.a22 * q.g + U.a23 * q.b,
   U.a31 * q.r + U.a32 * q.g + U.a33 * q.b⟩

/-- Theorem 1: Universal baryon total color antisymmetry & Pauli exclusion B(q, q, r) = 0! -/
theorem su3_baryon_antisymmetry_and_pauli_exclusion (u v w : ColorVec) :
    baryonDet v u w = -baryonDet u v w ∧
    baryonDet u w v = -baryonDet u v w ∧
    baryonDet u u w = 0 := by
  cases u; cases v; cases w; simp only [baryonDet]; refine ⟨by grind, by grind, by grind⟩

/-- Theorem 2: Universal SU(3)/SL(3) gauge covariance B(U u, U v, U w) = det(U) * B(u, v, w)! -/
theorem su3_baryon_sl3_gauge_covariance (U : M3) (u v w : ColorVec) :
    baryonDet (actM3 U u) (actM3 U v) (actM3 U w) = detM3 U * baryonDet u v w := by
  cases U; cases u; cases v; cases w; simp only [baryonDet, actM3, detM3]; grind

/-- Theorem 3: Exact SU(3) gauge invariance when det(U) = 1: B(U u, U v, U w) = B(u, v, w)! -/
theorem su3_baryon_unimodular_gauge_invariance (U : M3) (hU : detM3 U = 1) (u v w : ColorVec) :
    baryonDet (actM3 U u) (actM3 U v) (actM3 U w) = baryonDet u v w := by
  rw [su3_baryon_sl3_gauge_covariance U u v w, hU]; omega

end D4DiscreteDiscrete4DSU3ColorSingletBaryonDetGaugeInvarianceBridge
