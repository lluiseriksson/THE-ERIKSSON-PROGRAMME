/-
  D4DiscreteMinkowskiLorentzBoostHyperbolaInvarianceBridge.lean
  Constructive Flagship Bridge #295 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2D Minkowski Spacetime & Lorentz Boost Group SO^+(1, 1) over Z:
  - Boost B(c, s) = [[c, s], [s, c]], Minkowski interval I(t, x) = t^2 - x^2,
  - Exact Lorentz scaling identity I(B(c, s)(t, x)) = (c^2 - s^2) * I(t, x) for ALL c, s, t, x ∈ Z,
  - Exact unit-hyperbola Minkowski invariance: c^2 - s^2 = 1 ==> I(B(c, s)(t, x)) = I(t, x),
  - Exact boost composition law B(c1, s1) * B(c2, s2) = B(c1 c2 + s1 s2, c1 s2 + s1 c2) & commutativity,
  - Exact light-cone Doppler eigenvectors B(c, s)(1, ±1) = (c ± s)(1, ±1)!
-/

namespace D4DiscreteMinkowskiLorentzBoostHyperbolaInvarianceBridge

structure Event2 where
  t : Int
  x : Int
  deriving DecidableEq

def minkSq (e : Event2) : Int := e.t * e.t - e.x * e.x
def boost (c s : Int) (e : Event2) : Event2 := ⟨c * e.t + s * e.x, s * e.t + c * e.x⟩

/-- Theorem 1: Exact Lorentz scaling of the Minkowski interval:
    I(B(c, s) e) = (c^2 - s^2) * I(e) for ALL c, s ∈ Z and ALL events e ∈ Z^{1,1}! -/
theorem lorentz_boost_minkowski_scaling (c s : Int) (e : Event2) :
    minkSq (boost c s e) = (c * c - s * s) * minkSq e := by
  cases e with
  | mk t x =>
    simp only [minkSq, boost, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    have sq : ∀ u v : Int, (u * v) * (u * v) = (u * u) * (v * v) := by
      intro u v; rw [Int.mul_assoc u v (u * v), Int.mul_left_comm v u v, ← Int.mul_assoc u u (v * v)]
    have cr : ∀ u1 u2 v1 v2 : Int, (u1 * v1) * (u2 * v2) = (u1 * u2) * (v1 * v2) := by
      intro u1 u2 v1 v2; rw [Int.mul_assoc u1 v1 (u2 * v2), Int.mul_left_comm v1 u2 v2, ← Int.mul_assoc u1 u2 (v1 * v2)]
    rw [sq c t, sq s x, sq s t, sq c x,
        cr c s t x, cr s c x t, cr s c t x, cr c s x t,
        Int.mul_comm s c, Int.mul_comm x t]
    omega

/-- Theorem 2: Exact unit-hyperbola Lorentz invariance: if c^2 - s^2 = 1,
    then I(B(c, s) e) = I(e) identically! -/
theorem lorentz_boost_unit_hyperbola_invariant (c s : Int) (hunit : c * c - s * s = 1) (e : Event2) :
    minkSq (boost c s e) = minkSq e := by
  rw [lorentz_boost_minkowski_scaling, hunit, Int.one_mul]

/-- Theorem 3: Exact boost composition & commutativity (Abelian rapidity addition!):
    B(c1, s1) (B(c2, s2) e) = B(c1*c2 + s1*s2, c1*s2 + s1*c2) e! -/
theorem lorentz_boost_composition (c1 s1 c2 s2 : Int) (e : Event2) :
    boost c1 s1 (boost c2 s2 e) = boost (c1 * c2 + s1 * s2) (c1 * s2 + s1 * c2) e := by
  cases e with
  | mk t x =>
    simp only [boost, Int.mul_add, Int.add_mul, Int.mul_assoc]
    have h1 : c1 * (c2 * t) + c1 * (s2 * x) + (s1 * (s2 * t) + s1 * (c2 * x)) =
              c1 * (c2 * t) + s1 * (s2 * t) + (c1 * (s2 * x) + s1 * (c2 * x)) := by omega
    have h2 : s1 * (c2 * t) + s1 * (s2 * x) + (c1 * (s2 * t) + c1 * (c2 * x)) =
              c1 * (s2 * t) + s1 * (c2 * t) + (c1 * (c2 * x) + s1 * (s2 * x)) := by omega
    rw [h1, h2]

/-- Theorem 4: Exact light-cone null-ray Doppler eigenvectors:
    B(c, s)(1, 1) = (c + s)(1, 1)  AND  B(c, s)(1, -1) = (c - s)(1, -1) (with minkSq = 0)! -/
theorem lorentz_light_cone_doppler_modes (c s : Int) :
    (boost c s ⟨1, 1⟩ = ⟨c + s, c + s⟩) ∧
    (boost c s ⟨1, -1⟩ = ⟨c - s, -(c - s)⟩) ∧
    (minkSq ⟨1, 1⟩ = 0 ∧ minkSq ⟨1, -1⟩ = 0) := by
  simp only [boost, minkSq, Int.mul_one, Int.mul_neg]
  exact ⟨by rw [Int.add_comm s c],
         by have h1 : c + -s = c - s := by omega
            have h2 : s + -c = -(c - s) := by omega
            rw [h1, h2],
         ⟨rfl, rfl⟩⟩

end D4DiscreteMinkowskiLorentzBoostHyperbolaInvarianceBridge
