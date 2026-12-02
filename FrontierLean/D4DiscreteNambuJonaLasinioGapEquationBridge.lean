/-
  D4DiscreteNambuJonaLasinioGapEquationBridge.lean
  Constructive Flagship Bridge #211 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Nambu-Jona-Lasinio (NJL) / Landau-Ginzburg chiral symmetry breaking potential:
  - Effective potential V(m) = -a * m^2 + b * m^4 (with a > 0, b > 0 in the broken phase G > G_c),
  - Exact Z_2 chiral symmetry V(-m) = V(m) for ALL m : Int,
  - Exact completing-the-square global minimum identity:
      4 * b * V(m) + a^2 = (2 * b * m^2 - a)^2 >= 0,
    proving V(m) >= -a^2 / (4 b) universally AND strictly lowering vacuum energy below
    the symmetric vacuum V(0) = 0 whenever 0 < b * m^2 < a!
-/

namespace D4DiscreteNambuJonaLasinioGapEquationBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

/-- Quartic chiral Landau-Ginzburg / NJL potential V(m) = -a * m^2 + b * m^4. -/
def njlPotential (a b m : Int) : Int := -(a * (m * m)) + b * ((m * m) * (m * m))

/-- Theorem 1: Exact discrete Z_2 chiral parity symmetry V(-m) = V(m) for ALL a, b, m : Int. -/
theorem njl_potential_chiral_even (a b m : Int) :
    njlPotential a b (-m) = njlPotential a b m := by
  simp only [njlPotential, Int.neg_mul_neg]

/-- Theorem 2: Exact global vacuum-energy lower bound (completing the square):
    4 * b * V(m) + a^2 = (2 * b * m^2 - a)^2 >= 0 for ALL a, b, m : Int! -/
theorem njl_global_vacuum_lower_bound (a b m : Int) :
    (4 * b * njlPotential a b m + a * a =
      (2 * b * (m * m) - a) * (2 * b * (m * m) - a)) ∧
    (-(a * a) ≤ 4 * b * njlPotential a b m) := by
  have hid : 4 * b * njlPotential a b m + a * a =
      (2 * b * (m * m) - a) * (2 * b * (m * m) - a) := by
    simp only [njlPotential, Int.mul_add, Int.mul_neg, Int.mul_sub, Int.sub_mul]
    generalize m * m = u
    have e1 : 4 * b * (a * u) = 2 * b * u * a + a * (2 * b * u) := by
      have hm : 2 * b * u * a = 2 * (a * (b * u)) := by
        rw [Int.mul_assoc 2 b u, Int.mul_assoc 2 (b * u) a, Int.mul_comm (b * u) a]
      have hm2 : 4 * b * (a * u) = 4 * (a * (b * u)) := by
        rw [Int.mul_assoc 4 b (a * u), Int.mul_left_comm b a u]
      rw [Int.mul_comm a (2 * b * u), hm, hm2]
      omega
    have e2 : 4 * b * (b * (u * u)) = 2 * b * u * (2 * b * u) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm u 2 (b * u), Int.mul_left_comm b 2 (u * (b * u)),
          Int.mul_left_comm u b u, ← Int.mul_assoc 2 2]
      rfl
    rw [e1, e2]
    omega
  have hnn := sq_nonneg (2 * b * (m * m) - a)
  exact ⟨hid, by omega⟩

/-- Theorem 3: Spontaneous chiral symmetry breaking strictly lowers vacuum energy below V(0) = 0:
    whenever m ≠ 0 and 0 < b * m^2 < a (supercritical NJL coupling G > G_c), V(m) < 0 = V(0)! -/
theorem njl_broken_chiral_vacuum_strictly_lower (a b m : Int) (hm : m ≠ 0)
    (hsuper : b * (m * m) < a) :
    njlPotential a b m < njlPotential a b 0 := by
  have hm2 : 0 < m * m := by
    if hp : 0 < m then exact Int.mul_pos hp hp
    else
      have hn : 0 < -m := by omega
      have h2 := Int.mul_pos hn hn
      rw [Int.neg_mul_neg] at h2
      exact h2
  have hdiff : 0 < (a - b * (m * m)) * (m * m) := Int.mul_pos (by omega) hm2
  rw [Int.sub_mul, Int.mul_assoc b (m * m) (m * m)] at hdiff
  simp only [njlPotential, Int.mul_zero, Int.neg_zero, Int.add_zero]
  omega

end D4DiscreteNambuJonaLasinioGapEquationBridge
