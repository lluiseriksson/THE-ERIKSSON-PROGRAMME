/-
  D4DiscreteLandauGinzburgMeanFieldCriticalExponentBridge.lean
  Constructive Flagship Bridge #255 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Landau-Ginzburg Mean-Field Free Energy F(m) = r m^2 + u m^4 (u > 0):
  - Exact Z_2 magnetization parity F(-m) = F(m) for ALL m ∈ Z,
  - Disordered symmetric phase (r >= 0, u > 0): global unique minimum F(m) >= 0 with F(m) = 0 <==> m = 0,
  - Ordered broken-symmetry phase (r = -2 u M^2, M ≠ 0):
      exact identity F(m) + u M^4 = u (m^2 - M^2)^2 >= 0,
      proving exact degenerate vacua F(±M) = -u M^4 < 0 = F(0)!
-/

namespace D4DiscreteLandauGinzburgMeanFieldCriticalExponentBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

private theorem sq_pos_of_ne (x : Int) (hx : x ≠ 0) : 0 < x * x := by
  if hp : 0 < x then
    exact Int.mul_pos hp hp
  else
    have hn : 0 < -x := by omega
    have h2 : 0 < (-x) * (-x) := Int.mul_pos hn hn
    simpa [Int.neg_mul_neg] using h2

def landauF (r u m : Int) : Int := r * (m * m) + u * ((m * m) * (m * m))

/-- Theorem 1: Exact Z_2 spin-flip invariance F(-m) = F(m) for ALL r, u, m ∈ Z! -/
theorem landau_z2_parity (r u m : Int) :
    landauF r u (-m) = landauF r u m := by
  simp only [landauF, Int.neg_mul_neg]

/-- Theorem 2: Exact disordered-phase global uniqueness (r >= 0, u > 0):
    F(m) >= 0 for ALL m, and F(m) = 0  <==>  m = 0! -/
theorem landau_disordered_phase_unique_minimum (r u m : Int) (hr : 0 ≤ r) (hu : 0 < u) :
    (0 ≤ landauF r u m) ∧ (landauF r u m = 0 ↔ m = 0) := by
  have hm2 := sq_nonneg m
  have hm4 := sq_nonneg (m * m)
  have t1 : 0 ≤ r * (m * m) := Int.mul_nonneg hr hm2
  have t2 : 0 ≤ u * ((m * m) * (m * m)) := Int.mul_nonneg (by omega) hm4
  refine ⟨by simp only [landauF]; omega, ⟨?_, ?_⟩⟩
  · intro hz
    simp only [landauF] at hz
    if hm : m = 0 then exact hm
    else
      have hp2 : 0 < m * m := sq_pos_of_ne m hm
      have hp4 : 0 < (m * m) * (m * m) := Int.mul_pos hp2 hp2
      have hpos : 0 < u * ((m * m) * (m * m)) := Int.mul_pos hu hp4
      omega
  · intro hm; subst hm; simp only [landauF, Int.mul_zero, Int.add_zero]

/-- Theorem 3: Exact ordered broken-symmetry phase (r = -2 u M^2, u > 0, M ≠ 0):
    F(m) + u M^4 = u (m^2 - M^2)^2 >= 0, so F(m) >= F(M) = F(-M) = -u M^4 < 0 = F(0)! -/
theorem landau_broken_phase_double_well (u M m : Int) (hu : 0 < u) (hM : M ≠ 0) :
    (landauF (-(2 * u * (M * M))) u m + u * ((M * M) * (M * M)) =
      u * ((m * m - M * M) * (m * m - M * M))) ∧
    (landauF (-(2 * u * (M * M))) u M ≤ landauF (-(2 * u * (M * M))) u m) ∧
    (landauF (-(2 * u * (M * M))) u M < landauF (-(2 * u * (M * M))) u 0) := by
  have hid : landauF (-(2 * u * (M * M))) u m + u * ((M * M) * (M * M)) =
      u * ((m * m - M * M) * (m * m - M * M)) := by
    simp only [landauF, Int.neg_mul, Int.mul_sub, Int.sub_mul]
    have e1 : 2 * u * (M * M) * (m * m) = 2 * (u * ((m * m) * (M * M))) := by
      rw [Int.mul_assoc 2 u (M * M), Int.mul_assoc 2 (u * (M * M)) (m * m),
          Int.mul_assoc u (M * M) (m * m), Int.mul_comm (M * M) (m * m)]
    have e2 : u * ((M * M) * (m * m)) = u * ((m * m) * (M * M)) := by
      rw [Int.mul_comm (M * M) (m * m)]
    rw [e1, e2]
    omega
  have hmin : landauF (-(2 * u * (M * M))) u M = -(u * ((M * M) * (M * M))) := by
    have hM_id := hid
    -- Instantiate directly for m = M:
    simp only [landauF, Int.neg_mul]
    have e : 2 * u * (M * M) * (M * M) = 2 * (u * ((M * M) * (M * M))) := by
      rw [Int.mul_assoc 2 u (M * M), Int.mul_assoc 2 (u * (M * M)) (M * M),
          Int.mul_assoc u (M * M) (M * M)]
    rw [e]; omega
  have hzero : landauF (-(2 * u * (M * M))) u 0 = 0 := by
    simp only [landauF, Int.mul_zero, Int.add_zero]
  have hsq : 0 ≤ u * ((m * m - M * M) * (m * m - M * M)) :=
    Int.mul_nonneg (by omega) (sq_nonneg _)
  have hM2 : 0 < M * M := sq_pos_of_ne M hM
  have hM4 : 0 < u * ((M * M) * (M * M)) := Int.mul_pos hu (Int.mul_pos hM2 hM2)
  exact ⟨hid, by omega, by omega⟩

end D4DiscreteLandauGinzburgMeanFieldCriticalExponentBridge
