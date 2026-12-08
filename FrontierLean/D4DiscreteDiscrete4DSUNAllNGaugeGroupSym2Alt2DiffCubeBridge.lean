/-
  D4DiscreteDiscrete4DSUNAllNGaugeGroupSym2Alt2DiffCubeBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DSUNAllNGaugeGroupSym2Alt2DiffCubeBridge

/-- Theorem 1: Exact all-N identity: (dim Sym^2)^3 - (dim Alt^2)^3 = N^3*(3*N^2 + 1)/4 (scaled by 8, 0 axioms). -/
theorem sun_sym2_cube_minus_alt2_cube_all_n (N : Nat) (hN : N ≥ 1) :
    (N * (N + 1)) * (N * (N + 1)) * (N * (N + 1)) -
    (N * (N - 1)) * (N * (N - 1)) * (N * (N - 1)) =
    2 * (N * N * N) * (3 * (N * N) + 1) := by
  cases N with
  | zero => omega
  | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 1 + 1 = m + 2 := rfl
      rw [h1, h2]
      have fa : ((m + 1) * (m + 2)) * ((m + 1) * (m + 2)) * ((m + 1) * (m + 2)) =
          ((m + 1) * (m + 1) * (m + 1)) * ((m + 2) * (m + 2) * (m + 2)) := by ac_rfl
      have fb : ((m + 1) * m) * ((m + 1) * m) * ((m + 1) * m) =
          ((m + 1) * (m + 1) * (m + 1)) * (m * m * m) := by ac_rfl
      have fc : 2 * ((m + 1) * (m + 1) * (m + 1)) * (3 * ((m + 1) * (m + 1)) + 1) =
          ((m + 1) * (m + 1) * (m + 1)) * (2 * (3 * ((m + 1) * (m + 1)) + 1)) := by ac_rfl
      rw [fa, fb, fc, ← Nat.mul_sub]
      congr 1
      have hsq2 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
        have h2m : m * 2 = 2 * m := Nat.mul_comm m 2
        simp only [Nat.add_mul, Nat.mul_add, h2m]; omega
      have hcb2 : (m + 2) * (m + 2) * (m + 2) = m * m * m + 6 * (m * m) + 12 * m + 8 := by
        rw [hsq2]
        have c1 : m * m * 2 = 2 * (m * m) := Nat.mul_comm (m * m) 2
        have c2 : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m
        have c3 : 4 * m * 2 = 8 * m := by
          calc 4 * m * 2 = (4 * 2) * m := by ac_rfl
            _ = 8 * m := rfl
        simp only [Nat.add_mul, Nat.mul_add, c1, c2, c3]; omega
      have hsq1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      rw [hcb2, hsq1]; omega

/-- Theorem 2: Exact all-N sum: (dim Sym^2)^3 + (dim Alt^2)^3 = N^4*(N^2 + 3)/4 (scaled by 8, 0 axioms). -/
theorem sun_sym2_cube_plus_alt2_cube_all_n (N : Nat) (hN : N ≥ 1) :
    (N * (N + 1)) * (N * (N + 1)) * (N * (N + 1)) +
    (N * (N - 1)) * (N * (N - 1)) * (N * (N - 1)) =
    2 * (N * N * N * N) * (N * N + 3) := by
  cases N with
  | zero => omega
  | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 1 + 1 = m + 2 := rfl
      rw [h1, h2]
      have fa : ((m + 1) * (m + 2)) * ((m + 1) * (m + 2)) * ((m + 1) * (m + 2)) =
          ((m + 1) * (m + 1) * (m + 1)) * ((m + 2) * (m + 2) * (m + 2)) := by ac_rfl
      have fb : ((m + 1) * m) * ((m + 1) * m) * ((m + 1) * m) =
          ((m + 1) * (m + 1) * (m + 1)) * (m * m * m) := by ac_rfl
      have fc : 2 * ((m + 1) * (m + 1) * (m + 1) * (m + 1)) * ((m + 1) * (m + 1) + 3) =
          ((m + 1) * (m + 1) * (m + 1)) * (2 * (m + 1) * ((m + 1) * (m + 1) + 3)) := by ac_rfl
      rw [fa, fb, fc, ← Nat.mul_add]
      congr 1
      have hsq2 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
        have h2m : m * 2 = 2 * m := Nat.mul_comm m 2
        simp only [Nat.add_mul, Nat.mul_add, h2m]; omega
      have hcb2 : (m + 2) * (m + 2) * (m + 2) = m * m * m + 6 * (m * m) + 12 * m + 8 := by
        rw [hsq2]
        have c1 : m * m * 2 = 2 * (m * m) := Nat.mul_comm (m * m) 2
        have c2 : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m
        have c3 : 4 * m * 2 = 8 * m := by
          calc 4 * m * 2 = (4 * 2) * m := by ac_rfl
            _ = 8 * m := rfl
        simp only [Nat.add_mul, Nat.mul_add, c1, c2, c3]; omega
      have hsq1 : (m + 1) * (m + 1) + 3 = m * m + 2 * m + 4 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      rw [hcb2, hsq1]
      have d1 : 2 * m * (m * m) = 2 * (m * m * m) := by ac_rfl
      have d2 : 2 * m * (2 * m) = 4 * (m * m) := by
        calc 2 * m * (2 * m) = (2 * 2) * (m * m) := by ac_rfl
          _ = 4 * (m * m) := rfl
      have d3 : 2 * m * 4 = 8 * m := by
        calc 2 * m * 4 = (2 * 4) * m := by ac_rfl
          _ = 8 * m := rfl
      have d4 : 2 * (2 * m) = 4 * m := by omega
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, d1, d2, d3, d4]
      omega

/-- Theorem 3: Concrete check SU(2): 27-1=26, 27+1=28 (perfect!); SU(3): 216-27=189, 216+27=243=3^5 (0 axioms). -/
theorem sun_sym2_alt2_cubes_concrete :
    3 ^ 3 - 1 ^ 3 = 26 ∧ 3 ^ 3 + 1 ^ 3 = 28 ∧ 6 ^ 3 - 3 ^ 3 = 189 ∧ 6 ^ 3 + 3 ^ 3 = 243 := by
  decide

end D4DiscreteDiscrete4DSUNAllNGaugeGroupSym2Alt2DiffCubeBridge
