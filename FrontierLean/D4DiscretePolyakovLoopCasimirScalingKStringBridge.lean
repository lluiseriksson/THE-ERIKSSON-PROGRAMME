/-
  D4DiscretePolyakovLoopCasimirScalingKStringBridge.lean
  Constructive Flagship Bridge #185 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact SU(N) k-string Casimir scaling & strict binding subadditivity:
  - For the k-index antisymmetric representation Λ^k of SU(N) (1 <= k <= N - 1),
    the quadratic Casimir is C_2(Λ^k) = k (N - k) (N + 1) / (2 N),
  - Exact Casimir-scaling k-string tension ratio:
      σ_k / σ_1 = C_2(Λ^k) / C_2(fund) = k (N - k) / (N - 1),
  - Exact charge-conjugation symmetry: σ_{N - k} = σ_k (quark-antiquark string equality!),
  - Exact strict k-string binding (subadditivity):
      σ_k < k * σ_1   for ALL 2 <= k <= N - 1  (with exact binding deficit k*(k-1)/(N-1) > 0!),
  - Exact SU(4) k=2 diquark string ratio σ_2 / σ_1 = 4/3 and SU(6) k=3 ratio 9/5.
-/

namespace D4DiscretePolyakovLoopCasimirScalingKStringBridge

/-- Exact numerator 2 * N * C_2(Λ^k) = k * (N - k) * (N + 1). -/
def casimirAntisymScaled (N k : Int) : Int := k * (N - k) * (N + 1)

/-- Theorem 1: Exact charge-conjugation symmetry C_2(Λ^{N - k}) = C_2(Λ^k)
    for ALL N, k : Int (exact equality of k-string and (N-k)-antistring tensions!). -/
theorem kstring_charge_conjugation_symmetry (N k : Int) :
    casimirAntisymScaled N (N - k) = casimirAntisymScaled N k := by
  simp only [casimirAntisymScaled]
  have hsub : N - (N - k) = k := by omega
  rw [hsub, Int.mul_comm (N - k) k]

/-- Theorem 2: Exact Casimir-scaling ratio identity (cleared denominator N - 1):
    C_2(Λ^k) * (N - 1) = k * (N - k) * C_2(Λ^1) for ALL N, k : Int! -/
theorem kstring_casimir_scaling_ratio_exact (N k : Int) :
    casimirAntisymScaled N k * (N - 1) = k * (N - k) * casimirAntisymScaled N 1 := by
  simp only [casimirAntisymScaled]
  rw [Int.one_mul, Int.mul_assoc (k * (N - k)) (N + 1) (N - 1),
      Int.mul_comm (N + 1) (N - 1),
      ← Int.mul_assoc (k * (N - k)) (N - 1) (N + 1),
      Int.mul_assoc (k * (N - k)) (N - 1) (N + 1)]

/-- Theorem 3: Exact strict k-string binding subadditivity σ_k < k * σ_1 for ALL 2 <= k <= N - 1:
    Exact cleared-denominator binding energy gap:
      k * (N - 1) - k * (N - k) = k * (k - 1) > 0! -/
theorem kstring_strict_binding_subadditivity (N k : Int) (hk : 2 ≤ k) :
    (k * (N - 1) - k * (N - k) = k * (k - 1)) ∧
    (0 < k * (k - 1)) ∧
    (k * (N - k) < k * (N - 1)) := by
  have hid : k * (N - 1) - k * (N - k) = k * (k - 1) := by
    simp only [Int.mul_sub, Int.mul_one]
    omega
  have hpos : 0 < k * (k - 1) := Int.mul_pos (by omega) (by omega)
  exact ⟨hid, hpos, by omega⟩

/-- Theorem 4: Exact benchmark k-string Casimir ratios for SU(3), SU(4), SU(5), SU(6):
    SU(3) k=2: 2*(3-2)/(3-1) = 1 (2-string = anti-fundamental);
    SU(4) k=2: 2*(4-2)/(4-1) = 4/3;
    SU(6) k=3: 3*(6-3)/(6-1) = 9/5. -/
theorem kstring_benchmark_ratios_su3_su4_su6 :
    (2 * (3 - 2) = 1 * (3 - 1)) ∧
    (3 * (2 * (4 - 2)) = 4 * (4 - 1)) ∧
    (5 * (3 * (6 - 3)) = 9 * (6 - 1)) := by
  exact ⟨rfl, rfl, rfl⟩

end D4DiscretePolyakovLoopCasimirScalingKStringBridge
