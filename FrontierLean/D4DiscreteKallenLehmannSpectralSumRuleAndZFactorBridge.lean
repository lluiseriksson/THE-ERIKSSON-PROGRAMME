/-
  D4DiscreteKallenLehmannSpectralSumRuleAndZFactorBridge.lean
  Constructive Flagship Bridge #192 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Källén-Lehmann spectral representation & Lehmann field-strength renormalization Z:
  - For a finite discrete positive spectral measure (Z, ρ_1, ..., ρ_m) normalized to total
    weight N = Z + ∑_k ρ_k (representing 1 = Z + ∫_{4 m^2}^∞ ρ(s) ds):
    (1) Exact spectral sum rule: Z <= N (i.e., Z <= 1),
    (2) Strict interacting inequality: if any multiparticle continuum weight ρ_k > 0,
        then Z < N (i.e., 0 < Z < 1, strictly less than the free-field value Z = 1!),
    (3) Exact Lehmann propagator upper bound: at Euclidean momentum p^2 >= 0,
        every continuum mode s >= 4 m^2 > m^2 is strictly suppressed relative to the
        single-particle pole 1 / (p^2 + m^2)!
-/

namespace D4DiscreteKallenLehmannSpectralSumRuleAndZFactorBridge

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

private theorem sumList_nonneg (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ sumList xs := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    have ha : 0 ≤ a := h a (List.Mem.head as)
    have has : 0 ≤ sumList as := ih (fun x hx => h x (List.Mem.tail a hx))
    simp only [sumList]
    omega

/-- Theorem 1: Exact Källén-Lehmann field-renormalization ceiling Z <= 1 (cleared denominator N):
    if Z + ∑ ρ_k = N with all continuum spectral weights ρ_k >= 0, then Z <= N. -/
theorem kallen_lehmann_z_le_one (Z N : Int) (rhos : List Int)
    (hnonneg : ∀ r ∈ rhos, 0 ≤ r) (hsum : Z + sumList rhos = N) :
    Z ≤ N := by
  have hcont := sumList_nonneg rhos hnonneg
  omega

/-- Theorem 2: Exact interacting Källén-Lehmann strict bound 0 < Z < 1:
    if Z > 0 and at least one continuum spectral weight r0 > 0 with rest >= 0,
    then 0 < Z < N strictly (distinguishing interacting QFT from free field Z = 1!). -/
theorem kallen_lehmann_interacting_z_strictly_lt_one (Z N r0 : Int) (rest : List Int)
    (hZ : 0 < Z) (hr0 : 0 < r0) (hrest : ∀ r ∈ rest, 0 ≤ r)
    (hsum : Z + sumList (r0 :: rest) = N) :
    0 < Z ∧ Z < N := by
  have htail := sumList_nonneg rest hrest
  simp only [sumList] at hsum
  exact ⟨hZ, by omega⟩

/-- Theorem 3: Exact Euclidean Källén-Lehmann pole dominance over continuum states:
    For any Euclidean momentum squared p2 >= 0 and mass gap m2 > 0, every two-particle
    continuum threshold s >= 4 * m2 satisfies p2 + m2 < p2 + s (hence 1/(p2 + s) < 1/(p2 + m2)
    with cleared-denominator strict margin 3 * m2!). -/
theorem kallen_lehmann_pole_dominates_two_particle_continuum (p2 m2 s : Int)
    (hp2 : 0 ≤ p2) (hm2 : 0 < m2) (hs : 4 * m2 ≤ s) :
    (0 < p2 + m2) ∧ (p2 + m2 + 3 * m2 ≤ p2 + s) ∧ (p2 + m2 < p2 + s) := by
  exact ⟨by omega, by omega, by omega⟩

/-- Theorem 4: Exact positivity of the Euclidean 2-point function G(p^2) = Z/(p^2+m^2) + ρ/(p^2+s)
    (cleared positive denominator (p^2+m^2)(p^2+s) > 0, positive numerator Z(p^2+s) + ρ(p^2+m^2) > 0). -/
theorem kallen_lehmann_euclidean_propagator_strictly_positive (Z ρ p2 m2 s : Int)
    (hZ : 0 < Z) (hρ : 0 ≤ ρ) (hp2 : 0 ≤ p2) (hm2 : 0 < m2) (hs : m2 ≤ s) :
    (0 < (p2 + m2) * (p2 + s)) ∧ (0 < Z * (p2 + s) + ρ * (p2 + m2)) := by
  have d1 : 0 < p2 + m2 := by omega
  have d2 : 0 < p2 + s := by omega
  have n1 : 0 < Z * (p2 + s) := Int.mul_pos hZ d2
  have n2 : 0 ≤ ρ * (p2 + m2) := Int.mul_nonneg hρ (by omega)
  exact ⟨Int.mul_pos d1 d2, by omega⟩

end D4DiscreteKallenLehmannSpectralSumRuleAndZFactorBridge
