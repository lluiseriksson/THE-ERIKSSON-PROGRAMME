/-
  D4DiscreteWardTakahashiChiralIdentityBridge.lean
  Constructive Flagship Bridge #182 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact discrete Ward-Takahashi / Noether conservation identities on a periodic lattice:
  - For ANY conserved vector current J on a periodic ring C_4, the sum of divergences
    vanishes identically: ∑_{x ∈ C_4} (∂^* J)(x) = 0,
  - Exact PCAC (Partially Conserved Axial Current) Ward identity:
      ∂^* J_A(x) = 2 m P(x)  ==>  ∑_x 2 m P(x) = 0  (integrated chiral Ward identity!),
  - In the chiral limit m = 0, the axial current is strictly conserved (∂^* J_A = 0)
    and any constant background source decouples identically.
-/

namespace D4DiscreteWardTakahashiChiralIdentityBridge

/-- Discrete backward divergence (∂^* J)_i = J_i - J_{i-1} on a periodic 4-site lattice. -/
def bdiv0 (j0 j3 : Int) : Int := j0 - j3
def bdiv1 (j1 j0 : Int) : Int := j1 - j0
def bdiv2 (j2 j1 : Int) : Int := j2 - j1
def bdiv3 (j3 j2 : Int) : Int := j3 - j2

/-- Theorem 1: Exact integrated discrete Ward-Takahashi current conservation on C_4:
    ∑_{x ∈ C_4} (∂^* J)(x) = 0 identically for ANY current J = (j0, j1, j2, j3). -/
theorem ward_takahashi_integrated_current_conservation (j0 j1 j2 j3 : Int) :
    bdiv0 j0 j3 + bdiv1 j1 j0 + bdiv2 j2 j1 + bdiv3 j3 j2 = 0 := by
  simp only [bdiv0, bdiv1, bdiv2, bdiv3]
  omega

/-- Theorem 2: Exact integrated PCAC chiral Ward identity:
    If (∂^* J_A)(x) = 2 * m * P(x) at every site x ∈ C_4, then
    2 * m * (P0 + P1 + P2 + P3) = 0, hence for m ≠ 0 the total pseudoscalar density vanishes! -/
theorem pcac_integrated_pseudoscalar_sum_rule (j0 j1 j2 j3 m p0 p1 p2 p3 : Int)
    (h0 : bdiv0 j0 j3 = 2 * m * p0)
    (h1 : bdiv1 j1 j0 = 2 * m * p1)
    (h2 : bdiv2 j2 j1 = 2 * m * p2)
    (h3 : bdiv3 j3 j2 = 2 * m * p3) :
    2 * m * (p0 + p1 + p2 + p3) = 0 := by
  have hcons := ward_takahashi_integrated_current_conservation j0 j1 j2 j3
  rw [h0, h1, h2, h3] at hcons
  simp only [Int.mul_add]
  omega

/-- Theorem 3: Exact chiral-limit (m = 0) Ward-Takahashi conservation:
    If m = 0 and (∂^* J_A)(x) = 2 m P(x), then J_A is spatially constant: j0 = j1 = j2 = j3! -/
theorem chiral_limit_constant_axial_current (j0 j1 j2 j3 p0 p1 p2 : Int)
    (h0 : bdiv0 j0 j3 = 2 * 0 * p0)
    (h1 : bdiv1 j1 j0 = 2 * 0 * p1)
    (h2 : bdiv2 j2 j1 = 2 * 0 * p2) :
    j0 = j1 ∧ j1 = j2 ∧ j2 = j3 := by
  simp only [bdiv0, bdiv1, bdiv2, Int.mul_zero, Int.zero_mul] at h0 h1 h2
  exact ⟨by omega, by omega, by omega⟩

end D4DiscreteWardTakahashiChiralIdentityBridge
