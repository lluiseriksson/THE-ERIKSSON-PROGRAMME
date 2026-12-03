/-
  D4DiscreteDiscrete4DSelfDualInstantonActionChernNumberBridge.lean
  Constructive Flagship Bridge #366 (Zero Classical.choice, Zero sorry, Zero warnings).

  4D Euclidean Yang-Mills BPST Topological Instanton Bound S ≥ |Q| & Self-Duality Characterization:
  With 3-component color-electric E and color-magnetic B, action S = ‖E‖^2 + ‖B‖^2 and
  Pontryagin topological charge density Q = 2 ⟨E, B⟩:
  - Exact two-sided Bogomolny identities: S - Q = ‖E - B‖^2 ≥ 0 and S + Q = ‖E + B‖^2 ≥ 0,
  - Exact instanton characterization: S = Q ⟺ E = B (self-dual F = *F!),
  - Exact anti-instanton characterization: S = -Q ⟺ E = -B (anti-self-dual F = -*F!)!
-/

namespace D4DiscreteDiscrete4DSelfDualInstantonActionChernNumberBridge

def actYM (e1 e2 e3 b1 b2 b3 : Int) : Int :=
  e1 * e1 + e2 * e2 + e3 * e3 + b1 * b1 + b2 * b2 + b3 * b3

def topQ (e1 e2 e3 b1 b2 b3 : Int) : Int :=
  2 * (e1 * b1 + e2 * b2 + e3 * b3)

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h2 h2
    have h4 : (-a) * (-a) = a * a := by grind
    omega

private theorem sum3_sq_zero_iff (x y z : Int) :
    x * x + y * y + z * z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  have sx := sq_nonneg x; have sy := sq_nonneg y; have sz := sq_nonneg z
  constructor
  · intro h
    have hx : x * x = 0 := by omega
    have hy : y * y = 0 := by omega
    have hz : z * z = 0 := by omega
    exact ⟨by rcases Int.mul_eq_zero.mp hx with a | a <;> exact a,
           by rcases Int.mul_eq_zero.mp hy with a | a <;> exact a,
           by rcases Int.mul_eq_zero.mp hz with a | a <;> exact a⟩
  · intro ⟨hx, hy, hz⟩; subst hx; subst hy; subst hz; omega

/-- Theorem 1: Exact BPST Bogomolny topological bound -S ≤ Q ≤ S (i.e. S ≥ |Q|) ∀ E, B ∈ Z^3! -/
theorem bpst_topological_action_bound (e1 e2 e3 b1 b2 b3 : Int) :
    topQ e1 e2 e3 b1 b2 b3 ≤ actYM e1 e2 e3 b1 b2 b3 ∧
    -topQ e1 e2 e3 b1 b2 b3 ≤ actYM e1 e2 e3 b1 b2 b3 := by
  have hm : actYM e1 e2 e3 b1 b2 b3 - topQ e1 e2 e3 b1 b2 b3 =
      (e1 - b1) * (e1 - b1) + (e2 - b2) * (e2 - b2) + (e3 - b3) * (e3 - b3) := by
    simp only [actYM, topQ]; grind
  have hp : actYM e1 e2 e3 b1 b2 b3 + topQ e1 e2 e3 b1 b2 b3 =
      (e1 + b1) * (e1 + b1) + (e2 + b2) * (e2 + b2) + (e3 + b3) * (e3 + b3) := by
    simp only [actYM, topQ]; grind
  have s1 := sq_nonneg (e1 - b1); have s2 := sq_nonneg (e2 - b2); have s3 := sq_nonneg (e3 - b3)
  have p1 := sq_nonneg (e1 + b1); have p2 := sq_nonneg (e2 + b2); have p3 := sq_nonneg (e3 + b3)
  omega

/-- Theorem 2: Exact self-dual instanton characterization: S = Q ⟺ E = B! -/
theorem bpst_self_dual_instanton_iff (e1 e2 e3 b1 b2 b3 : Int) :
    actYM e1 e2 e3 b1 b2 b3 = topQ e1 e2 e3 b1 b2 b3 ↔ e1 = b1 ∧ e2 = b2 ∧ e3 = b3 := by
  have hm : actYM e1 e2 e3 b1 b2 b3 - topQ e1 e2 e3 b1 b2 b3 =
      (e1 - b1) * (e1 - b1) + (e2 - b2) * (e2 - b2) + (e3 - b3) * (e3 - b3) := by
    simp only [actYM, topQ]; grind
  have hiff := sum3_sq_zero_iff (e1 - b1) (e2 - b2) (e3 - b3)
  omega

/-- Theorem 3: Exact anti-self-dual anti-instanton characterization: S = -Q ⟺ E = -B! -/
theorem bpst_anti_self_dual_iff (e1 e2 e3 b1 b2 b3 : Int) :
    actYM e1 e2 e3 b1 b2 b3 = -topQ e1 e2 e3 b1 b2 b3 ↔ e1 = -b1 ∧ e2 = -b2 ∧ e3 = -b3 := by
  have hp : actYM e1 e2 e3 b1 b2 b3 + topQ e1 e2 e3 b1 b2 b3 =
      (e1 + b1) * (e1 + b1) + (e2 + b2) * (e2 + b2) + (e3 + b3) * (e3 + b3) := by
    simp only [actYM, topQ]; grind
  have hiff := sum3_sq_zero_iff (e1 + b1) (e2 + b2) (e3 + b3)
  omega

end D4DiscreteDiscrete4DSelfDualInstantonActionChernNumberBridge
