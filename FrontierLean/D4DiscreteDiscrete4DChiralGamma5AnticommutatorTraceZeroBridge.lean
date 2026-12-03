/-
  D4DiscreteDiscrete4DChiralGamma5AnticommutatorTraceZeroBridge.lean
  Constructive Flagship Bridge #352 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4D Weyl Chiral Projectors in the Chiral Basis γ_5 = diag(1, 1, -1, -1):
    2 P_+ = I_4 + γ_5 = diag(2, 2, 0, 0),   2 P_- = I_4 - γ_5 = diag(0, 0, 2, 2)
  - Exact idempotency (2 P_+)^2 = 2 (2 P_+) and (2 P_-)^2 = 2 (2 P_-),
  - Exact mutual orthogonality (2 P_+)(2 P_-) = 0 = (2 P_-)(2 P_+) & completeness 2 P_+ + 2 P_- = 2 I_4,
  - Exact balanced 4D chiral decomposition Tr(2 P_+) = Tr(2 P_-) = 4 & Tr(γ_5) = 0!
-/

namespace D4DiscreteDiscrete4DChiralGamma5AnticommutatorTraceZeroBridge

def g5 (i j : Fin 4) : Int :=
  if i = j then (if i.val < 2 then 1 else -1) else 0

def I4 (i j : Fin 4) : Int := if i = j then 1 else 0
def twoPp (i j : Fin 4) : Int := I4 i j + g5 i j
def twoPm (i j : Fin 4) : Int := I4 i j - g5 i j

def m4mul (A B : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

def m4tr (A : Fin 4 → Fin 4 → Int) : Int :=
  A 0 0 + A 1 1 + A 2 2 + A 3 3

/-- Theorem 1: Exact 4D chiral projector idempotency (2 P_±)^2 = 2 (2 P_±) & γ_5^2 = I_4 (0 axioms)! -/
theorem chiral_projectors_idempotent_and_g5_involution :
    (∀ i j : Fin 4, m4mul twoPp twoPp i j = 2 * twoPp i j) ∧
    (∀ i j : Fin 4, m4mul twoPm twoPm i j = 2 * twoPm i j) ∧
    (∀ i j : Fin 4, m4mul g5 g5 i j = I4 i j) := by
  decide

/-- Theorem 2: Exact mutual orthogonality (2 P_+)(2 P_-) = 0 = (2 P_-)(2 P_+) & completeness (0 axioms)! -/
theorem chiral_projectors_orthogonal_and_complete :
    (∀ i j : Fin 4, m4mul twoPp twoPm i j = 0) ∧
    (∀ i j : Fin 4, m4mul twoPm twoPp i j = 0) ∧
    (∀ i j : Fin 4, twoPp i j + twoPm i j = 2 * I4 i j) := by
  decide

/-- Theorem 3: Exact balanced 4D Weyl spinor traces Tr(2 P_+) = Tr(2 P_-) = 4 & Tr(γ_5) = 0 (0 axioms)! -/
theorem chiral_projectors_balanced_traces_and_g5_traceless :
    m4tr twoPp = 4 ∧ m4tr twoPm = 4 ∧ m4tr g5 = 0 ∧ m4tr I4 = 4 := by
  decide

end D4DiscreteDiscrete4DChiralGamma5AnticommutatorTraceZeroBridge
