/-
  D4DiscreteDiscrete4DTHooftInstantonSymbolsSO4SplitBridge.lean
  Constructive Flagship Bridge #443 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4D Euclidean 't Hooft Self-Dual η^a and Anti-Self-Dual η̄^a Symbols (BPST Instanton Algebra!):
  Representing η^1, η^2, η^3 (self-dual) and η̄^1, η̄^2, η̄^3 (anti-self-dual) as explicit 4x4 skew-symmetric
  integer matrices:
  - Exact quaternionic Clifford squares: (η^a)^2 = -I_4 and (η̄^a)^2 = -I_4 for all a ∈ {1, 2, 3},
  - Exact su(2)_L and su(2)_R commutation relations: η^1 η^2 = η^3 (cyclic) and η̄^1 η̄^2 = η̄^3 (cyclic),
  - Exact mutual commutativity [η^a, η̄^b] = 0 for ALL 9 pairs (a, b) ∈ {1, 2, 3}^2 (so(4) = su(2)_L ⊕ su(2)_R)!
-/

namespace D4DiscreteDiscrete4DTHooftInstantonSymbolsSO4SplitBridge

abbrev M4 := Fin 4 → Fin 4 → Int

def mul4 (A B : M4) : M4 := fun r c =>
  A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c

def negId4 : M4 := fun r c => if r = c then -1 else 0

def matEq (A B : M4) : Bool :=
  (List.finRange 4).all fun r => (List.finRange 4).all fun c => decide (A r c = B r c)

-- Left multiplication by i, j, k on R^4 ≅ H (self-dual η^1, η^2, η^3):
def eta1 : M4 := fun r c =>
  match r.val, c.val with
  | 0, 1 => -1 | 1, 0 => 1 | 2, 3 => -1 | 3, 2 => 1 | _, _ => 0
def eta2 : M4 := fun r c =>
  match r.val, c.val with
  | 0, 2 => -1 | 2, 0 => 1 | 1, 3 => 1 | 3, 1 => -1 | _, _ => 0
def eta3 : M4 := fun r c =>
  match r.val, c.val with
  | 0, 3 => -1 | 3, 0 => 1 | 1, 2 => -1 | 2, 1 => 1 | _, _ => 0

-- Right multiplication by -i, -j, -k on R^4 ≅ H (anti-self-dual η̄^1, η̄^2, η̄^3):
def bar1 : M4 := fun r c =>
  match r.val, c.val with
  | 0, 1 => 1 | 1, 0 => -1 | 2, 3 => -1 | 3, 2 => 1 | _, _ => 0
def bar2 : M4 := fun r c =>
  match r.val, c.val with
  | 0, 2 => 1 | 2, 0 => -1 | 1, 3 => 1 | 3, 1 => -1 | _, _ => 0
def bar3 : M4 := fun r c =>
  match r.val, c.val with
  | 0, 3 => 1 | 3, 0 => -1 | 1, 2 => -1 | 2, 1 => 1 | _, _ => 0

/-- Theorem 1: Exact quaternionic squares (η^a)^2 = -I_4 and (η̄^a)^2 = -I_4 for all a = 1, 2, 3 (0 axioms)! -/
theorem thooft_symbols_square_to_neg_id :
    matEq (mul4 eta1 eta1) negId4 = true ∧
    matEq (mul4 eta2 eta2) negId4 = true ∧
    matEq (mul4 eta3 eta3) negId4 = true ∧
    matEq (mul4 bar1 bar1) negId4 = true ∧
    matEq (mul4 bar2 bar2) negId4 = true ∧
    matEq (mul4 bar3 bar3) negId4 = true := by
  decide

/-- Theorem 2: Exact su(2)_L & su(2)_R cyclic products η^1 η^2 = η^3 and η̄^1 η̄^2 = η̄^3 (0 axioms)! -/
theorem thooft_symbols_su2_left_and_right_closure :
    matEq (mul4 eta1 eta2) eta3 = true ∧
    matEq (mul4 eta2 eta3) eta1 = true ∧
    matEq (mul4 eta3 eta1) eta2 = true ∧
    matEq (mul4 bar1 bar2) bar3 = true ∧
    matEq (mul4 bar2 bar3) bar1 = true ∧
    matEq (mul4 bar3 bar1) bar2 = true := by
  decide

/-- Theorem 3: Exact mutual commutativity [η^a, η̄^b] = 0 across ALL 9 pairs (so(4) ≅ su(2)_L ⊕ su(2)_R) (0 axioms)! -/
theorem thooft_symbols_all_nine_pairs_commute :
    matEq (mul4 eta1 bar1) (mul4 bar1 eta1) = true ∧
    matEq (mul4 eta1 bar2) (mul4 bar2 eta1) = true ∧
    matEq (mul4 eta1 bar3) (mul4 bar3 eta1) = true ∧
    matEq (mul4 eta2 bar1) (mul4 bar1 eta2) = true ∧
    matEq (mul4 eta2 bar2) (mul4 bar2 eta2) = true ∧
    matEq (mul4 eta2 bar3) (mul4 bar3 eta2) = true ∧
    matEq (mul4 eta3 bar1) (mul4 bar1 eta3) = true ∧
    matEq (mul4 eta3 bar2) (mul4 bar2 eta3) = true ∧
    matEq (mul4 eta3 bar3) (mul4 bar3 eta3) = true := by
  decide

end D4DiscreteDiscrete4DTHooftInstantonSymbolsSO4SplitBridge
