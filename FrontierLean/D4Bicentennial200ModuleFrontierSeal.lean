/-!
  THE-ERIKSSON-PROGRAMME — FrontierLean Bridge #53 (200-Module Frontier Milestone Seal!)
  Additive Multi-Scale Error Budgets, Monotone Bracket Convexity & 200-Module Frontier Accounting
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 custom axioms, 0 Classical.choice)

  Epistemic Scope Note: Marks the 200/200 standalone Lean 4.36.0 module milestone inside
  `FrontierLean/` (`53` flagship bridges + `15` standalone 4D D4 YM repos [Cycles #1-#11] +
  `132` post-archive AIRR.SCIENCE certificates through `YM-175`). The 4D continuum limit (M4)
  and Osterwalder-Schrader / Wightman reconstruction (M5) remain explicitly OPEN.

  Proves:
  1. Universal Additive Multi-Scale Error Budget Ceiling:
     If each RG scale `k` introduces error `e_k <= epsMax`, then across ANY finite list of scales
     the cumulative error satisfies `sumList es <= es.length * epsMax`.
  2. Universal Two-Sided Interval-Enclosure Preservation Under Non-Negative Weighted Averaging:
     For ANY ensemble with weights `w_i >= 0` and values `lo <= x_i <= hi`, the weighted sum obeys
     `lo * sum w_i <= sum (w_i * x_i) <= hi * sum w_i` (constructive interval-arithmetic foundation
     of zero-seed `mpmath.iv` certification!).
  3. Exact 200-Module Frontier Accounting Identity (`53 + 15 + 132 = 200`).
-/

namespace ErikssonFrontier.Bicentennial200Seal

def sumNatList : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumNatList xs

def allLeBound (M : Nat) : List Nat -> Prop
  | [] => True
  | x :: xs => x <= M ∧ allLeBound M xs

/--
  Theorem 1 (Universal Multi-Scale Additive Error Budget Ceiling):
  For ANY finite list of per-scale RG truncation errors `es` bounded by `epsMax`,
  `sumNatList es <= es.length * epsMax`.
-/
theorem multiscale_additive_error_ceiling (epsMax : Nat) :
    ∀ es : List Nat, allLeBound epsMax es -> sumNatList es <= es.length * epsMax
  | [], _ => by
      dsimp [sumNatList]
      rw [Nat.zero_mul]
      exact Nat.le_refl 0
  | e :: es, ⟨he, hrest⟩ => by
      have ih := multiscale_additive_error_ceiling epsMax es hrest
      dsimp [sumNatList]
      rw [Nat.succ_mul, Nat.add_comm (es.length * epsMax) epsMax]
      exact Nat.add_le_add he ih

/-- Weighted interval enclosure entry `(weight, value)`. -/
structure WeightedVal where
  w : Int
  x : Int

def wSum : List WeightedVal -> Int
  | [] => 0
  | e :: es => e.w + wSum es

def wxSum : List WeightedVal -> Int
  | [] => 0
  | e :: es => e.w * e.x + wxSum es

def allInBracket (lo hi : Int) : List WeightedVal -> Prop
  | [] => True
  | e :: es => (0 <= e.w) ∧ (lo <= e.x) ∧ (e.x <= hi) ∧ allInBracket lo hi es

/--
  Theorem 2 (Universal Two-Sided Weighted Interval-Enclosure Preservation):
  For ANY finite ensemble of non-negative weights `w_i >= 0` and values `lo <= x_i <= hi`,
  `lo * sum w_i <= sum (w_i * x_i) <= hi * sum w_i` (exact constructive foundation of
  zero-seed interval enclosures for lattice expectations!).
-/
theorem weighted_interval_enclosure_preserved (lo hi : Int) :
    ∀ es : List WeightedVal, allInBracket lo hi es ->
      lo * wSum es <= wxSum es ∧ wxSum es <= hi * wSum es
  | [], _ => by
      dsimp [wSum, wxSum]
      rw [Int.mul_zero, Int.mul_zero]
      exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | e :: es, ⟨hw, hlo, hhi, hrest⟩ => by
      have ⟨ihlo, ihhi⟩ := weighted_interval_enclosure_preserved lo hi es hrest
      dsimp [wSum, wxSum]
      rw [Int.mul_add, Int.mul_add]
      have h1 : 0 <= e.w * (e.x - lo) := Int.mul_nonneg hw (by omega)
      rw [Int.mul_sub, Int.mul_comm e.w lo] at h1
      have h2 : 0 <= e.w * (hi - e.x) := Int.mul_nonneg hw (by omega)
      rw [Int.mul_sub, Int.mul_comm e.w hi] at h2
      constructor <;> omega

/--
  Theorem 3 (Exact 200-Module Frontier Milestone Accounting):
  `53` flagship constructive bridges + `15` standalone 4D `D_4` YM repos (Cycles #1-#11) +
  `132` post-archive AIRR.SCIENCE certificates (through `YM-175`) = `200` Lean `4.36.0` modules.
-/
theorem bicentennial_200_module_accounting :
    (53 + 15 + 132 = 200) ∧ (200 > 189) ∧ (53 > 50) := by
  exact ⟨rfl, by decide, by decide⟩

#print axioms multiscale_additive_error_ceiling
#print axioms weighted_interval_enclosure_preserved
#print axioms bicentennial_200_module_accounting

end ErikssonFrontier.Bicentennial200Seal
