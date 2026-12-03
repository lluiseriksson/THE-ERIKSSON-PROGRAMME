/-
  D4DiscreteDiscreteDiscretePellSqrt2UnitGroupNormAllNBridge.lean
  Constructive Flagship Bridge #554 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Algebraic Integer Unit Group of Z[√2] (Exact W(F_4) / π/4 Reflection Field):
  With (1 + √2)^n = a_n + b_n √2 (a_0=1, b_0=0, a_{n+1} = a_n + 2 b_n, b_{n+1} = a_n + b_n):
  - Exact Pell norm law: a_n^2 - 2 * b_n^2 = (-1)^n  ∀ n ∈ N!
  - Exact Pell-Lucas second-order recurrences: a_{n+2} = 2 a_{n+1} + a_n and b_{n+2} = 2 b_{n+1} + b_n!
  - Exact even-index positive Pell solutions: (a_{2k})^2 - 2 * (b_{2k})^2 = +1 ∀ k ∈ N!
-/

namespace D4DiscreteDiscreteDiscretePellSqrt2UnitGroupNormAllNBridge

def pellA : Nat → Int
  | 0 => 1
  | n + 1 => pellA n + 2 * pellB n
where
  pellB : Nat → Int
  | 0 => 0
  | n + 1 => pellA n + pellB n

def pA (n : Nat) : Int := pellA n
def pB (n : Nat) : Int := pellA.pellB n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Universal Z[√2] unit-group Pell norm identity a_n^2 - 2 b_n^2 = (-1)^n ∀ n ∈ N! -/
theorem pell_sqrt2_unit_norm_all_n (n : Nat) :
    pA n * pA n - 2 * pB n * pB n = altSign n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have ha : pA (m + 1) = pA m + 2 * pB m := rfl
    have hb : pB (m + 1) = pA m + pB m := rfl
    have hs : altSign (m + 1) = -altSign m := rfl
    rw [ha, hb, hs]; grind

/-- Theorem 2: Universal second-order Pell-Lucas recurrences a_{n+2} = 2 a_{n+1} + a_n & b_{n+2} = 2 b_{n+1} + b_n! -/
theorem pell_second_order_recurrences_all_n (n : Nat) :
    pA (n + 2) = 2 * pA (n + 1) + pA n ∧
    pB (n + 2) = 2 * pB (n + 1) + pB n := by
  have ha1 : pA (n + 1) = pA n + 2 * pB n := rfl
  have hb1 : pB (n + 1) = pA n + pB n := rfl
  have ha2 : pA (n + 2) = pA (n + 1) + 2 * pB (n + 1) := rfl
  have hb2 : pB (n + 2) = pA (n + 1) + pB (n + 1) := rfl
  refine ⟨by rw [ha2, ha1, hb1]; grind, by rw [hb2, ha1, hb1]; grind⟩

/-- Theorem 3: Universal positive-norm even Pell solutions (a_{2k})^2 - 2 (b_{2k})^2 = +1 ∀ k ∈ N! -/
theorem pell_even_positive_solutions_all_k (k : Nat) :
    pA (2 * k) * pA (2 * k) - 2 * pB (2 * k) * pB (2 * k) = 1 := by
  have hs : ∀ m : Nat, altSign (2 * m) = 1 := by
    intro m; induction m with
    | zero => decide
    | succ j ih =>
      have h2 : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [h2]
      have hstep : altSign (2 * j + 2) = -(-altSign (2 * j)) := rfl
      rw [hstep, ih]; decide
  rw [pell_sqrt2_unit_norm_all_n (2 * k), hs k]

end D4DiscreteDiscreteDiscretePellSqrt2UnitGroupNormAllNBridge
