/-
  D4DiscreteDiscreteDiscreteChebyshevTBoundaryAndZeroValuesAllNBridge.lean
  Constructive Flagship Bridge #665 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Chebyshev First-Kind T_n(x) Boundary, Center & Zero-Node Laws:
  - Universal identity boundary:  T_n(1) = 1                 ∀ n ∈ N,
  - Universal antipodal boundary: T_n(-1) = (-1)^n           ∀ n ∈ N,
  - Universal zero-node values:   T_{2k+1}(0) = 0  and  T_{2k}(0) = (-1)^k  ∀ k ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteChebyshevTBoundaryAndZeroValuesAllNBridge

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Universal boundary normalization T_n(1) = 1 ∀ n ∈ N! -/
theorem chebyshev_T_at_one_all_n (n : Nat) :
    chebT n 1 = 1 ∧ chebT (n + 1) 1 = 1 := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h2 : m + 1 + 1 = m + 2 := by omega
    have hrec : chebT (m + 2) 1 = 2 * 1 * chebT (m + 1) 1 - chebT m 1 := rfl
    refine ⟨ih.2, ?_⟩
    rw [h2, hrec, ih.1, ih.2]; decide

/-- Theorem 2: Universal antipodal parity T_n(-1) = (-1)^n ∀ n ∈ N! -/
theorem chebyshev_T_at_neg_one_all_n (n : Nat) :
    chebT n (-1) = altSign n ∧ chebT (n + 1) (-1) = altSign (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h2 : m + 1 + 1 = m + 2 := by omega
    have hrec : chebT (m + 2) (-1) = 2 * (-1) * chebT (m + 1) (-1) - chebT m (-1) := rfl
    have ha1 : altSign (m + 1) = -altSign m := rfl
    have ha2 : altSign (m + 2) = -altSign (m + 1) := rfl
    refine ⟨ih.2, ?_⟩
    rw [h2, hrec, ih.1, ih.2, ha2, ha1]; grind

/-- Theorem 3: Universal zero-node values T_{2k}(0) = (-1)^k & T_{2k+1}(0) = 0 ∀ k ∈ N! -/
theorem chebyshev_T_at_zero_even_odd_all_k (k : Nat) :
    chebT (2 * k) 0 = altSign k ∧ chebT (2 * k + 1) 0 = 0 := by
  induction k with
  | zero => decide
  | succ m ih =>
    have he : 2 * (m + 1) = 2 * m + 2 := by omega
    have ho : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    have hre : chebT (2 * m + 2) 0 = 2 * 0 * chebT (2 * m + 1) 0 - chebT (2 * m) 0 := rfl
    have hro : chebT ((2 * m + 1) + 2) 0 = 2 * 0 * chebT ((2 * m + 1) + 1) 0 - chebT (2 * m + 1) 0 := rfl
    have ha : altSign (m + 1) = -altSign m := rfl
    rw [ho, he, hre, hro, ih.1, ih.2, ha]
    refine ⟨by grind, by grind⟩

end D4DiscreteDiscreteDiscreteChebyshevTBoundaryAndZeroValuesAllNBridge
