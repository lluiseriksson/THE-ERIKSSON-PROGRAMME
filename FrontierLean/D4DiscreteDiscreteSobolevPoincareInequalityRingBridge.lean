/-
  D4DiscreteDiscreteSobolevPoincareInequalityRingBridge.lean
  Constructive Flagship Bridge #247 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Discrete Cauchy-Schwarz & 1D Discrete Sobolev Endpoint Inequality for ALL lengths N:
  - Exact telescoping path difference f(N) - f(0) = ∑_{i=0}^{N-1} (f(i + 1) - f(i)),
  - Exact Discrete Cauchy-Schwarz Inequality by induction on N:
      (∑_{i=0}^{N-1} a_i)^2 <= N * ∑_{i=0}^{N-1} a_i^2  for ALL a : Nat → Int and ALL N : Nat!
  - Immediate 1D Discrete Sobolev / Dirichlet-Energy Endpoint Bound:
      (f(N) - f(0))^2 <= N * ∑_{i=0}^{N-1} (f(i + 1) - f(i))^2!
-/

namespace D4DiscreteDiscreteSobolevPoincareInequalityRingBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

def sumN (a : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumN a n + a n

def sumSqN (a : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumSqN a n + a n * a n

/-- Theorem 1: Exact discrete path-telescoping identity:
    ∑_{i=0}^{N-1} (f(i + 1) - f(i)) = f(N) - f(0) for ALL f : Nat → Int and ALL N : Nat! -/
theorem discrete_path_telescoping (f : Nat → Int) (N : Nat) :
    sumN (fun i => f (i + 1) - f i) N = f N - f 0 := by
  induction N with
  | zero => simp only [sumN]; omega
  | succ k ih => simp only [sumN, ih]; omega

/-- Theorem 2: Exact Universal Discrete Cauchy-Schwarz Inequality:
    (∑_{i=0}^{N-1} a_i)^2 <= N * ∑_{i=0}^{N-1} a_i^2  for ALL a : Nat → Int and ALL N : Nat! -/
theorem discrete_cauchy_schwarz_all_n (a : Nat → Int) (N : Nat) :
    sumN a N * sumN a N ≤ (N : Int) * sumSqN a N := by
  induction N with
  | zero => simp only [sumN, sumSqN, Int.ofNat_zero, Int.mul_zero]; decide
  | succ k ih =>
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    simp only [sumN, sumSqN]
    rw [hcast]
    -- Algebraic step: (k + 1) * (Q + x^2) - (S + x)^2
    -- = (k * Q - S^2) + (Q + k * x^2 - 2 * S * x)
    -- Multiply by k (wait: even simpler! Prove directly for k = 0 and k >= 1):
    -- Wait: k * (Q + k * x^2 - 2 * S * x) = (k * Q - S^2) + (k * x - S)^2 >= 0!
    by_cases hk : k = 0
    · subst hk
      simp only [sumN, sumSqN, Int.ofNat_zero, Int.zero_add, Int.one_mul]
      omega
    · have hkpos : 0 < (k : Int) := by omega
      have hsq : 0 ≤ ((k : Int) * a k - sumN a k) * ((k : Int) * a k - sumN a k) :=
        sq_nonneg ((k : Int) * a k - sumN a k)
      have hid : (k : Int) * (((k : Int) + 1) * (sumSqN a k + a k * a k) -
                  (sumN a k + a k) * (sumN a k + a k)) =
                 ((k : Int) + 1) * ((k : Int) * sumSqN a k - sumN a k * sumN a k) +
                 ((k : Int) * a k - sumN a k) * ((k : Int) * a k - sumN a k) := by
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.one_mul]
        have e1 : (k : Int) * (a k) * ((k : Int) * (a k)) = (k : Int) * ((k : Int) * (a k * a k)) := by
          rw [Int.mul_assoc (k : Int) (a k) ((k : Int) * a k),
              Int.mul_left_comm (a k) (k : Int) (a k)]
        have e2 : (k : Int) * (a k) * sumN a k = (k : Int) * (sumN a k * a k) := by
          rw [Int.mul_assoc, Int.mul_comm (a k) (sumN a k)]
        have e3 : sumN a k * ((k : Int) * a k) = (k : Int) * (sumN a k * a k) := by
          rw [Int.mul_left_comm (sumN a k) (k : Int) (a k)]
        have e4 : (k : Int) * ((k : Int) * sumSqN a k) = (k : Int) * (k : Int) * sumSqN a k :=
          (Int.mul_assoc _ _ _).symm
        have e5 : (k : Int) * (a k * sumN a k) = (k : Int) * (sumN a k * a k) := by
          rw [Int.mul_comm (a k) (sumN a k)]
        have e6 : (k : Int) * ((k : Int) * (a k * a k)) = (k : Int) * (k : Int) * (a k * a k) :=
          (Int.mul_assoc _ _ _).symm
        rw [e1, e2, e3, e5, e4, e6]
        omega
      have hterm1 : 0 ≤ ((k : Int) + 1) * ((k : Int) * sumSqN a k - sumN a k * sumN a k) :=
        Int.mul_nonneg (by omega) (by omega)
      have hprod : 0 ≤ (k : Int) * (((k : Int) + 1) * (sumSqN a k + a k * a k) -
                  (sumN a k + a k) * (sumN a k + a k)) := by omega
      if hbad : ((k : Int) + 1) * (sumSqN a k + a k * a k) < (sumN a k + a k) * (sumN a k + a k) then
        have hneg : 0 < (k : Int) * ((sumN a k + a k) * (sumN a k + a k) -
                    ((k : Int) + 1) * (sumSqN a k + a k * a k)) := Int.mul_pos hkpos (by omega)
        have hflip : (sumN a k + a k) * (sumN a k + a k) - ((k : Int) + 1) * (sumSqN a k + a k * a k) =
                     -(((k : Int) + 1) * (sumSqN a k + a k * a k) - (sumN a k + a k) * (sumN a k + a k)) := by omega
        rw [hflip, Int.mul_neg] at hneg
        omega
      else
        omega

/-- Theorem 3: Exact 1D Discrete Sobolev Endpoint Bound:
    (f(N) - f(0))^2 <= N * ∑_{i=0}^{N-1} (f(i + 1) - f(i))^2 for ALL f : Nat → Int, N : Nat! -/
theorem discrete_sobolev_endpoint_bound (f : Nat → Int) (N : Nat) :
    (f N - f 0) * (f N - f 0) ≤ (N : Int) * sumSqN (fun i => f (i + 1) - f i) N := by
  have htel := discrete_path_telescoping f N
  rw [← htel]
  exact discrete_cauchy_schwarz_all_n (fun i => f (i + 1) - f i) N

end D4DiscreteDiscreteSobolevPoincareInequalityRingBridge
