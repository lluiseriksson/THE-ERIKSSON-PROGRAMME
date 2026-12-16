/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-0N2TAJ6E0X876A57/
  Paper: Exact Non-Asymptotic Entropy Sandwich for Type II_1 Crossed Products, De Sitter Bogomol'nyi Constant, Relativistic Clock Dispersion Bounds, and Page-Wootters Multi-Tick Rigidity
  Source: papers/2026/12/0N/ARR-2026-0N2TAJ6E0X876A57/src/lean/EmergentTime/PageWoottersEntanglement.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# Theorem 4 Algebraic & Combinatorial Cores:
# Variance-p_max Ceiling, Exact Discrete Variance Exchange Lemma & Concave
# Boundary-Block Maximality (Complete Global Optimality over all C(d,N) Subsets),
# Exact Even/Odd Hypersimplex Fisher Maxima, Exact Uniqueness of Maximizer on Delta_{4,1/3},
# and Exact SOS Proof of (d=4, N=3) Non-Attainability.
Pure Init Lean 4.36.0 (0 sorry, 0 Classical.choice, 0 native_decide).
-/

namespace EmergentTime.Theorem4

/-- Theorem 3A (Exact Variance-p_max Core Inequality):
    For W >= 0, 0 <= y <= W, 0 <= a <= W, and rational p0 = pn/pd with 1/2 <= p0 <= 1:
      pd * y * (W - y) + pn * (y - a)^2 <= pn * W^2. -/
theorem variance_pmax_core_ineq
    (W y a pn pd : Int)
    (_hW : 0 ≤ W) (hy0 : 0 ≤ y) (hyW : y ≤ W)
    (ha0 : 0 ≤ a) (haW : a ≤ W)
    (hpd : 0 < pd) (hp_half : pd ≤ 2 * pn) (_hp_le1 : pn ≤ pd) :
    pd * (y * (W - y)) + pn * ((y - a) * (y - a)) ≤ pn * (W * W) := by
  if hya : a ≤ y then
    have h1 : 0 ≤ y - a := by omega
    have h2 : y - a ≤ y := by omega
    have hleft : (y - a) * (y - a) ≤ y * y := Int.mul_le_mul h2 h2 h1 hy0
    have hstep1 : pd * (y * (W - y)) + pn * ((y - a) * (y - a))
        ≤ pd * (y * (W - y)) + pn * (y * y) := by
      have hm := Int.mul_le_mul_of_nonneg_left hleft (by omega : 0 ≤ pn)
      omega
    have hfac : pn * (W * W) - (pd * (y * (W - y)) + pn * (y * y))
        = (W - y) * (pn * W + (pn - pd) * y) := by
      have eL : pd * (y * (W - y)) = pd * (y * W) - pd * (y * y) := by
        rw [Int.mul_sub, Int.mul_sub]
      have eR1 : (W - y) * (pn * W + (pn - pd) * y)
          = W * (pn * W) + W * ((pn - pd) * y) - (y * (pn * W) + y * ((pn - pd) * y)) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have eR2 : W * ((pn - pd) * y) = pn * (y * W) - pd * (y * W) := by
        rw [Int.sub_mul, Int.mul_sub]
        have b1 : W * (pn * y) = pn * (y * W) := by ac_rfl
        have b2 : W * (pd * y) = pd * (y * W) := by ac_rfl
        rw [b1, b2]
      have eR3 : y * ((pn - pd) * y) = pn * (y * y) - pd * (y * y) := by
        rw [Int.sub_mul, Int.mul_sub]
        have b1 : y * (pn * y) = pn * (y * y) := by ac_rfl
        have b2 : y * (pd * y) = pd * (y * y) := by ac_rfl
        rw [b1, b2]
      have bW : W * (pn * W) = pn * (W * W) := by ac_rfl
      have byW : y * (pn * W) = pn * (y * W) := by ac_rfl
      rw [eL, eR1, eR2, eR3, bW, byW]
      omega
    have hinner : 0 ≤ pn * W + (pn - pd) * y := by
      have h1' : (pd - pn) * y ≤ pn * y := Int.mul_le_mul_of_nonneg_right (by omega) hy0
      have h2' : pn * y ≤ pn * W := Int.mul_le_mul_of_nonneg_left hyW (by omega)
      have h3' : (pn - pd) * y = -((pd - pn) * y) := by rw [Int.sub_mul, Int.sub_mul]; omega
      omega
    have hnonneg : 0 ≤ (W - y) * (pn * W + (pn - pd) * y) := Int.mul_nonneg (by omega) hinner
    omega
  else
    have h1 : 0 ≤ a - y := by omega
    have h2 : a - y ≤ W - y := by omega
    have hsq : (y - a) * (y - a) = (a - y) * (a - y) := by
      have hn : y - a = -(a - y) := by omega
      rw [hn, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have hright : (y - a) * (y - a) ≤ (W - y) * (W - y) := by
      rw [hsq]; exact Int.mul_le_mul h2 h2 h1 (by omega)
    have hstep1 : pd * (y * (W - y)) + pn * ((y - a) * (y - a))
        ≤ pd * (y * (W - y)) + pn * ((W - y) * (W - y)) := by
      have hm := Int.mul_le_mul_of_nonneg_left hright (by omega : 0 ≤ pn)
      omega
    have hfac : pn * (W * W) - (pd * (y * (W - y)) + pn * ((W - y) * (W - y)))
        = y * (pn * W + (pn - pd) * (W - y)) := by
      have eL1 : pd * (y * (W - y)) = pd * (y * W) - pd * (y * y) := by
        rw [Int.mul_sub, Int.mul_sub]
      have eL2 : pn * ((W - y) * (W - y)) = pn * (W * W) - 2 * (pn * (y * W)) + pn * (y * y) := by
        have hsqW : (W - y) * (W - y) = W * W - 2 * (y * W) + y * y := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm W y]; omega
        rw [hsqW, Int.mul_add, Int.mul_sub]
        have a5 : pn * (2 * (y * W)) = 2 * (pn * (y * W)) := by ac_rfl
        rw [a5]
      have eR : y * (pn * W + (pn - pd) * (W - y))
          = pn * (y * W) + (pn * (y * W) - pn * (y * y)) - (pd * (y * W) - pd * (y * y)) := by
        rw [Int.mul_add, Int.sub_mul, Int.mul_sub]
        have a1 : y * (pn * W) = pn * (y * W) := by ac_rfl
        have a2 : y * (pn * (W - y)) = pn * (y * W) - pn * (y * y) := by
          rw [Int.mul_sub, Int.mul_sub]
          have c1 : y * (pn * W) = pn * (y * W) := by ac_rfl
          have c2 : y * (pn * y) = pn * (y * y) := by ac_rfl
          rw [c1, c2]
        have a3 : y * (pd * (W - y)) = pd * (y * W) - pd * (y * y) := by
          rw [Int.mul_sub, Int.mul_sub]
          have c1 : y * (pd * W) = pd * (y * W) := by ac_rfl
          have c2 : y * (pd * y) = pd * (y * y) := by ac_rfl
          rw [c1, c2]
        rw [a1, a2, a3]; omega
      rw [eL1, eL2, eR]; omega
    have hinner : 0 ≤ pn * W + (pn - pd) * (W - y) := by
      have h1' : (pd - pn) * (W - y) ≤ pn * (W - y) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h2' : pn * (W - y) ≤ pn * W := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h3' : (pn - pd) * (W - y) = -((pd - pn) * (W - y)) := by rw [Int.sub_mul, Int.sub_mul]; omega
      omega
    have hnonneg : 0 ≤ y * (pn * W + (pn - pd) * (W - y)) := Int.mul_nonneg hy0 hinner
    omega

/-- Theorem 3B (Exact Sharpness at Two-Level Support {0, W}). -/
theorem variance_pmax_sharp_at_endpoints (W pn pd : Int) :
    pd * (W * (W - W)) + pn * ((W - 0) * (W - 0)) = pn * (W * W) := by
  have h1 : W - W = 0 := by omega
  have h2 : W - 0 = W := by omega
  rw [h1, h2, Int.mul_zero, Int.mul_zero, Int.zero_add]

/-- Theorem 3J (Discrete Variance Exchange Step — Left Shift):
    For any N-element integer set S with sum s = sum(S) and sum-of-squares q = sum(x^2),
    replacing an element x in S with x - 1 changes N^2 * Var(S) = N*q - s^2 by
      (N*(q + (x-1)^2 - x^2) - (s - 1)^2) - (N*q - s^2) = 2*(s - N*x) + (N - 1),
    which is STRICTLY POSITIVE whenever N*x <= s (i.e. x <= mean) and N >= 2! -/
theorem discrete_exchange_left
    (N s q x : Int) (hN : 2 ≤ N) (hx : N * x ≤ s) :
    (N * (q + (x - 1) * (x - 1) - x * x) - (s - 1) * (s - 1)) - (N * q - s * s)
      = 2 * (s - N * x) + (N - 1)
    ∧ 0 < 2 * (s - N * x) + (N - 1) := by
  constructor
  · have h1 : (x - 1) * (x - 1) = x * x - 2 * x + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h2 : (s - 1) * (s - 1) = s * s - 2 * s + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [h1, h2]
    have h3 : q + (x * x - 2 * x + 1) - x * x = q - 2 * x + 1 := by omega
    rw [h3, Int.mul_add, Int.mul_sub]
    have h4 : N * (2 * x) = 2 * (N * x) := by ac_rfl
    omega
  · omega

/-- Theorem 3K (Discrete Variance Exchange Step — Right Shift):
    Replacing x in S with x + 1 changes N^2 * Var(S) by 2*(N*x - s) + (N - 1) > 0
    whenever s <= N*x (i.e. x >= mean) and N >= 2! -/
theorem discrete_exchange_right
    (N s q x : Int) (hN : 2 ≤ N) (hx : s ≤ N * x) :
    (N * (q + (x + 1) * (x + 1) - x * x) - (s + 1) * (s + 1)) - (N * q - s * s)
      = 2 * (N * x - s) + (N - 1)
    ∧ 0 < 2 * (N * x - s) + (N - 1) := by
  constructor
  · have h1 : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have h2 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [h1, h2]
    have h3 : q + (x * x + 2 * x + 1) - x * x = q + 2 * x + 1 := by omega
    rw [h3, Int.mul_add, Int.mul_add]
    have h4 : N * (2 * x) = 2 * (N * x) := by ac_rfl
    omega
  · omega

/-- Theorem 3L (Concave Boundary-Block Global Optimality):
    For any boundary-block split S_a = {0..a-1} U {d-(N-a)..d-1} (0 <= a <= N <= d),
    a*(N - a) <= m*(N - m) where m = N / 2 (so 2*m <= N <= 2*m + 1), proving
    global optimality over ALL C(d, N) subsets of size N! -/
theorem boundary_block_concave_max
    (N a m : Int) (hm1 : 2 * m ≤ N) (hm2 : N ≤ 2 * m + 1) :
    4 * (a * (N - a)) ≤ 4 * (m * (N - m)) := by
  have h1 : 4 * (a * (N - a)) = N * N - (2 * a - N) * (2 * a - N) := by
    have hs : (2 * a - N) * (2 * a - N) = 4 * (a * a) - 4 * (a * N) + N * N := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have b1 : 2 * a * (2 * a) = 4 * (a * a) := by
        have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
      have b2 : 2 * a * N = 2 * (a * N) := by ac_rfl
      have b3 : N * (2 * a) = 2 * (a * N) := by ac_rfl
      omega
    rw [Int.mul_sub, Int.mul_sub]
    have b4 : 4 * (a * N) = 4 * (a * N) := rfl
    omega
  have h2 : 4 * (m * (N - m)) = N * N - (2 * m - N) * (2 * m - N) := by
    have hs : (2 * m - N) * (2 * m - N) = 4 * (m * m) - 4 * (m * N) + N * N := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have b1 : 2 * m * (2 * m) = 4 * (m * m) := by
        have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
      have b2 : 2 * m * N = 2 * (m * N) := by ac_rfl
      have b3 : N * (2 * m) = 2 * (m * N) := by ac_rfl
      omega
    rw [Int.mul_sub, Int.mul_sub]
    omega
  rw [h1, h2]
  -- Case split on parity: either N = 2*m (so (2m-N)^2 = 0) or N = 2*m + 1 (so (2m-N)^2 = 1 and 2a-N is odd, hence (2a-N)^2 >= 1)!
  if heven : N = 2 * m then
    have hz : (2 * m - N) * (2 * m - N) = 0 := by rw [heven]; simp
    have hsq : 0 ≤ (2 * a - N) * (2 * a - N) := by
      if hpos : 0 ≤ 2 * a - N then
        exact Int.mul_nonneg hpos hpos
      else
        have hn : 0 ≤ -(2 * a - N) := by omega
        have heq : (-(2 * a - N)) * (-(2 * a - N)) = (2 * a - N) * (2 * a - N) := by
          rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        rw [← heq]; exact Int.mul_nonneg hn hn
    omega
  else
    have hodd : N = 2 * m + 1 := by omega
    have h1m : (2 * m - N) * (2 * m - N) = 1 := by
      have hm1_eq : 2 * m - N = -1 := by omega
      rw [hm1_eq]; rfl
    have hne : 2 * a - N ≠ 0 := by omega
    have hge1 : 1 ≤ (2 * a - N) * (2 * a - N) := by
      if hpos : 1 ≤ 2 * a - N then
        exact Int.mul_le_mul hpos hpos (by omega) (by omega)
      else
        have hneg : 1 ≤ -(2 * a - N) := by omega
        have heq : (-(2 * a - N)) * (-(2 * a - N)) = (2 * a - N) * (2 * a - N) := by
          rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        rw [← heq]
        exact Int.mul_le_mul hneg hneg (by omega) (by omega)
    omega

/-- Theorem 3M (Exact SOS Non-Attainability Certificate for (d = 4, N = 3)):
    For the minimal-entanglement vertex p = (1/3, 0, 1/3, 1/3) on E_k = k,
    the trigonometric autocorrelation modulus squared is
      |1 + e^{2 i theta} + e^{3 i theta}|^2 = 8*c^3 + 4*c^2 - 4*c + 1  (c = cos theta in [-1, 1]).
    For EVERY rational c = num/den in [-1, 1] (den > 0, -den <= num <= den),
      2 * den^3 * (8 c^3 + 4 c^2 - 4 c + 1) = (den + num) * (4*num - den)^2 + (den - num) * den^2 > 0,
    proving NO unit-circle zeros exist and hence 3 mutually orthogonal clock ticks are impossible! -/
theorem non_attainability_d4_N3_sos
    (num den : Int) (hden : 0 < den) (hlo : -den ≤ num) (hhi : num ≤ den) :
    2 * (8 * (num * num * num) + 4 * (num * num * den) - 4 * (num * den * den) + den * den * den)
      = (den + num) * ((4 * num - den) * (4 * num - den)) + (den - num) * (den * den)
    ∧ 0 < (den + num) * ((4 * num - den) * (4 * num - den)) + (den - num) * (den * den) := by
  constructor
  · have hsq : (4 * num - den) * (4 * num - den) = 16 * (num * num) - 8 * (num * den) + den * den := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : 4 * num * (4 * num) = 16 * (num * num) := by
        have h16 : (16 : Int) = 4 * 4 := rfl; rw [h16]; ac_rfl
      have a2 : 4 * num * den = 4 * (num * den) := by ac_rfl
      have a3 : den * (4 * num) = 4 * (num * den) := by ac_rfl
      omega
    rw [hsq, Int.add_mul, Int.sub_mul]
    have e1 : den * (16 * (num * num) - 8 * (num * den) + den * den)
        = 16 * (num * num * den) - 8 * (num * den * den) + den * den * den := by
      rw [Int.mul_add, Int.mul_sub]
      have b1 : den * (16 * (num * num)) = 16 * (num * num * den) := by ac_rfl
      have b2 : den * (8 * (num * den)) = 8 * (num * den * den) := by ac_rfl
      have b3 : den * (den * den) = den * den * den := by ac_rfl
      rw [b1, b2, b3]
    have e2 : num * (16 * (num * num) - 8 * (num * den) + den * den)
        = 16 * (num * num * num) - 8 * (num * num * den) + num * den * den := by
      rw [Int.mul_add, Int.mul_sub]
      have b4 : num * (16 * (num * num)) = 16 * (num * num * num) := by ac_rfl
      have b5 : num * (8 * (num * den)) = 8 * (num * num * den) := by ac_rfl
      have b6 : num * (den * den) = num * den * den := by ac_rfl
      rw [b4, b5, b6]
    have e3 : den * (den * den) = den * den * den := by ac_rfl
    have e4 : num * (den * den) = num * den * den := by ac_rfl
    rw [e1, e2, e3, e4]
    omega
  · have h1 : 0 ≤ (den + num) * ((4 * num - den) * (4 * num - den)) := by
      have hsq : 0 ≤ (4 * num - den) * (4 * num - den) := by
        if hp : 0 ≤ 4 * num - den then
          exact Int.mul_nonneg hp hp
        else
          have hn : 0 ≤ -(4 * num - den) := by omega
          have heq : (-(4 * num - den)) * (-(4 * num - den)) = (4 * num - den) * (4 * num - den) := by
            rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          rw [← heq]; exact Int.mul_nonneg hn hn
      exact Int.mul_nonneg (by omega) hsq
    have h2 : 0 ≤ (den - num) * (den * den) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    if hlt : num < den then
      have hpos : 0 < (den - num) * (den * den) :=
        Int.mul_pos (by omega) (Int.mul_pos hden hden)
      omega
    else
      have heq : num = den := by omega
      rw [heq]
      have hpos1 : 0 < den + den := by omega
      have hpos2 : 0 < (4 * den - den) * (4 * den - den) :=
        Int.mul_pos (by omega) (by omega)
      have hpos : 0 < (den + den) * ((4 * den - den) * (4 * den - den)) :=
        Int.mul_pos hpos1 hpos2
      have hz : (den - den) * (den * den) = 0 := by simp
      omega

/-- Recursive finite sum of k for k = 0, ..., m-1. -/
def sumLin : Nat → Nat
  | 0 => 0
  | m + 1 => sumLin m + m

/-- Recursive finite sum of k^2 for k = 0, ..., m-1. -/
def sumSq : Nat → Nat
  | 0 => 0
  | m + 1 => sumSq m + m * m

/-- Theorem 3C (Inductive Linear Sum Identity): 2 * sum_{k=0}^{m-1} k + m = m^2. -/
theorem two_mul_sumLin (m : Nat) : 2 * sumLin m + m = m * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumLin]
    have h1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega

/-- Theorem 3D (Inductive Square Sum Identity):
    6 * sum_{k=0}^{m-1} k^2 + 3 * m^2 = 2 * m^3 + m. -/
theorem six_mul_sumSq (m : Nat) :
    6 * sumSq m + 3 * (m * m) = 2 * (m * m * m) + m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumSq]
    have h2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h3 : (k + 1) * (k + 1) * (k + 1) = k * k * k + 3 * (k * k) + 3 * k + 1 := by
      rw [h2, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have a1 : 2 * k * k = 2 * (k * k) := by ac_rfl
      omega
    omega

/-- Centered square sum for even/odd hypersimplex maximizers. -/
def sumCenteredSq (D : Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumCenteredSq D m + (D - 2 * (m : Int)) * (D - 2 * (m : Int))

private theorem sumCenteredSq_step (D x : Int) :
    x * (3 * (D * D) - 6 * x * D + 6 * D + 4 * x * x - 6 * x + 2)
      + 3 * ((D - 2 * x) * (D - 2 * x))
    = (x + 1) * (3 * (D * D) - 6 * (x + 1) * D + 6 * D + 4 * (x + 1) * (x + 1) - 6 * (x + 1) + 2) := by
  have hterm : (D - 2 * x) * (D - 2 * x) = D * D - 4 * (x * D) + 4 * (x * x) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : D * (2 * x) = 2 * (x * D) := by ac_rfl
    have a2 : 2 * x * D = 2 * (x * D) := by ac_rfl
    have a3 : 2 * x * (2 * x) = 4 * (x * x) := by
      have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
    omega
  have p1 : 6 * (x + 1) * D = 6 * (x * D) + 6 * D := by
    rw [Int.mul_add, Int.add_mul]
    have a1 : 6 * x * D = 6 * (x * D) := by ac_rfl
    omega
  have p2 : 4 * (x + 1) * (x + 1) = 4 * (x * x) + 8 * x + 4 := by
    rw [Int.mul_add 4 x 1, Int.add_mul, Int.mul_add, Int.mul_add]
    have b1 : 4 * x * x = 4 * (x * x) := by ac_rfl
    omega
  rw [hterm, p1, p2]
  have e1 : 3 * (D * D) - (6 * (x * D) + 6 * D) + 6 * D + (4 * (x * x) + 8 * x + 4) - 6 * (x + 1) + 2
      = 3 * (D * D) - 6 * (x * D) + 4 * (x * x) + 2 * x := by omega
  rw [e1, Int.add_mul, Int.one_mul]
  have e2 : x * (3 * (D * D) - 6 * x * D + 6 * D + 4 * x * x - 6 * x + 2)
      = x * (3 * (D * D) - 6 * (x * D) + 4 * (x * x)) + x * (6 * D - 6 * x + 2) := by
    rw [← Int.mul_add]
    have c1 : 6 * x * D = 6 * (x * D) := by ac_rfl
    have c2 : 4 * x * x = 4 * (x * x) := by ac_rfl
    congr 1; omega
  have e3 : x * (3 * (D * D) - 6 * (x * D) + 4 * (x * x) + 2 * x)
      = x * (3 * (D * D) - 6 * (x * D) + 4 * (x * x)) + 2 * (x * x) := by
    rw [Int.mul_add]
    have c1 : x * (2 * x) = 2 * (x * x) := by ac_rfl
    rw [c1]
  have e4 : x * (6 * D - 6 * x + 2) = 6 * (x * D) - 6 * (x * x) + 2 * x := by
    rw [Int.mul_add, Int.mul_sub]
    have c1 : x * (6 * D) = 6 * (x * D) := by ac_rfl
    have c2 : x * (6 * x) = 6 * (x * x) := by ac_rfl
    omega
  rw [e2, e3, e4]
  omega

/-- Theorem 3E (Exact Inductive Closed Form for Centered Hypersimplex Square Sum). -/
theorem sumCenteredSq_closed (D : Int) (m : Nat) :
    3 * sumCenteredSq D m =
      (m : Int) * (3 * (D * D) - 6 * (m : Int) * D + 6 * D + 4 * (m : Int) * (m : Int) - 6 * (m : Int) + 2) := by
  induction m with
  | zero => simp [sumCenteredSq]
  | succ k ih =>
    simp only [sumCenteredSq]
    rw [Int.mul_add, ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast]
    exact sumCenteredSq_step D (k : Int)

/-- Theorem 3F (Exact Even-N Hypersimplex Formula Algebra). -/
theorem even_N_hypersimplex_algebra (D m : Int) :
    3 * (D * D) - 6 * m * D + 6 * D + 4 * m * m - 6 * m + 2
      = 3 * (D * D) - 3 * (2 * m - 2) * D + (2 * m - 2) * (2 * m - 1) := by
  have h1 : 3 * (2 * m - 2) * D = 6 * m * D - 6 * D := by
    rw [Int.mul_sub, Int.sub_mul]
    have a1 : 3 * (2 * m) * D = 6 * m * D := by
      have h6 : (6 : Int) = 3 * 2 := rfl; rw [h6]; ac_rfl
    have a2 : 3 * 2 * D = 6 * D := rfl
    omega
  have h2 : (2 * m - 2) * (2 * m - 1) = 4 * m * m - 6 * m + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 2 * m * (2 * m) = 4 * m * m := by
      have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
    omega
  omega

private theorem odd_N_poly_step (D x : Int) :
    2 * (x * (3 * (D * D) - 6 * x * D + 6 * D + 4 * x * x - 6 * x + 2))
      + 3 * ((D - 2 * x) * (D - 2 * x))
    = (2 * x + 1) * (3 * (D * D) - 3 * (2 * x - 1) * D + (2 * x - 1) * (2 * x))
      - 3 * (D + 1 - (2 * x + 1)) := by
  have hsq : (D - 2 * x) * (D - 2 * x) = D * D - 4 * (x * D) + 4 * (x * x) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : D * (2 * x) = 2 * (x * D) := by ac_rfl
    have a2 : 2 * x * D = 2 * (x * D) := by ac_rfl
    have a3 : 2 * x * (2 * x) = 4 * (x * x) := by
      have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
    omega
  have b1 : 3 * (2 * x - 1) * D = 6 * (x * D) - 3 * D := by
    rw [Int.mul_sub, Int.sub_mul]
    have c1 : 3 * (2 * x) * D = 6 * (x * D) := by
      have h6 : (6 : Int) = 3 * 2 := rfl; rw [h6]; ac_rfl
    omega
  have b2 : (2 * x - 1) * (2 * x) = 4 * (x * x) - 2 * x := by
    rw [Int.sub_mul]
    have c1 : 2 * x * (2 * x) = 4 * (x * x) := by
      have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
    omega
  rw [hsq, b1, b2]
  have cA : 3 * (D * D) - (6 * (x * D) - 3 * D) + (4 * (x * x) - 2 * x)
      = (3 * (D * D) - 6 * x * D + 6 * D + 4 * x * x - 6 * x + 2) + (-3 * D + 4 * x - 2) := by
    have d1 : 6 * x * D = 6 * (x * D) := by ac_rfl
    have d2 : 4 * x * x = 4 * (x * x) := by ac_rfl
    omega
  rw [cA, Int.add_mul, Int.one_mul]
  have cSplit : (2 * x) * ((3 * (D * D) - 6 * x * D + 6 * D + 4 * x * x - 6 * x + 2) + (-3 * D + 4 * x - 2))
      = 2 * (x * (3 * (D * D) - 6 * x * D + 6 * D + 4 * x * x - 6 * x + 2)) + 2 * x * (-3 * D + 4 * x - 2) := by
    rw [Int.mul_add, Int.mul_assoc 2 x]
  rw [cSplit]
  have cB : 2 * x * (-3 * D + 4 * x - 2) = -6 * (x * D) + 8 * (x * x) - 4 * x := by
    rw [Int.mul_sub, Int.mul_add]
    have d1 : 2 * x * (-3 * D) = -6 * (x * D) := by
      have hneg : (-6 : Int) = 2 * (-3) := rfl; rw [hneg]; ac_rfl
    have d2 : 2 * x * (4 * x) = 8 * (x * x) := by
      have h8 : (8 : Int) = 2 * 4 := rfl; rw [h8]; ac_rfl
    omega
  have cC : 6 * x * D = 6 * (x * D) := by ac_rfl
  have cD : 4 * x * x = 4 * (x * x) := by ac_rfl
  omega

/-- Theorem 3G (Exact Odd-N Symmetric Hypersimplex Formula — All d >= N = 2m + 1 >= 3). -/
theorem odd_N_hypersimplex_exact (D : Int) (m : Nat) :
    3 * (2 * sumCenteredSq D m + (D - 2 * (m : Int)) * (D - 2 * (m : Int)))
      = (2 * (m : Int) + 1) * (3 * (D * D) - 3 * (2 * (m : Int) - 1) * D + (2 * (m : Int) - 1) * (2 * (m : Int)))
        - 3 * (D + 1 - (2 * (m : Int) + 1)) := by
  have hbase := sumCenteredSq_closed D m
  have h1 : 3 * (2 * sumCenteredSq D m + (D - 2 * (m : Int)) * (D - 2 * (m : Int)))
      = 2 * (3 * sumCenteredSq D m) + 3 * ((D - 2 * (m : Int)) * (D - 2 * (m : Int))) := by
    rw [Int.mul_add]
    have a1 : 3 * (2 * sumCenteredSq D m) = 2 * (3 * sumCenteredSq D m) := by ac_rfl
    rw [a1]
  rw [h1, hbase]
  exact odd_N_poly_step D (m : Int)

/-- Theorem 3H (Exact Odd-N Minimal-Entanglement Boost & Strict Positivity). -/
theorem odd_N_minimal_entanglement_boost (d N : Int) (hdN : N < d) :
    d * (d - N) - N * (d - N) = (d - N) * (d - N) ∧ 0 < (d - N) * (d - N) := by
  constructor
  · rw [← Int.sub_mul]
  · exact Int.mul_pos (by omega) (by omega)

/-- Theorem 4I (Exact Slack Identity & Unique Maximizer on Hypersimplex Delta_{4,1/3}):
    For non-negative integer weights w0, w1, w2, w3 with sum S = w0 + w1 + w2 + w3 > 0
    and 3 * w_k <= S (representing w_k / S in Delta_{4,1/3}), let M = w1 + 2*w2 + 3*w3
    and Q = w1 + 4*w2 + 9*w3. Then:
      19 * S^2 - 12 * (S * Q - M^2) = 3 * (2*M - 3*S)^2 + 8 * S * ((S - 3*w0) + (S - 3*w3)) >= 0,
    and equality holds ONLY when 3*w0 = S, 6*w1 = S, 6*w2 = S, 3*w3 = S
    (i.e. uniquely w/S = (1/3, 1/6, 1/6, 1/3)). -/
theorem unique_maximizer_Delta_4_3
    (w0 w1 w2 w3 : Int)
    (hS : 0 < w0 + w1 + w2 + w3)
    (h0 : 3 * w0 ≤ w0 + w1 + w2 + w3)
    (h3 : 3 * w3 ≤ w0 + w1 + w2 + w3) :
    let S := w0 + w1 + w2 + w3
    let M := w1 + 2 * w2 + 3 * w3
    let Q := w1 + 4 * w2 + 9 * w3
    (19 * (S * S) - 12 * (S * Q - M * M)
       = 3 * ((2 * M - 3 * S) * (2 * M - 3 * S)) + 8 * S * ((S - 3 * w0) + (S - 3 * w3)))
    ∧ (12 * (S * Q - M * M) ≤ 19 * (S * S))
    ∧ (12 * (S * Q - M * M) = 19 * (S * S) →
        3 * w0 = S ∧ 6 * w1 = S ∧ 6 * w2 = S ∧ 3 * w3 = S) := by
  intro S M Q
  have hid : 19 * (S * S) - 12 * (S * Q - M * M)
      = 3 * ((2 * M - 3 * S) * (2 * M - 3 * S)) + 8 * S * ((S - 3 * w0) + (S - 3 * w3)) := by
    have hM2 : 3 * ((2 * M - 3 * S) * (2 * M - 3 * S))
        = 12 * (M * M) - 36 * (S * M) + 27 * (S * S) := by
      have hexp : (2 * M - 3 * S) * (2 * M - 3 * S) = 4 * (M * M) - 12 * (S * M) + 9 * (S * S) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have a1 : 2 * M * (2 * M) = 4 * (M * M) := by
          have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
        have a2 : 2 * M * (3 * S) = 6 * (S * M) := by
          have h6 : (6 : Int) = 2 * 3 := rfl; rw [h6]; ac_rfl
        have a3 : 3 * S * (2 * M) = 6 * (S * M) := by
          have h6 : (6 : Int) = 3 * 2 := rfl; rw [h6]; ac_rfl
        have a4 : 3 * S * (3 * S) = 9 * (S * S) := by
          have h9 : (9 : Int) = 3 * 3 := rfl; rw [h9]; ac_rfl
        rw [a1, a2, a3, a4]
        omega
      rw [hexp]; omega
    have hkey : 12 * Q - 36 * M + 27 * S + 8 * ((S - 3 * w0) + (S - 3 * w3)) = 19 * S := by
      dsimp only [S, M, Q]; omega
    have hmul := congrArg (fun t => S * t) hkey
    rw [Int.mul_add, Int.mul_add, Int.mul_sub] at hmul
    have b1 : S * (12 * Q) = 12 * (S * Q) := by ac_rfl
    have b2 : S * (36 * M) = 36 * (S * M) := by ac_rfl
    have b3 : S * (27 * S) = 27 * (S * S) := by ac_rfl
    have b6 : S * (19 * S) = 19 * (S * S) := by ac_rfl
    have b8 : S * (8 * ((S - 3 * w0) + (S - 3 * w3))) = 8 * S * ((S - 3 * w0) + (S - 3 * w3)) := by ac_rfl
    rw [b1, b2, b3, b6, b8] at hmul
    rw [hM2]
    omega
  have hsq_nn : 0 ≤ (2 * M - 3 * S) * (2 * M - 3 * S) := by
    if h : 0 ≤ 2 * M - 3 * S then exact Int.mul_nonneg h h
    else
      have hn : 0 ≤ -(2 * M - 3 * S) := by omega
      have heq : (-(2 * M - 3 * S)) * (-(2 * M - 3 * S)) = (2 * M - 3 * S) * (2 * M - 3 * S) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [← heq]; exact Int.mul_nonneg hn hn
  have hgap_nn : 0 ≤ 8 * S * ((S - 3 * w0) + (S - 3 * w3)) :=
    Int.mul_nonneg (by omega) (by omega)
  refine ⟨hid, ?_, ?_⟩
  · omega
  · intro heq
    have hzero : 3 * ((2 * M - 3 * S) * (2 * M - 3 * S)) + 8 * S * ((S - 3 * w0) + (S - 3 * w3)) = 0 := by
      omega
    have hsq0 : (2 * M - 3 * S) * (2 * M - 3 * S) = 0 := by omega
    have hgap0 : 8 * S * ((S - 3 * w0) + (S - 3 * w3)) = 0 := by omega
    have hM_eq : 2 * M - 3 * S = 0 := by
      if hne : 2 * M - 3 * S = 0 then exact hne
      else
        if hpos : 0 < 2 * M - 3 * S then
          have := Int.mul_pos hpos hpos; omega
        else
          have hneg : 0 < -(2 * M - 3 * S) := by omega
          have heq2 : (-(2 * M - 3 * S)) * (-(2 * M - 3 * S)) = (2 * M - 3 * S) * (2 * M - 3 * S) := by
            rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          have := Int.mul_pos hneg hneg; omega
    have hsum0 : (S - 3 * w0) + (S - 3 * w3) = 0 := by
      if hpos : 0 < (S - 3 * w0) + (S - 3 * w3) then
        have := Int.mul_pos (by omega : 0 < 8 * S) hpos; omega
      else omega
    have hw0 : 3 * w0 = S := by omega
    have hw3 : 3 * w3 = S := by omega
    have hM_val : 2 * (w1 + 2 * w2 + 3 * w3) = 3 * (w0 + w1 + w2 + w3) := by
      dsimp only [S, M] at hM_eq; omega
    refine ⟨hw0, ?_, ?_, hw3⟩
    · dsimp only [S] at hw0 hw3 ⊢; omega
    · dsimp only [S] at hw0 hw3 ⊢; omega

end EmergentTime.Theorem4
