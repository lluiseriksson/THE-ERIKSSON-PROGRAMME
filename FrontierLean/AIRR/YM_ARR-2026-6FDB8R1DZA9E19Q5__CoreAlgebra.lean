/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6FDB8R1DZA9E19Q5/
  Paper: Graph Cohomology of First-Order Trotter Error Interference: Exact Linear-Gauge Obstructions, Minimax Cycle-Packing Constants, and Non-Perturbative Boundary-Dressed Upgrades
  Source: papers/2026/12/6F/ARR-2026-6FDB8R1DZA9E19Q5/src/lean/TrotterCohomology/CoreAlgebra.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  TrotterCohomology.CoreAlgebra
  Pure-Init Lean 4.36.0 machine-checked discrete, combinatorial, and integer-shadow
  foundations for:
    "Graph Cohomology of First-Order Trotter Error Interference"

  Axiom policy: strictly within {propext, Quot.sound}; complete constructive proofs only.
-/

namespace TrotterCohomology

/-! ### 1. Finite-Sum Helpers & Constructive Integer Primitives -/

/-- Finite integer sum over `k = 0, ..., n - 1`. -/
def finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_zero (f : Nat → Int) : finSum 0 f = 0 := rfl

theorem finSum_succ (n : Nat) (f : Nat → Int) :
    finSum (n + 1) f = finSum n f + f n := rfl

theorem finSum_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ k, k < n → f k = g k) : finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun k => f k + g k) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum_succ, ih]
    omega

theorem finSum_sub (n : Nat) (f g : Nat → Int) :
    finSum n (fun k => f k - g k) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum_succ, ih]
    omega

theorem finSum_const (n : Nat) (c : Int) :
    finSum n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    rw [finSum_succ, ih]
    have h : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
    rw [h, Int.add_mul, Int.one_mul]

theorem finSum_scale (n : Nat) (a : Int) (f : Nat → Int) :
    finSum n (fun k => a * f k) = a * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    rw [finSum_succ, ih, finSum_succ, Int.mul_add]

theorem finSum_telescope (n : Nat) (g : Nat → Int) :
    finSum n (fun k => g (k + 1) - g k) = g n - g 0 := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum_succ, ih]
    omega

theorem finSum_mono (n : Nat) (f g : Nat → Int)
    (h : ∀ k, k < n → f k ≤ g k) : finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    rw [finSum_succ, finSum_succ]
    exact Int.add_le_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

/-! ### 2. Universal Z_2 Odd-Cycle Cohomological Obstruction (Theorem 1.2(b)) -/

/-- Any signed-unit cochain in {1, -1} on a cycle of length `n` has sum congruent to `n` mod 2. -/
theorem sign_sum_parity (n : Nat) (s : Nat → Int)
    (hs : ∀ k, k < n → s k = 1 ∨ s k = -1) :
    finSum n s % 2 = (n : Int) % 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ]
    have hk := hs k (Nat.lt_succ_self k)
    have ih' := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    cases hk with
    | inl h1 => rw [h1]; omega
    | inr hm1 => rw [hm1]; omega

/-- Universal Z_2 obstruction: on any odd cycle C_{2q+1}, NO acyclic ordering can
    balance the edge orientations (every {1, -1}-sum over 2q+1 edges is nonzero). -/
theorem odd_cycle_obstruction (q : Nat) (s : Nat → Int)
    (hs : ∀ k, k < 2 * q + 1 → s k = 1 ∨ s k = -1) :
    finSum (2 * q + 1) s ≠ 0 := by
  have hp := sign_sum_parity (2 * q + 1) s hs
  omega

/-- Balanced cycle coboundary identity: summing `c(k+1) - c(k)` around a closed
    cycle `c(n) = c(0)` always gives zero. -/
theorem cycle_coboundary_zero (n : Nat) (c : Nat → Int) (hclose : c n = c 0) :
    finSum n (fun k => c (k + 1) - c k) = 0 := by
  rw [finSum_telescope, hclose]
  omega

/-! ### 3. Universal Exact l_1 Primal-Dual Circulation on K_L (Theorem 1.3(a)) -/

/-- Exact integer Toeplitz dual circulation f* on K_L (1-based indices `a, b`),
    split at p = L / 2: +1 inside each half, Toeplitz step across the cut. -/
def dualFlowKL (L a b : Nat) : Int :=
  if b ≤ L / 2 ∨ L / 2 < a then
    1
  else if L % 2 = 0 then
    if b - L / 2 < a then 1 else if a < b - L / 2 then -1 else 0
  else
    if b - L / 2 ≤ a then 1 else -1

/-- Capacity feasibility: every edge flow lies in {-1, 0, +1}, so |f*(a,b)| <= 1. -/
theorem dualFlowKL_bounded (L a b : Nat) :
    -1 ≤ dualFlowKL L a b ∧ dualFlowKL L a b ≤ 1 := by
  unfold dualFlowKL
  by_cases h1 : b ≤ L / 2 ∨ L / 2 < a
  · simp only [h1, ↓reduceIte]; exact ⟨by omega, by omega⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : L % 2 = 0
    · simp only [h2, ↓reduceIte]
      by_cases h3 : b - L / 2 < a
      · simp only [h3, ↓reduceIte]; exact ⟨by omega, by omega⟩
      · simp only [h3, ↓reduceIte]
        by_cases h4 : a < b - L / 2
        · simp only [h4, ↓reduceIte]; exact ⟨by omega, by omega⟩
        · simp only [h4, ↓reduceIte]; exact ⟨by omega, by omega⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : b - L / 2 ≤ a
      · simp only [h3, ↓reduceIte]; exact ⟨by omega, by omega⟩
      · simp only [h3, ↓reduceIte]; exact ⟨by omega, by omega⟩

/-- Row sum of the even-L Toeplitz cross-cut matrix F_{a, b'} = sgn(a - b') for
    1 <= a <= m equals 2a - m - 1, cancelling the internal outflow m + 1 - 2a. -/
theorem even_toeplitz_row_sum (m a : Nat) (ha1 : 1 ≤ a) (ham : a ≤ m) :
    finSum m (fun j => if j + 1 < a then (1 : Int) else if a < j + 1 then (-1 : Int) else 0)
    = 2 * (a : Int) - (m : Int) - 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    rw [finSum_succ]
    by_cases hlt : a ≤ k
    · have ih' := ih hlt
      have hcmp1 : ¬(k + 1 < a) := by omega
      have hcmp2 : a < k + 1 := by omega
      simp only [hcmp1, hcmp2, ↓reduceIte]
      omega
    · have heq : a = k + 1 := by omega
      subst heq
      have hsub :
          finSum k (fun j => if j + 1 < k + 1 then (1 : Int) else if k + 1 < j + 1 then (-1 : Int) else 0)
        = finSum k (fun _ => (1 : Int)) := by
        apply finSum_congr
        intro j hj
        have hja : j + 1 < k + 1 := by omega
        simp only [hja, ↓reduceIte]
      rw [hsub, finSum_const]
      have h1 : ¬(k + 1 < k + 1) := by omega
      simp only [h1, ↓reduceIte]
      omega

/-- Column sum of the even-L Toeplitz cross-cut matrix F_{a, b'} = sgn(a - b') for
    1 <= b' <= m equals m + 1 - 2b', cancelling the internal outflow of B. -/
theorem even_toeplitz_col_sum (m bp : Nat) (hb1 : 1 ≤ bp) (hbm : bp ≤ m) :
    finSum m (fun i => if bp < i + 1 then (1 : Int) else if i + 1 < bp then (-1 : Int) else 0)
    = (m : Int) + 1 - 2 * (bp : Int) := by
  have hmul :
      finSum m (fun i => if bp < i + 1 then (1 : Int) else if i + 1 < bp then (-1 : Int) else 0)
    = finSum m (fun i => (-1 : Int) * (if i + 1 < bp then (1 : Int) else if bp < i + 1 then (-1 : Int) else 0)) := by
    apply finSum_congr
    intro i _
    by_cases h1 : i + 1 < bp
    · have h2 : ¬(bp < i + 1) := by omega
      simp only [h1, h2, ↓reduceIte]; omega
    · by_cases h2 : bp < i + 1
      · simp only [h1, h2, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]; omega
  rw [hmul, finSum_scale, even_toeplitz_row_sum m bp hb1 hbm]
  omega

/-- Row sum of the odd-L Toeplitz cross-cut matrix F_{a, b'} = (+1 if b' <= a else -1)
    for 1 <= a <= m over b' = 1..m+1 equals 2a - m - 1. -/
theorem odd_toeplitz_row_sum (m a : Nat) (ha1 : 1 ≤ a) (ham : a ≤ m) :
    finSum (m + 1) (fun j => if j + 1 ≤ a then (1 : Int) else (-1 : Int))
    = 2 * (a : Int) - (m : Int) - 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    rw [finSum_succ]
    by_cases hlt : a ≤ k
    · have ih' := ih hlt
      have hgt : ¬(k + 1 + 1 ≤ a) := by omega
      simp only [hgt, ↓reduceIte]
      omega
    · have heq : a = k + 1 := by omega
      subst heq
      have hgt : ¬(k + 1 + 1 ≤ k + 1) := by omega
      simp only [hgt, ↓reduceIte]
      have hall : finSum (k + 1) (fun j => if j + 1 ≤ k + 1 then (1 : Int) else (-1 : Int))
                = finSum (k + 1) (fun _ => (1 : Int)) := by
        apply finSum_congr
        intro j hj
        have hjle : j + 1 ≤ k + 1 := by omega
        simp only [hjle, ↓reduceIte]
      rw [hall, finSum_const]
      omega

/-- Column sum of the odd-L Toeplitz cross-cut matrix over a = 1..m equals m + 2 - 2b'. -/
theorem odd_toeplitz_col_sum (m bp : Nat) (hb1 : 1 ≤ bp) (hbm : bp ≤ m + 1) :
    finSum m (fun i => if bp ≤ i + 1 then (1 : Int) else (-1 : Int))
    = (m : Int) + 2 - 2 * (bp : Int) := by
  induction m with
  | zero =>
    have hbp : bp = 1 := by omega
    subst hbp
    rfl
  | succ k ih =>
    rw [finSum_succ]
    by_cases hlt : bp ≤ k + 1
    · have ih' := ih hlt
      simp only [hlt, ↓reduceIte]
      omega
    · have heq : bp = k + 2 := by omega
      subst heq
      have hno : ¬(k + 2 ≤ k + 1) := by omega
      simp only [hno, ↓reduceIte]
      have hall : finSum k (fun i => if k + 2 ≤ i + 1 then (1 : Int) else (-1 : Int))
                = finSum k (fun _ => (-1 : Int)) := by
        apply finSum_congr
        intro i hi
        have hno2 : ¬(k + 2 ≤ i + 1) := by omega
        simp only [hno2, ↓reduceIte]
      rw [hall, finSum_const]
      omega

/-- Exact zero total cross-cut sum for both even and odd Toeplitz matrices:
    sum_{a=1}^m (2a - m - 1) = 0 for all m. -/
theorem toeplitz_total_crosscut_zero (m : Nat) :
    finSum m (fun i => 2 * ((i + 1 : Nat) : Int) - (m : Int) - 1) = 0 := by
  have hlin : finSum m (fun i => ((i + 1 : Nat) : Int)) * 2 = (m : Int) * ((m : Int) + 1) := by
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [finSum_succ, Int.add_mul, ih]
      have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
      rw [hk, Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
      omega
  have hrew :
      finSum m (fun i => 2 * ((i + 1 : Nat) : Int) - (m : Int) - 1)
    = finSum m (fun i => 2 * ((i + 1 : Nat) : Int) - ((m : Int) + 1)) := by
    apply finSum_congr; intro i _; omega
  rw [hrew, finSum_sub, finSum_scale, finSum_const]
  have hcomm : 2 * finSum m (fun i => ((i + 1 : Nat) : Int))
             = finSum m (fun i => ((i + 1 : Nat) : Int)) * 2 := Int.mul_comm _ _
  rw [hcomm, hlin]
  omega

/-- Exact closed-form count of surviving internal edges in the balanced bipartition of K_L:
    C(floor(L/2), 2) + C(ceil(L/2), 2) = floor((L - 1)^2 / 4) for every L >= 1. -/
theorem kl_bipartite_edge_count (L : Nat) (hL : 1 ≤ L) :
    (L / 2) * (L / 2 - 1) / 2 + ((L + 1) / 2) * ((L + 1) / 2 - 1) / 2
    = (L - 1) * (L - 1) / 4 := by
  have hev_prod : ∀ r : Nat, (r + 1) * r % 2 = 0 := by
    intro r
    induction r with
    | zero => rfl
    | succ k ih =>
      have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      omega
  by_cases hpar : L % 2 = 0
  · generalize hm : L / 2 = m
    have hL2 : L = 2 * m := by omega
    subst hL2
    have hq : (2 * m + 1) / 2 = m := by omega
    rw [hq]
    have h1 : m * (m - 1) / 2 + m * (m - 1) / 2 = m * (m - 1) := by
      cases m with
      | zero => rfl
      | succ r =>
        have hpr := hev_prod r
        have hs : r + 1 - 1 = r := by omega
        rw [hs]; omega
    rw [h1]
    cases m with
    | zero => omega
    | succ r =>
      have hsub : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      have hsub2 : r + 1 - 1 = r := by omega
      rw [hsub, hsub2]
      have ha : (2 * r + 1) * (2 * r + 1) = 4 * (r * r) + 4 * r + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hc : 2 * r * (2 * r) = 4 * (r * r) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm r 2 r, ← Nat.mul_assoc]
        rw [hc]; omega
      have hb : 4 * ((r + 1) * r) = 4 * (r * r) + 4 * r := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
  · generalize hm : L / 2 = m
    have hL2 : L = 2 * m + 1 := by omega
    subst hL2
    have hq : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hq]
    have hsub1 : 2 * m + 1 - 1 = 2 * m := by omega
    have hsub2 : m + 1 - 1 = m := by omega
    rw [hsub1, hsub2]
    have hdiv : (2 * m) * (2 * m) / 4 = m * m := by
      have hmul : (2 * m) * (2 * m) = 4 * (m * m) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc]
      rw [hmul, Nat.mul_div_right _ (by decide : 0 < 4)]
    rw [hdiv]
    cases m with
    | zero => rfl
    | succ r =>
      have hev1 := hev_prod r
      have hev2 := hev_prod (r + 1)
      have hadd : (r + 1) * r + (r + 1 + 1) * (r + 1) = 2 * ((r + 1) * (r + 1)) := by
        rw [Nat.add_mul (r + 1) 1 (r + 1), Nat.one_mul, Nat.mul_add (r + 1) r 1, Nat.mul_one]
        have h1 : (r + 1) * (r + 1) = (r + 1) * r + (r + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        omega
      have hr1 : r + 1 - 1 = r := by omega
      rw [hr1]
      omega

/-! ### 4. Weighted K_3 Exact Lower Bound (Theorem 1.3(a) Corollary) -/

/-- For any integer-scaled gauge (c1, c2, c3) and weights w12, w23, w13 >= wmin >= 0,
    the weighted K_3 l_1 drift (scaled by 2) is at least wmin. -/
theorem weighted_k3_lower_bound (w12 w23 w13 wmin c1 c2 c3 : Int)
    (h12 : wmin ≤ w12) (h23 : wmin ≤ w23) (h13 : wmin ≤ w13) (hw : 0 ≤ wmin) :
    wmin ≤ w12 * Int.natAbs (1 - (c2 - c1))
         + w23 * Int.natAbs (1 - (c3 - c2))
         + w13 * Int.natAbs (1 - (c3 - c1)) := by
  have ha : (1 : Int) ≤ Int.natAbs (1 - (c2 - c1))
                      + Int.natAbs (1 - (c3 - c2))
                      + Int.natAbs (1 - (c3 - c1)) := by omega
  have hb1 : wmin * Int.natAbs (1 - (c2 - c1)) ≤ w12 * Int.natAbs (1 - (c2 - c1)) :=
    Int.mul_le_mul_of_nonneg_right h12 (Int.natCast_nonneg _)
  have hb2 : wmin * Int.natAbs (1 - (c3 - c2)) ≤ w23 * Int.natAbs (1 - (c3 - c2)) :=
    Int.mul_le_mul_of_nonneg_right h23 (Int.natCast_nonneg _)
  have hb3 : wmin * Int.natAbs (1 - (c3 - c1)) ≤ w13 * Int.natAbs (1 - (c3 - c1)) :=
    Int.mul_le_mul_of_nonneg_right h13 (Int.natCast_nonneg _)
  have hsum : wmin * (Int.natAbs (1 - (c2 - c1)) + Int.natAbs (1 - (c3 - c2)) + Int.natAbs (1 - (c3 - c1)))
            ≤ w12 * Int.natAbs (1 - (c2 - c1)) + w23 * Int.natAbs (1 - (c3 - c2)) + w13 * Int.natAbs (1 - (c3 - c1)) := by
    rw [Int.mul_add, Int.mul_add]
    exact Int.add_le_add (Int.add_le_add hb1 hb2) hb3
  have hlow : wmin * 1 ≤ wmin * (Int.natAbs (1 - (c2 - c1)) + Int.natAbs (1 - (c3 - c2)) + Int.natAbs (1 - (c3 - c1))) :=
    Int.mul_le_mul_of_nonneg_left ha hw
  rw [Int.mul_one] at hlow
  exact Int.le_trans hlow hsum

/-! ### 5. Universal l_inf Cycle-Imbalance Lower Bound on K_L (Theorem 1.3(b)) -/

/-- Cleared-denominator (scaled by 2) Hamiltonian-cycle lower bound on K_L:
    if 1 - (c(k+1) - c(k)) <= M for 0 <= k < L-1 and (c(L-1) - c(0)) - 1 <= M,
    then L * M >= L - 2 (hence mu = M/2 >= (L-2)/(2L)). -/
theorem kl_linf_hamiltonian_lower (L : Nat) (hL : 2 ≤ L) (c : Nat → Int) (M : Int)
    (hstep : ∀ k, k < L - 1 → 1 - (c (k + 1) - c k) ≤ M)
    (hlong : (c (L - 1) - c 0) - 1 ≤ M) :
    (L : Int) - 2 ≤ (L : Int) * M := by
  have hsum_le : finSum (L - 1) (fun k => 1 - (c (k + 1) - c k)) ≤ finSum (L - 1) (fun _ => M) :=
    finSum_mono (L - 1) _ _ hstep
  rw [finSum_sub, finSum_const, finSum_telescope, finSum_const] at hsum_le
  have htot : ((L - 1 : Nat) : Int) * 1 - (c (L - 1) - c 0) + ((c (L - 1) - c 0) - 1)
            ≤ ((L - 1 : Nat) : Int) * M + M :=
    Int.add_le_add hsum_le hlong
  have hcast : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
  rw [hcast, Int.mul_one, Int.sub_mul, Int.one_mul] at htot
  omega

/-- Cleared-denominator (scaled by 2L) primal attainment of Phi_inf*(K_L) = (L-2)/(2L)
    by c_k = 2*k: for all 0 <= j < k < L, |L - 2*(k - j)| <= L - 2. -/
theorem kl_linf_primal_attainment (L j k : Nat) (hjk : j < k) (hkL : k < L) :
    -((L : Int) - 2) ≤ (L : Int) - 2 * ((k : Int) - (j : Int)) ∧
    (L : Int) - 2 * ((k : Int) - (j : Int)) ≤ (L : Int) - 2 := by
  constructor <;> omega

/-! ### 6. Universal l_2 Hodge Closed Form on K_L (Theorem 1.3(c)) -/

/-- Exact integer identity: 2 * sum_{d=0}^{n-1} d = (n - 1) * n. -/
theorem sum_lin_closed (n : Nat) :
    2 * finSum n (fun d => (d : Int)) = ((n : Int) - 1) * (n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, Int.mul_add, ih]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
    rw [hk]
    have hsub : (k : Int) + 1 - 1 = (k : Int) := by omega
    rw [hsub, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_one]
    omega

/-- Exact integer identity: 6 * sum_{d=0}^{n-1} d^2 = (n - 1) * n * (2n - 1). -/
theorem sum_sq_closed (n : Nat) :
    6 * finSum n (fun d => (d : Int) * (d : Int))
    = ((n : Int) - 1) * (n : Int) * (2 * (n : Int) - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, Int.mul_add, ih]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
    rw [hk]
    have hsub : (k : Int) + 1 - 1 = (k : Int) := by omega
    rw [hsub]
    have h2k : 2 * ((k : Int) + 1) - 1 = 2 * (k : Int) + 1 := by omega
    rw [h2k]
    have hkk : (k : Int) * (k : Int) * (2 * (k : Int)) = 2 * ((k : Int) * (k : Int) * (k : Int)) := by
      rw [Int.mul_left_comm ((k : Int) * (k : Int)) 2 (k : Int)]
    have hk2 : (k : Int) * (2 * (k : Int)) = 2 * ((k : Int) * (k : Int)) := by
      rw [Int.mul_left_comm (k : Int) 2 (k : Int)]
    have hL :
        ((k : Int) - 1) * (k : Int) * (2 * (k : Int) - 1) + 6 * ((k : Int) * (k : Int))
      = 2 * ((k : Int) * (k : Int) * (k : Int)) + 3 * ((k : Int) * (k : Int)) + (k : Int) := by
      rw [Int.sub_mul, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one, hkk, hk2]
      omega
    have hR :
        (k : Int) * ((k : Int) + 1) * (2 * (k : Int) + 1)
      = 2 * ((k : Int) * (k : Int) * (k : Int)) + 3 * ((k : Int) * (k : Int)) + (k : Int) := by
      have hfac : (k : Int) * ((k : Int) + 1) = (k : Int) * (k : Int) + (k : Int) := by
        rw [Int.mul_add, Int.mul_one]
      rw [hfac, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one, hkk, hk2]
      omega
    rw [hL, hR]

/-- Exact integer identity: 4 * sum_{d=0}^{n-1} d^3 = ((n - 1) * n)^2. -/
theorem sum_cube_closed (n : Nat) :
    4 * finSum n (fun d => (d : Int) * (d : Int) * (d : Int))
    = ((n : Int) - 1) * (n : Int) * (((n : Int) - 1) * (n : Int)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, Int.mul_add, ih]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
    rw [hk]
    have hsub : (k : Int) + 1 - 1 = (k : Int) := by omega
    rw [hsub]
    have h1 : ((k : Int) - 1) * (k : Int) = (k : Int) * (k : Int) - (k : Int) := by
      rw [Int.sub_mul, Int.one_mul]
    have h2 : (k : Int) * ((k : Int) + 1) = (k : Int) * (k : Int) + (k : Int) := by
      rw [Int.mul_add, Int.mul_one]
    rw [h1, h2]
    have hc : (k : Int) * ((k : Int) * (k : Int)) = (k : Int) * (k : Int) * (k : Int) := by
      rw [Int.mul_assoc]
    have hsq1 :
        ((k : Int) * (k : Int) - (k : Int)) * ((k : Int) * (k : Int) - (k : Int))
      = ((k : Int) * (k : Int)) * ((k : Int) * (k : Int)) - 2 * ((k : Int) * (k : Int) * (k : Int)) + (k : Int) * (k : Int) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, hc]; omega
    have hsq2 :
        ((k : Int) * (k : Int) + (k : Int)) * ((k : Int) * (k : Int) + (k : Int))
      = ((k : Int) * (k : Int)) * ((k : Int) * (k : Int)) + 2 * ((k : Int) * (k : Int) * (k : Int)) + (k : Int) * (k : Int) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, hc]; omega
    rw [hsq1, hsq2]; omega

/-- Helper polynomial identity for the Hodge l_2^2 sum on K_L. -/
theorem hodge_summand_expand (n x : Int) :
    (n - x) * (n - 2 * x) * (n - 2 * x)
    = n * n * n - 5 * (n * n) * x + 8 * n * (x * x) - 4 * (x * x * x) := by
  have hsq : (n - 2 * x) * (n - 2 * x) = n * n - 4 * (n * x) + 4 * (x * x) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : n * (2 * x) = 2 * (n * x) := by rw [Int.mul_left_comm]
    have hb : 2 * x * n = 2 * (n * x) := by rw [Int.mul_assoc, Int.mul_comm x n]
    have hc : 2 * x * (2 * x) = 4 * (x * x) := by
      rw [Int.mul_assoc, Int.mul_left_comm x 2 x, ← Int.mul_assoc]; rfl
    rw [ha, hb, hc]; omega
  rw [Int.mul_assoc, hsq, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
  have h1 : n * (4 * (n * x)) = 4 * (n * n) * x := by
    rw [Int.mul_left_comm n 4 (n * x), ← Int.mul_assoc n n x, ← Int.mul_assoc 4 (n * n) x]
  have h2 : n * (4 * (x * x)) = 4 * n * (x * x) := by
    rw [Int.mul_left_comm, ← Int.mul_assoc]
  have h3 : x * (n * n) = (n * n) * x := by rw [Int.mul_comm]
  have h4 : x * (4 * (n * x)) = 4 * n * (x * x) := by
    rw [Int.mul_left_comm x 4 (n * x), Int.mul_left_comm x n x, ← Int.mul_assoc 4 n (x * x)]
  have h5 : x * (4 * (x * x)) = 4 * (x * x * x) := by
    rw [Int.mul_left_comm, ← Int.mul_assoc x x x]
  have h6 : n * (n * n) = n * n * n := by rw [← Int.mul_assoc]
  have h7 : 5 * (n * n) * x = 5 * ((n * n) * x) := by rw [Int.mul_assoc]
  have h8 : 4 * (n * n) * x = 4 * ((n * n) * x) := by rw [Int.mul_assoc]
  have h9 : 4 * n * (x * x) = 4 * (n * (x * x)) := by rw [Int.mul_assoc]
  have h10 : 8 * n * (x * x) = 8 * (n * (x * x)) := by rw [Int.mul_assoc]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; omega

/-- Exact cleared-denominator Hodge l_2^2 norm on K_L:
    Phi_2*(K_L)^2 = (L-1)(L-2)/24 cleared by 24 L^2 / 4 = 6 L^2 gives
    6 * sum_{d=0}^{L-1} (L - d)*(L - 2d)^2 - 6*L^3 = L^2*(L - 1)*(L - 2). -/
theorem kl_hodge_l2_closed (L : Nat) :
    6 * finSum L (fun d => ((L : Int) - (d : Int)) * ((L : Int) - 2 * (d : Int)) * ((L : Int) - 2 * (d : Int)))
    - 6 * ((L : Int) * (L : Int) * (L : Int))
    = (L : Int) * (L : Int) * ((L : Int) - 1) * ((L : Int) - 2) := by
  have hsum_eq :
      finSum L (fun d => ((L : Int) - (d : Int)) * ((L : Int) - 2 * (d : Int)) * ((L : Int) - 2 * (d : Int)))
    = finSum L (fun _ => (L : Int) * (L : Int) * (L : Int))
      - 5 * ((L : Int) * (L : Int)) * finSum L (fun d => (d : Int))
      + 8 * (L : Int) * finSum L (fun d => (d : Int) * (d : Int))
      - 4 * finSum L (fun d => (d : Int) * (d : Int) * (d : Int)) := by
    have h1 :
        finSum L (fun d => ((L : Int) - (d : Int)) * ((L : Int) - 2 * (d : Int)) * ((L : Int) - 2 * (d : Int)))
      = finSum L (fun d => (L : Int) * (L : Int) * (L : Int)
                           - 5 * ((L : Int) * (L : Int)) * (d : Int)
                           + 8 * (L : Int) * ((d : Int) * (d : Int))
                           - 4 * ((d : Int) * (d : Int) * (d : Int))) := by
      apply finSum_congr; intro d _; exact hodge_summand_expand (L : Int) (d : Int)
    rw [h1, finSum_sub, finSum_add, finSum_sub]
    rw [finSum_scale L (5 * ((L : Int) * (L : Int))) (fun d => (d : Int))]
    rw [finSum_scale L (8 * (L : Int)) (fun d => (d : Int) * (d : Int))]
    rw [finSum_scale L 4 (fun d => (d : Int) * (d : Int) * (d : Int))]
  rw [hsum_eq, finSum_const]
  have hs1 := sum_lin_closed L
  have hs2 := sum_sq_closed L
  have hs3 := sum_cube_closed L
  have hcomb :
      6 * ((L : Int) * ((L : Int) * (L : Int) * (L : Int))
           - 5 * ((L : Int) * (L : Int)) * finSum L (fun d => (d : Int))
           + 8 * (L : Int) * finSum L (fun d => (d : Int) * (d : Int))
           - 4 * finSum L (fun d => (d : Int) * (d : Int) * (d : Int)))
      - 6 * ((L : Int) * (L : Int) * (L : Int))
    = 6 * ((L : Int) * (L : Int) * (L : Int) * (L : Int))
      - 15 * ((L : Int) * (L : Int)) * (2 * finSum L (fun d => (d : Int)))
      + 8 * (L : Int) * (6 * finSum L (fun d => (d : Int) * (d : Int)))
      - 6 * (4 * finSum L (fun d => (d : Int) * (d : Int) * (d : Int)))
      - 6 * ((L : Int) * (L : Int) * (L : Int)) := by
    have t1 : 6 * (5 * ((L : Int) * (L : Int)) * finSum L (fun d => (d : Int)))
            = 15 * ((L : Int) * (L : Int)) * (2 * finSum L (fun d => (d : Int))) := by
      generalize ((L : Int) * (L : Int)) = A
      generalize finSum L (fun d => (d : Int)) = B
      have h65 : (6 : Int) * 5 = 30 := rfl
      have h215 : (2 : Int) * 15 = 30 := rfl
      have ha : 6 * (5 * A * B) = 30 * (A * B) := by
        rw [← Int.mul_assoc 6 (5 * A) B, ← Int.mul_assoc 6 5 A, h65, Int.mul_assoc 30 A B]
      have hb : 15 * A * (2 * B) = 30 * (A * B) := by
        rw [Int.mul_left_comm (15 * A) 2 B, ← Int.mul_assoc 2 (15 * A) B, ← Int.mul_assoc 2 15 A, h215, Int.mul_assoc 30 A B]
      rw [ha, hb]
    have t2 : 6 * (8 * (L : Int) * finSum L (fun d => (d : Int) * (d : Int)))
            = 8 * (L : Int) * (6 * finSum L (fun d => (d : Int) * (d : Int))) := by
      rw [← Int.mul_assoc, Int.mul_comm 6 (8 * (L : Int)), Int.mul_assoc]
    have t4 : (L : Int) * ((L : Int) * (L : Int) * (L : Int))
            = (L : Int) * (L : Int) * (L : Int) * (L : Int) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub, t1, t2, t4]
  rw [hcomb, hs1, hs2, hs3]
  generalize (L : Int) = n
  have p1 : (n - 1) * n = n * n - n := by rw [Int.sub_mul, Int.one_mul]
  have p2 : 15 * (n * n) * (n * n - n) = 15 * (n * n * n * n) - 15 * (n * n * n) := by
    rw [Int.mul_sub, Int.mul_assoc 15, Int.mul_assoc 15, Int.mul_assoc (n * n)]
  have p3 : (n * n - n) * (2 * n - 1) = 2 * (n * n * n) - 3 * (n * n) + n := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
    have ha : n * n * (2 * n) = 2 * (n * n * n) := by rw [Int.mul_left_comm (n * n) 2 n]
    have hb : n * (2 * n) = 2 * (n * n) := by rw [Int.mul_left_comm]
    rw [ha, hb]; omega
  have p4 : 8 * n * (2 * (n * n * n) - 3 * (n * n) + n)
          = 16 * (n * n * n * n) - 24 * (n * n * n) + 8 * (n * n) := by
    rw [Int.mul_add, Int.mul_sub]
    have h28 : (2 : Int) * 8 = 16 := rfl
    have h38 : (3 : Int) * 8 = 24 := rfl
    have ha : 8 * n * (2 * (n * n * n)) = 16 * (n * n * n * n) := by
      rw [Int.mul_left_comm (8 * n) 2, ← Int.mul_assoc 2 (8 * n), ← Int.mul_assoc 2 8 n, h28, Int.mul_assoc 16]
      have hnn : n * (n * n * n) = n * n * n * n := by rw [← Int.mul_assoc, ← Int.mul_assoc]
      rw [hnn]
    have hb : 8 * n * (3 * (n * n)) = 24 * (n * n * n) := by
      rw [Int.mul_left_comm (8 * n) 3, ← Int.mul_assoc 3 (8 * n), ← Int.mul_assoc 3 8 n, h38, Int.mul_assoc 24]
      have hnn : n * (n * n) = n * n * n := by rw [← Int.mul_assoc]
      rw [hnn]
    have hc : 8 * n * n = 8 * (n * n) := by rw [Int.mul_assoc]
    rw [ha, hb, hc]
  have p5 : (n * n - n) * (n * n - n) = (n * n * n * n) - 2 * (n * n * n) + (n * n) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : n * n * (n * n) = n * n * n * n := by rw [← Int.mul_assoc]
    have hb : n * (n * n) = n * n * n := by rw [← Int.mul_assoc]
    rw [ha, hb]; omega
  have p6 : n * n * (n - 1) * (n - 2) = (n * n * n * n) - 3 * (n * n * n) + 2 * (n * n) := by
    have hfac : n * n * (n - 1) = n * n * n - n * n := by rw [Int.mul_sub, Int.mul_one]
    rw [hfac, Int.mul_sub, Int.sub_mul, Int.sub_mul]
    have ha : n * n * n * 2 = 2 * (n * n * n) := by rw [Int.mul_comm]
    have hb : n * n * 2 = 2 * (n * n) := by rw [Int.mul_comm]
    rw [ha, hb]; omega
  rw [p1, p2, p3, p4, p5, p6]
  omega

/-! ### 7. Exact su(2) K_3 Commutant-Matching & Floquet Identities (Theorem 1.2(c)) -/

/-- Cleared-denominator Z-component identity for optimal K_3 linear gauge c*. -/
theorem su2_k3_z_coeff (a b c : Int) :
    ((a * a + b * b + c * c) - (a * a + b * b)) * (a * b) = (a * b * c) * c := by
  have h : a * a + b * b + c * c - (a * a + b * b) = c * c := by omega
  rw [h, Int.mul_comm (c * c) (a * b), ← Int.mul_assoc]

/-- Cleared-denominator Y-component identity for optimal K_3 linear gauge c*. -/
theorem su2_k3_y_coeff (a b c : Int) :
    ((a * a + 2 * (b * b) + c * c) - (a * a + b * b + c * c)) * (a * c) = (a * b * c) * b := by
  have h : a * a + 2 * (b * b) + c * c - (a * a + b * b + c * c) = b * b := by omega
  rw [h, Int.mul_comm (b * b) (a * c), ← Int.mul_assoc, Int.mul_right_comm a c b, Int.mul_right_comm (a * b) c b]

/-- Cleared-denominator X-component identity for optimal K_3 linear gauge c*. -/
theorem su2_k3_x_coeff (a b c : Int) :
    ((a * a + b * b + c * c) - ((a * a + 2 * (b * b) + c * c) - (a * a + b * b))) * (b * c)
    = (a * b * c) * a := by
  have h : a * a + b * b + c * c - (a * a + 2 * (b * b) + c * c - (a * a + b * b)) = a * a := by omega
  rw [h, Int.mul_assoc a a (b * c), Int.mul_comm a (a * (b * c)), Int.mul_assoc a b c]

/-- Exact sum-of-squares norm identity: ||(-i*abc/E^2)*H||^2 = (abc)^2 / E^2. -/
theorem su2_k3_norm_identity (a b c : Int) :
    (a * b * c * a) * (a * b * c * a)
    + (a * b * c * b) * (a * b * c * b)
    + (a * b * c * c) * (a * b * c * c)
    = (a * b * c) * (a * b * c) * (a * a + b * b + c * c) := by
  generalize a * b * c = p
  have h1 : (p * a) * (p * a) = p * p * (a * a) := by
    rw [Int.mul_assoc p a (p * a), Int.mul_left_comm a p a, ← Int.mul_assoc p p]
  have h2 : (p * b) * (p * b) = p * p * (b * b) := by
    rw [Int.mul_assoc p b (p * b), Int.mul_left_comm b p b, ← Int.mul_assoc p p]
  have h3 : (p * c) * (p * c) = p * p * (c * c) := by
    rw [Int.mul_assoc p c (p * c), Int.mul_left_comm c p c, ← Int.mul_assoc p p]
  rw [h1, h2, h3, ← Int.mul_add, ← Int.mul_add]

/-- Gain squared over standard Childs triangle bound on isotropic K_3 (a=b=c=1): 3^2 / (1/3) = 27. -/
theorem su2_k3_isotropic_gain_sq : (3 : Int) * 3 * 3 = 27 := rfl

/-! ### 8. Cycle, Path, and Gain Arithmetic Bounds (Theorems 1.2(b), 1.3, 1.4) -/

/-- On an odd cycle C_{2q+1}, cyclic staircase imbalance 2q - 1 differs from 2q + 1 by 2. -/
theorem odd_cycle_imbalance_gap (q : Nat) (hq : 1 ≤ q) :
    (2 * q + 1 : Int) - (2 * q - 1) = 2 ∧ 1 ≤ (2 * q - 1 : Int) := by
  constructor <;> omega

/-- Exact l_1 gain on K_L is at least 2 for every L >= 3:
    standard L(L-1)/4 >= 2 * floor((L-1)^2/4)/2 = floor((L-1)^2/4). -/
theorem kl_l1_gain_at_least_two (L : Nat) (_hL : 3 ≤ L) :
    2 * ((L - 1) * (L - 1) / 4) ≤ L * (L - 1) / 2 := by
  have h1 : 4 * ((L - 1) * (L - 1) / 4) ≤ (L - 1) * (L - 1) := Nat.mul_div_le _ 4
  have h2 : (L - 1) * (L - 1) ≤ L * (L - 1) := Nat.mul_le_mul_right (L - 1) (Nat.sub_le L 1)
  have h3 : 4 * ((L - 1) * (L - 1) / 4) ≤ L * (L - 1) := Nat.le_trans h1 h2
  omega

/-- Exact l_2^2 gain on K_L is strictly greater than 3 for every L >= 3. -/
theorem kl_l2_sq_gain_gt_three (L : Nat) (hL : 3 ≤ L) :
    3 * ((L - 1) * (L - 2)) < 3 * (L * (L - 1)) := by
  have h1 : L - 2 < L := by omega
  have h2 : (L - 1) * (L - 2) < (L - 1) * L := Nat.mul_lt_mul_of_pos_left h1 (by omega)
  rw [Nat.mul_comm (L - 1) L] at h2
  omega

/-- Cleared-denominator bulk-boundary crossover: if boundary <= B/r, bulk <= C/r^2,
    and standard Childs <= S/r with C < r*(S - B), then B*r + C < S*r. -/
theorem bulk_boundary_crossover (r B C S : Int)
    (hdom : C < r * (S - B)) :
    B * r + C < S * r := by
  have h1 : r * (S - B) = S * r - B * r := by
    rw [Int.mul_sub, Int.mul_comm r S, Int.mul_comm r B]
  omega

end TrotterCohomology
