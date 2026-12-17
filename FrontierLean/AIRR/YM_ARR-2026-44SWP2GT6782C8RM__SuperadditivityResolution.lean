/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-44SWP2GT6782C8RM/
  Paper: Exact Resolution of the Modified Relative-Entropy Super-Additivity Conjectures via a Sharp Multipartite Quantum Determinant Inequality
  Source: papers/2026/12/44/ARR-2026-44SWP2GT6782C8RM/src/lean/SuperadditivityResolution.lean (2026-12-17)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  SuperadditivityResolution.lean
  Pure-Init Lean 4.36.0 constructive verification of the universal algebraic,
  combinatorial, telescoping, and rational-certificate foundations for:

  "Exact Resolution of the Modified Relative-Entropy Super-Additivity Conjectures
   via a Sharp Multipartite Quantum Determinant Inequality"
  by Lluis Eriksson (2026).

  Complete constructive proofs using Init-only kernel tactics; audited via AuditAxioms.lean.
  All theorems depend only on standard Lean axioms <= {propext, Quot.sound}.
-/

namespace SuperadditivityResolution

/-! ## Section 1: Universal Bipartite Constant & Weighted AM-GM Kernel Identities -/

/-- Cleared-denominator bipartite denominator: denom(m, n) = 2*(m*n) - m - n. -/
def bipDenom (m n : Int) : Int := 2 * (m * n) - m - n

/-- Numerator of c_{m,n} = (m*n - 1) / (2*(m*n) - m - n). -/
def bipNum (m n : Int) : Int := m * n - 1

/-- Numerator of kappa_A = (m - 1) / (2*(m*n) - m - n). -/
def kappaANum (m : Int) : Int := m - 1

/-- Numerator of kappa_B = (n - 1) / (2*(m*n) - m - n). -/
def kappaBNum (n : Int) : Int := n - 1

/-- For all integers m, n >= 2, the denominator 2*(m*n) - m - n is strictly positive (>= 4). -/
theorem bipDenom_pos (m n : Int) (hm : 2 ≤ m) (hn : 2 ≤ n) : 4 ≤ bipDenom m n := by
  unfold bipDenom
  have h1 : 0 ≤ (m - 2) * (n - 2) := Int.mul_nonneg (by omega) (by omega)
  have h2 : (m - 2) * (n - 2) = m * n - 2 * m - 2 * n + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hm2 : m * 2 = 2 * m := Int.mul_comm m 2
    omega
  omega

/-- Strict lower bound c_{m,n} > 1/2 (cleared denominator: 2*(m*n - 1) > 2*(m*n) - m - n). -/
theorem bipConst_gt_half (m n : Int) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    bipDenom m n < 2 * bipNum m n := by
  unfold bipDenom bipNum
  omega

/-- Strict upper bound c_{m,n} < 1 (cleared denominator: m*n - 1 < 2*(m*n) - m - n). -/
theorem bipConst_lt_one (m n : Int) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    bipNum m n < bipDenom m n := by
  unfold bipDenom bipNum
  have h1 : 1 ≤ (m - 1) * (n - 1) := by
    have ha : 1 ≤ m - 1 := by omega
    have hb : 1 ≤ n - 1 := by omega
    have hmul : 1 * 1 ≤ (m - 1) * (n - 1) := Int.mul_le_mul ha hb (by omega) (by omega)
    omega
  have hexp : (m - 1) * (n - 1) = m * n - m - n + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  omega

/-- Weight normalization identity:
    kappa_A*(n - v) + kappa_B*(m - u) + (kappa_A*v + kappa_B*u) = 1 (cleared denominator). -/
theorem weight_sum_identity (m n u v : Int) :
    kappaANum m * (n - v) + kappaBNum n * (m - u) + (kappaANum m * v + kappaBNum n * u)
      = bipDenom m n := by
  unfold kappaANum kappaBNum bipDenom
  have h1 : (m - 1) * (n - v) + (m - 1) * v = (m - 1) * n := by
    rw [← Int.mul_add]; congr 1; omega
  have h2 : (n - 1) * (m - u) + (n - 1) * u = (n - 1) * m := by
    rw [← Int.mul_add]; congr 1; omega
  have h3 : (m - 1) * n = m * n - n := by rw [Int.sub_mul, Int.one_mul]
  have h4 : (n - 1) * m = n * m - m := by rw [Int.sub_mul, Int.one_mul]
  have h5 : n * m = m * n := Int.mul_comm n m
  omega

/-- Dual-multiplier positivity identity at the corner (u, v) = (m, n):
    c*(m + n) - m*n*(2*c - 1) = 1 (cleared denominator). -/
theorem dual_multiplier_corner_one (m n : Int) :
    bipNum m n * (m + n) - m * n * (2 * bipNum m n - bipDenom m n) = bipDenom m n := by
  unfold bipNum bipDenom
  have h1 : 2 * (m * n - 1) - (2 * (m * n) - m - n) = m + n - 2 := by omega
  rw [h1]
  have h2 : (m * n - 1) * (m + n) = m * n * (m + n) - (m + n) := by
    rw [Int.sub_mul, Int.one_mul]
  have h3 : m * n * (m + n - 2) = m * n * (m + n) - 2 * (m * n) := by
    rw [Int.mul_sub]
    have hc : m * n * 2 = 2 * (m * n) := Int.mul_comm (m * n) 2
    omega
  omega

/-- Master Pointwise Weighted AM-GM Algebraic Identity (Lemma 2.1):
    For all integers m, n, u, v (cleared denominator D = 2*(m*n) - m - n),
      kappa_A*(n - v)*u + kappa_B*(m - u)*v + (kappa_A*v + kappa_B*u)*1
        = c*u + c*v - (2*c - 1)*u*v. -/
theorem kernel_weighted_am_identity (m n u v : Int) :
    kappaANum m * (n - v) * u + kappaBNum n * (m - u) * v + (kappaANum m * v + kappaBNum n * u)
      = bipNum m n * u + bipNum m n * v - (2 * bipNum m n - bipDenom m n) * u * v := by
  unfold kappaANum kappaBNum bipNum bipDenom
  have hcoef : 2 * (m * n - 1) - (2 * (m * n) - m - n) = m + n - 2 := by omega
  rw [hcoef]
  have ha : (m - 1) * (n - v) * u = (m - 1) * n * u - (m - 1) * (u * v) := by
    rw [Int.mul_sub, Int.sub_mul]
    have hvu : (m - 1) * v * u = (m - 1) * (u * v) := by
      rw [Int.mul_assoc, Int.mul_comm v u]
    omega
  have hb : (n - 1) * (m - u) * v = (n - 1) * m * v - (n - 1) * (u * v) := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc (n - 1) u v]
  have h1 : (m - 1) * n * u + (n - 1) * u = (m * n - 1) * u := by
    rw [← Int.add_mul, Int.sub_mul, Int.one_mul]
    congr 1; omega
  have h2 : (n - 1) * m * v + (m - 1) * v = (m * n - 1) * v := by
    rw [← Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_comm n m]
    congr 1; omega
  have h3 : (m - 1) * (u * v) + (n - 1) * (u * v) = (m + n - 2) * u * v := by
    rw [← Int.add_mul, Int.mul_assoc]
    congr 1; omega
  omega

/-- Complement-exponent identities used in marginal averaging (cleared denominator). -/
theorem complement_exponent_A (m n v : Int) :
    bipDenom m n - kappaANum m * (n - v) = bipNum m n + kappaANum m * (v - 1) := by
  unfold bipDenom bipNum kappaANum
  have h1 : (m - 1) * (n - v) + (m - 1) * (v - 1) = (m - 1) * (n - 1) := by
    rw [← Int.mul_add]; congr 1; omega
  have h2 : (m - 1) * (n - 1) = m * n - m - n + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  omega

theorem complement_exponent_B (m n u : Int) :
    bipDenom m n - kappaBNum n * (m - u) = bipNum m n + kappaBNum n * (u - 1) := by
  unfold bipDenom bipNum kappaBNum
  have h1 : (n - 1) * (m - u) + (n - 1) * (u - 1) = (n - 1) * (m - 1) := by
    rw [← Int.mul_add]; congr 1; omega
  have h2 : (n - 1) * (m - 1) = m * n - m - n + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_comm n m]; omega
  omega

/-- Strict positivity of weights on the open box (0, m) x (0, n) (cleared denominator). -/
theorem weights_strictly_pos (m n u v : Int)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hu0 : 0 < u) (hum : u < m) (hv0 : 0 < v) (hvn : v < n) :
    0 < kappaANum m * (n - v) ∧ 0 < kappaBNum n * (m - u) ∧ 0 < kappaANum m * v + kappaBNum n * u := by
  unfold kappaANum kappaBNum
  refine ⟨Int.mul_pos (by omega) (by omega), Int.mul_pos (by omega) (by omega), ?_⟩
  have ha : 0 < (m - 1) * v := Int.mul_pos (by omega) hv0
  have hb : 0 < (n - 1) * u := Int.mul_pos (by omega) hu0
  omega

/-! ## Section 2: Exact Multipartite Telescoping Induction Identity (Theorem 2) -/

/-- Exact telescoping algebraic identity for the inductive step k-1 -> k:
    Y*(S - u) - S*(Y - u) = u*(S - Y) for all integers Y, S, u. -/
theorem multipartite_telescoping_identity (Y S u : Int) :
    Y * (S - u) - S * (Y - u) = u * (S - Y) := by
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have h1 : Y * S = S * Y := Int.mul_comm Y S
  have h2 : Y * u = u * Y := Int.mul_comm Y u
  have h3 : S * u = u * S := Int.mul_comm S u
  omega

def prodDims : List Nat → Nat
  | [] => 1
  | d :: ds => d * prodDims ds

def sumMargNum : List Nat → Nat
  | [] => 0
  | d :: ds => (d - 1) * prodDims ds + d * sumMargNum ds

theorem prodDims_pos : ∀ (ds : List Nat), (∀ d ∈ ds, 2 ≤ d) → 1 ≤ prodDims ds
  | [], _ => Nat.le_refl 1
  | d :: ds, h => by
      have hd : 2 ≤ d := h d (List.Mem.head ds)
      have hds : 1 ≤ prodDims ds := prodDims_pos ds (fun x hx => h x (List.Mem.tail d hx))
      unfold prodDims
      have : 1 * 1 ≤ d * prodDims ds := Nat.mul_le_mul (by omega) hds
      omega

/-- Core strict union-bound inequality for multipartite induction:
    for t >= 2 dimensions all >= 2, sum(1 - 1/d_s) > 1 - 1/D,
    equivalently prodDims ds <= sumMargNum ds (proving beta_r < 1 strictly!). -/
theorem multipartite_union_strict :
    ∀ (ds : List Nat), 2 ≤ ds.length → (∀ d ∈ ds, 2 ≤ d) → prodDims ds ≤ sumMargNum ds
  | [], hlen, _ => by simp at hlen
  | [_], hlen, _ => by simp at hlen
  | d1 :: d2 :: rest, _, h => by
      have hd1 : 2 ≤ d1 := h d1 (List.Mem.head _)
      have hd2 : 2 ≤ d2 := h d2 (List.Mem.tail _ (List.Mem.head _))
      have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx => h x (List.Mem.tail _ (List.Mem.tail _ hx))
      simp only [prodDims, sumMargNum]
      have hsub1 : (d1 - 1) * (d2 * prodDims rest) + d1 * ((d2 - 1) * prodDims rest)
                   = (d1 * d2 + (d1 - 1) * (d2 - 1) - 1) * prodDims rest := by
        have h1 : (d1 - 1) * (d2 * prodDims rest) = ((d1 - 1) * d2) * prodDims rest := by
          rw [Nat.mul_assoc]
        have h2 : d1 * ((d2 - 1) * prodDims rest) = (d1 * (d2 - 1)) * prodDims rest := by
          rw [Nat.mul_assoc]
        rw [h1, h2, ← Nat.add_mul]
        congr 1
        have ha : (d1 - 1) * d2 + d2 = d1 * d2 := by
          rw [← Nat.succ_mul]; congr 1; omega
        have hb : d1 * (d2 - 1) + d1 = d1 * d2 := by
          rw [← Nat.mul_succ]; congr 1; omega
        have hc : (d1 - 1) * (d2 - 1) + (d1 - 1) = (d1 - 1) * d2 := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      have hge1 : 1 ≤ (d1 - 1) * (d2 - 1) := by
        have hmul := Nat.mul_le_mul (show 1 ≤ d1 - 1 by omega) (show 1 ≤ d2 - 1 by omega)
        omega
      have hcoef : d1 * d2 ≤ d1 * d2 + (d1 - 1) * (d2 - 1) - 1 := by omega
      have hmul2 : d1 * d2 * prodDims rest ≤ (d1 * d2 + (d1 - 1) * (d2 - 1) - 1) * prodDims rest :=
        Nat.mul_le_mul_right (prodDims rest) hcoef
      have hdist : d1 * ((d2 - 1) * prodDims rest + d2 * sumMargNum rest)
                   = d1 * ((d2 - 1) * prodDims rest) + d1 * (d2 * sumMargNum rest) :=
        Nat.mul_add d1 _ _
      rw [hdist, ← Nat.add_assoc, hsub1, ← Nat.mul_assoc]
      omega

private theorem sumMargNum_le_len_mul_prod :
    ∀ (xs : List Nat), 1 ≤ xs.length → (∀ x ∈ xs, 2 ≤ x) →
      sumMargNum xs + xs.length ≤ xs.length * prodDims xs
  | [], hl, _ => by simp at hl
  | [a], _, ha_all => by
      have ha : 2 ≤ a := ha_all a (List.Mem.head _)
      simp [prodDims, sumMargNum]
      omega
  | a :: b :: bs, _, ha_all => by
      have ha : 2 ≤ a := ha_all a (List.Mem.head _)
      have has_all : ∀ x ∈ (b :: bs), 2 ≤ x := fun x hx => ha_all x (List.Mem.tail _ hx)
      have hstep := sumMargNum_le_len_mul_prod (b :: bs) (by simp) has_all
      change (a - 1) * prodDims (b :: bs) + a * sumMargNum (b :: bs) + ((b :: bs).length + 1)
             ≤ ((b :: bs).length + 1) * (a * prodDims (b :: bs))
      have hm1 : a * (sumMargNum (b :: bs) + (b :: bs).length)
                 ≤ a * ((b :: bs).length * prodDims (b :: bs)) :=
        Nat.mul_le_mul_left a hstep
      rw [Nat.mul_add] at hm1
      have hmul_a : (a - 1) * prodDims (b :: bs) + prodDims (b :: bs) = a * prodDims (b :: bs) := by
        rw [← Nat.succ_mul]; congr 1; omega
      have hpb : 1 ≤ prodDims (b :: bs) := prodDims_pos (b :: bs) has_all
      have hk_le : (b :: bs).length ≤ a * (b :: bs).length := by
        have := Nat.mul_le_mul_right (b :: bs).length (show 1 ≤ a by omega); omega
      have hrhs : ((b :: bs).length + 1) * (a * prodDims (b :: bs))
                  = a * ((b :: bs).length * prodDims (b :: bs)) + a * prodDims (b :: bs) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm]
      rw [hrhs]
      omega

/-- Strict gap c(d_1,...,d_k) > 1/k (cleared denominator: sumMargNum ds < k*(D - 1))
    for every list ds of length k >= 2 with all d_r >= 2. -/
theorem multipartite_const_gt_inv_k :
    ∀ (ds : List Nat), 2 ≤ ds.length → (∀ d ∈ ds, 2 ≤ d) →
      sumMargNum ds < ds.length * (prodDims ds - 1)
  | [], hlen, _ => by simp at hlen
  | [_], hlen, _ => by simp at hlen
  | d1 :: d2 :: rest, _, h => by
      have hd1 : 2 ≤ d1 := h d1 (List.Mem.head _)
      have hd2 : 2 ≤ d2 := h d2 (List.Mem.tail _ (List.Mem.head _))
      have htail_all : ∀ x ∈ (d2 :: rest), 2 ≤ x := fun x hx => h x (List.Mem.tail _ hx)
      have htail_le := sumMargNum_le_len_mul_prod (d2 :: rest) (by simp) htail_all
      have htail_p : 2 ≤ prodDims (d2 :: rest) := by
        unfold prodDims
        have hpr : 1 ≤ prodDims rest := prodDims_pos rest (fun x hx => htail_all x (List.Mem.tail _ hx))
        have := Nat.mul_le_mul hd2 hpr
        omega
      change (d1 - 1) * prodDims (d2 :: rest) + d1 * sumMargNum (d2 :: rest)
             < ((d2 :: rest).length + 1) * (d1 * prodDims (d2 :: rest) - 1)
      have hm1 : d1 * (sumMargNum (d2 :: rest) + (d2 :: rest).length)
                 ≤ d1 * ((d2 :: rest).length * prodDims (d2 :: rest)) :=
        Nat.mul_le_mul_left d1 htail_le
      rw [Nat.mul_add] at hm1
      have hmul_d1 : (d1 - 1) * prodDims (d2 :: rest) + prodDims (d2 :: rest) = d1 * prodDims (d2 :: rest) := by
        rw [← Nat.succ_mul]; congr 1; omega
      have hk_le : (d2 :: rest).length ≤ d1 * (d2 :: rest).length := by
        have := Nat.mul_le_mul_right (d2 :: rest).length (show 1 ≤ d1 by omega); omega
      have hpos : 1 ≤ d1 * prodDims (d2 :: rest) := by
        have := Nat.mul_le_mul (show 1 ≤ d1 by omega) (show 1 ≤ prodDims (d2 :: rest) by omega); omega
      have hrhs : ((d2 :: rest).length + 1) * (d1 * prodDims (d2 :: rest) - 1) + ((d2 :: rest).length + 1)
                  = ((d2 :: rest).length + 1) * (d1 * prodDims (d2 :: rest)) := by
        rw [Nat.mul_sub, Nat.mul_one]
        have hle : (d2 :: rest).length + 1 ≤ ((d2 :: rest).length + 1) * (d1 * prodDims (d2 :: rest)) := by
          have := Nat.mul_le_mul_left ((d2 :: rest).length + 1) hpos; omega
        omega
      have hsplit : ((d2 :: rest).length + 1) * (d1 * prodDims (d2 :: rest))
                    = d1 * ((d2 :: rest).length * prodDims (d2 :: rest)) + d1 * prodDims (d2 :: rest) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm]
      omega

/-! ## Section 3: Pure-State Dichotomy Algebraic Identities (Theorem 4) -/

/-- Exact pure-state cancellation identity: 2*(r*p1 - 1) - r*(2*p1 - 1) = r - 2. -/
theorem pure_state_cancellation (r p1 : Int) :
    2 * (r * p1 - 1) - r * (2 * p1 - 1) = r - 2 := by
  rw [Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
  have h : 2 * (r * p1) = r * (2 * p1) := by
    rw [← Int.mul_assoc, Int.mul_comm 2 r, Int.mul_assoc]
  omega

/-- Pure-state constant strictly exceeds bipartite general constant for all m, n >= 2:
    r / (2*(r - 1)) > (m*n - 1) / (2*(m*n) - m - n), where r = min(m, n). -/
theorem pure_const_gt_general_const (m n r : Int)
    (hr : 2 ≤ r) (hrm : r ≤ m) (hrn : r ≤ n) :
    2 * (r - 1) * (m * n - 1) < r * (2 * (m * n) - m - n) := by
  have h1 : 0 ≤ m * (n - r) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ n * (m - r) := Int.mul_nonneg (by omega) (by omega)
  have ha : r * (2 * (m * n) - m - n) = 2 * (r * (m * n)) - r * m - r * n := by
    rw [Int.mul_sub, Int.mul_sub]
    have : r * (2 * (m * n)) = 2 * (r * (m * n)) := Int.mul_left_comm r 2 (m * n)
    omega
  have hb : 2 * (r - 1) * (m * n - 1) = 2 * (r * (m * n)) - 2 * (m * n) - 2 * r + 2 := by
    have h2r : 2 * (r - 1) = 2 * r - 2 := by omega
    rw [h2r, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.mul_assoc]
    omega
  have hc : m * (n - r) + n * (m - r) = 2 * (m * n) - r * m - r * n := by
    rw [Int.mul_sub, Int.mul_sub]
    have hnm : n * m = m * n := Int.mul_comm n m
    have hmr : m * r = r * m := Int.mul_comm m r
    have hnr : n * r = r * n := Int.mul_comm n r
    omega
  omega

/-! ## Section 4: Universal Chebyshev Rearrangement Sum Inequality (for Theorem 3) -/

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

def NonIncreasing : List Int → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => y ≤ x ∧ NonIncreasing (y :: rest)

private theorem noninc_head_ge_all (x : Int) (xs : List Int)
    (h : NonIncreasing (x :: xs)) : ∀ y ∈ xs, y ≤ x := by
  induction xs generalizing x with
  | nil => intro y hy; exact nomatch hy
  | cons z zs ih =>
      intro y hy
      have hzx : z ≤ x := h.1
      cases hy with
      | head => exact hzx
      | tail _ hy2 => exact Int.le_trans (ih z h.2 y hy2) hzx

private theorem pair_diff_nonneg (a b : List Int) (x y : Int)
    (hlen : a.length = b.length)
    (ha : ∀ u ∈ a, u ≤ x) (hb : ∀ v ∈ b, v ≤ y) :
    x * sumInt b + y * sumInt a ≤ (a.length : Int) * (x * y) + dotInt a b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil =>
          simp only [sumInt, dotInt, List.length, Int.natCast_zero, Int.mul_zero, Int.zero_mul, Int.add_zero]
          exact Int.le_refl 0
      | cons _ _ => exact absurd hlen (Nat.zero_ne_add_one _)
  | cons u us ih =>
      cases b with
      | nil => exact absurd hlen (Nat.add_one_ne_zero _)
      | cons v vs =>
          have hlen' : us.length = vs.length := Nat.succ.inj hlen
          have hu : u ≤ x := ha u (List.Mem.head _)
          have hv : v ≤ y := hb v (List.Mem.head _)
          have hprod : 0 ≤ (x - u) * (y - v) := Int.mul_nonneg (by omega) (by omega)
          have hprod_le : x * v + y * u ≤ x * y + u * v := by
            have hexp : (x - u) * (y - v) = (x * y + u * v) - (x * v + y * u) := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm u y]; omega
            omega
          have hstep := ih vs hlen'
            (fun z hz => ha z (List.Mem.tail _ hz))
            (fun z hz => hb z (List.Mem.tail _ hz))
          have hlhs : x * sumInt (v :: vs) + y * sumInt (u :: us)
                      = (x * v + y * u) + (x * sumInt vs + y * sumInt us) := by
            simp only [sumInt, Int.mul_add]; omega
          have hrhs : ((u :: us).length : Int) * (x * y) + dotInt (u :: us) (v :: vs)
                      = (x * y + u * v) + ((us.length : Int) * (x * y) + dotInt us vs) := by
            simp only [List.length, dotInt, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega
          omega

/-- Universal Chebyshev Sum Inequality over Z:
    For any equal-length nonincreasing lists a, b of length n,
      sum(a) * sum(b) <= n * dot(a, b). -/
theorem chebyshev_sum_ineq (a b : List Int) (hlen : a.length = b.length)
    (ha : NonIncreasing a) (hb : NonIncreasing b) :
    sumInt a * sumInt b ≤ (a.length : Int) * dotInt a b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil =>
          simp only [sumInt, dotInt, List.length, Int.natCast_zero, Int.mul_zero]
          exact Int.le_refl 0
      | cons _ _ => exact absurd hlen (Nat.zero_ne_add_one _)
  | cons x xs ih =>
      cases b with
      | nil => exact absurd hlen (Nat.add_one_ne_zero _)
      | cons y ys =>
          have hlen' : xs.length = ys.length := Nat.succ.inj hlen
          have htail_a : NonIncreasing xs := by
            cases xs with | nil => trivial | cons _ _ => exact ha.2
          have htail_b : NonIncreasing ys := by
            cases ys with | nil => trivial | cons _ _ => exact hb.2
          have hih := ih ys hlen' htail_a htail_b
          have hpair := pair_diff_nonneg xs ys x y hlen'
            (noninc_head_ge_all x xs ha) (noninc_head_ge_all y ys hb)
          have hlhs : sumInt (x :: xs) * sumInt (y :: ys)
                      = x * y + ((x * sumInt ys + y * sumInt xs) + sumInt xs * sumInt ys) := by
            simp only [sumInt, Int.add_mul, Int.mul_add, Int.mul_comm (sumInt xs) y]; omega
          have hrhs : ((x :: xs).length : Int) * dotInt (x :: xs) (y :: ys)
                      = x * y + (((xs.length : Int) * (x * y) + dotInt xs ys) + (xs.length : Int) * dotInt xs ys) := by
            simp only [List.length, dotInt, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.mul_add, Int.one_mul]; omega
          omega

/-! ## Section 5: Exact Counterexample & Quintic Phase-Boundary Certificates -/

/-- Theorem 1 two-qubit counterexample exact integer certificate (eps = 1/10):
    (det(sigma_A)^2 * det(sigma_B)^2) / det(sigma_AB) = 4096 / 4375 < 1. -/
theorem two_qubit_witness_cert :
    16 * 1 * (8 : Int) ^ 4 < 7 * (10 : Int) ^ 4 ∧
    (4096 : Int) * (7 * 10 ^ 4) = (4375 : Int) * (16 * 1 * 8 ^ 4) := by
  decide

/-- Theorem 4 pure-state 3x3 counterexample exact integer certificate (eps = 1/10^5):
    3^10 * eps * (1 - 6*eps)^2 = 590419143325764 / 10^15 < 1. -/
theorem pure_3x3_witness_cert :
    (3 : Int) ^ 10 * (99994 : Int) ^ 2 = 590419143325764 ∧
    (590419143325764 : Int) < 10 ^ 15 := by
  decide

/-- Theorem 5(c) universal quintic-to-cubic factorization identity over Z:
    16*e*(1 - 2*e)^4 - (1 - 3*e) = (4*e - 1)^2 * (16*e^3 - 24*e^2 + 11*e - 1). -/
theorem quintic_factorization (e : Int) :
    16 * e * (1 - 2 * e) ^ 4 - (1 - 3 * e) =
      (4 * e - 1) ^ 2 * (16 * e ^ 3 - 24 * e ^ 2 + 11 * e - 1) := by
  have hp2 : e * e = e ^ 2 := by simp [Int.pow_succ, Int.pow_zero]
  have hp3 : e * e ^ 2 = e ^ 3 := by simp [Int.pow_succ, Int.pow_zero, Int.mul_comm]
  have hp4 : e * e ^ 3 = e ^ 4 := by simp [Int.pow_succ, Int.pow_zero, Int.mul_comm]
  have hp5 : e * e ^ 4 = e ^ 5 := by simp [Int.pow_succ, Int.pow_zero, Int.mul_comm]
  have hp22 : e ^ 2 * e ^ 2 = e ^ 4 := by simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
  have hp23 : e ^ 2 * e ^ 3 = e ^ 5 := by simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
  have h1 : (1 - 2 * e) ^ 4 = 1 - 8 * e + 24 * e ^ 2 - 32 * e ^ 3 + 16 * e ^ 4 := by
    have ha : (1 - 2 * e) ^ 2 = 1 - 4 * e + 4 * e ^ 2 := by
      rw [Int.pow_succ, Int.pow_one, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
      have : 2 * e * (2 * e) = 4 * e ^ 2 := by
        rw [Int.mul_assoc, Int.mul_left_comm e 2 e, ← Int.mul_assoc, hp2]; omega
      omega
    have hb : (1 - 2 * e) ^ 4 = (1 - 2 * e) ^ 2 * (1 - 2 * e) ^ 2 := by
      simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
    rw [hb, ha]
    rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    have t1 : 4 * e * (4 * e) = 16 * e ^ 2 := by
      rw [Int.mul_assoc, Int.mul_left_comm e 4 e, ← Int.mul_assoc, hp2]; omega
    have t2 : 4 * e * (4 * e ^ 2) = 16 * e ^ 3 := by
      rw [Int.mul_assoc, Int.mul_left_comm e 4 (e ^ 2), ← Int.mul_assoc, hp3]; omega
    have t3 : 4 * e ^ 2 * (4 * e) = 16 * e ^ 3 := by
      rw [Int.mul_assoc, Int.mul_left_comm (e ^ 2) 4 e, ← Int.mul_assoc, Int.mul_comm (e ^ 2) e, hp3]; omega
    have t4 : 4 * e ^ 2 * (4 * e ^ 2) = 16 * e ^ 4 := by
      rw [Int.mul_assoc, Int.mul_left_comm (e ^ 2) 4 (e ^ 2), ← Int.mul_assoc, hp22]; omega
    omega
  have h2 : (4 * e - 1) ^ 2 = 16 * e ^ 2 - 8 * e + 1 := by
    rw [Int.pow_succ, Int.pow_one, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    have : 4 * e * (4 * e) = 16 * e ^ 2 := by
      rw [Int.mul_assoc, Int.mul_left_comm e 4 e, ← Int.mul_assoc, hp2]; omega
    omega
  rw [h1, h2]
  have hlhs : 16 * e * (1 - 8 * e + 24 * e ^ 2 - 32 * e ^ 3 + 16 * e ^ 4)
              = 16 * e - 128 * e ^ 2 + 384 * e ^ 3 - 512 * e ^ 4 + 256 * e ^ 5 := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_one]
    have s1 : 16 * e * (8 * e) = 128 * e ^ 2 := by
      rw [Int.mul_assoc, Int.mul_left_comm e 8 e, ← Int.mul_assoc, hp2]; omega
    have s2 : 16 * e * (24 * e ^ 2) = 384 * e ^ 3 := by
      rw [Int.mul_assoc, Int.mul_left_comm e 24 (e ^ 2), ← Int.mul_assoc, hp3]; omega
    have s3 : 16 * e * (32 * e ^ 3) = 512 * e ^ 4 := by
      rw [Int.mul_assoc, Int.mul_left_comm e 32 (e ^ 3), ← Int.mul_assoc, hp4]; omega
    have s4 : 16 * e * (16 * e ^ 4) = 256 * e ^ 5 := by
      rw [Int.mul_assoc, Int.mul_left_comm e 16 (e ^ 4), ← Int.mul_assoc, hp5]; omega
    omega
  have hrhs : (16 * e ^ 2 - 8 * e + 1) * (16 * e ^ 3 - 24 * e ^ 2 + 11 * e - 1)
              = 256 * e ^ 5 - 512 * e ^ 4 + 384 * e ^ 3 - 128 * e ^ 2 + 19 * e - 1 := by
    rw [Int.add_mul, Int.sub_mul, Int.one_mul]
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_one]
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_one]
    have r1 : 16 * e ^ 2 * (16 * e ^ 3) = 256 * e ^ 5 := by
      rw [Int.mul_assoc, Int.mul_left_comm (e ^ 2) 16 (e ^ 3), ← Int.mul_assoc, hp23]; omega
    have r2 : 16 * e ^ 2 * (24 * e ^ 2) = 384 * e ^ 4 := by
      rw [Int.mul_assoc, Int.mul_left_comm (e ^ 2) 24 (e ^ 2), ← Int.mul_assoc, hp22]; omega
    have r3 : 16 * e ^ 2 * (11 * e) = 176 * e ^ 3 := by
      rw [Int.mul_assoc, Int.mul_left_comm (e ^ 2) 11 e, ← Int.mul_assoc, Int.mul_comm (e ^ 2) e, hp3]; omega
    have r4 : 8 * e * (16 * e ^ 3) = 128 * e ^ 4 := by
      rw [Int.mul_assoc, Int.mul_left_comm e 16 (e ^ 3), ← Int.mul_assoc, hp4]; omega
    have r5 : 8 * e * (24 * e ^ 2) = 192 * e ^ 3 := by
      rw [Int.mul_assoc, Int.mul_left_comm e 24 (e ^ 2), ← Int.mul_assoc, hp3]; omega
    have r6 : 8 * e * (11 * e) = 88 * e ^ 2 := by
      rw [Int.mul_assoc, Int.mul_left_comm e 11 e, ← Int.mul_assoc, hp2]; omega
    omega
  omega

/-- Exact cleared-denominator sign bracketing of the unique root eps_c in (0, 1/4)
    of q(e) = 16*e^3 - 24*e^2 + 11*e - 1. -/
theorem eps_c_2x2_bracket_cert :
    let S : Int := 10 ^ 12
    let lo : Int := 119655073298
    let hi : Int := 119655073299
    16 * lo ^ 3 - 24 * lo ^ 2 * S + 11 * lo * S ^ 2 - S ^ 3 < 0 ∧
    0 < 16 * hi ^ 3 - 24 * hi ^ 2 * S + 11 * hi * S ^ 2 - S ^ 3 := by
  decide


/-- Theorem 5(b): Exact integer polynomial identity certifying that the curved
two-qubit family sigma_t = (1/4) diag(1+2t+2t^2, 1-2t^2, 1-2t^2, 1-2t+2t^2)
yields negative deficit arbitrarily close to I_4/4 (stated in s = t^2 over Int). -/
theorem curved_neighborhood_counterexample_poly (s : Int) :
    ((1 - s) * (1 - s)) * ((1 - s) * (1 - s))
      - (1 + 4 * (s * s)) * ((1 - 2 * s) * (1 - 2 * s))
    = -(s * s) * (2 - 12 * s + 15 * (s * s)) := by
  have h1 : (1 - s) * (1 - s) = 1 - 2 * s + s * s := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have h2 : (1 - 2 * s + s * s) * (1 - 2 * s + s * s)
      = 1 - 4 * s + 6 * (s * s) - 4 * (s * (s * s)) + s * (s * (s * s)) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
               Int.one_mul, Int.mul_one, Int.mul_assoc]
    have ha : s * (2 * s) = 2 * (s * s) := by
      rw [← Int.mul_assoc, Int.mul_comm s 2, Int.mul_assoc]
    have hb : s * (s * (2 * s)) = 2 * (s * (s * s)) := by
      rw [ha, ← Int.mul_assoc, Int.mul_comm s 2, Int.mul_assoc]
    have hc : 2 * (s * (2 * s)) = 4 * (s * s) := by
      rw [ha, ← Int.mul_assoc]; omega
    omega
  have h3 : (1 - 2 * s) * (1 - 2 * s) = 1 - 4 * s + 4 * (s * s) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_assoc]
    have hc : 2 * (s * (2 * s)) = 4 * (s * s) := by
      rw [← Int.mul_assoc s 2 s, Int.mul_comm s 2, Int.mul_assoc, ← Int.mul_assoc]; omega
    omega
  have h4 : (1 + 4 * (s * s)) * (1 - 4 * s + 4 * (s * s))
      = 1 - 4 * s + 8 * (s * s) - 16 * (s * (s * s)) + 16 * (s * (s * (s * s))) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_assoc]
    have ha : s * (s * (4 * s)) = 4 * (s * (s * s)) := by
      rw [← Int.mul_assoc s 4 s, Int.mul_comm s 4, Int.mul_assoc,
          ← Int.mul_assoc s 4, Int.mul_comm s 4, Int.mul_assoc]
    have hb : s * (s * (4 * (s * s))) = 4 * (s * (s * (s * s))) := by
      rw [← Int.mul_assoc s 4, Int.mul_comm s 4, Int.mul_assoc,
          ← Int.mul_assoc s 4, Int.mul_comm s 4, Int.mul_assoc]
    have hc : 4 * (4 * (s * (s * s))) = 16 * (s * (s * s)) := by
      rw [← Int.mul_assoc]; omega
    have hd : 4 * (4 * (s * (s * (s * s)))) = 16 * (s * (s * (s * s))) := by
      rw [← Int.mul_assoc]; omega
    omega
  have h5 : -(s * s) * (2 - 12 * s + 15 * (s * s))
      = -2 * (s * s) + 12 * (s * (s * s)) - 15 * (s * (s * (s * s))) := by
    rw [Int.neg_mul]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_assoc]
    have ha : s * (s * 2) = 2 * (s * s) := by
      rw [← Int.mul_assoc, Int.mul_comm (s * s) 2]
    have hb : s * (s * (12 * s)) = 12 * (s * (s * s)) := by
      rw [← Int.mul_assoc s 12 s, Int.mul_comm s 12, Int.mul_assoc,
          ← Int.mul_assoc s 12, Int.mul_comm s 12, Int.mul_assoc]
    have hc : s * (s * (15 * (s * s))) = 15 * (s * (s * (s * s))) := by
      rw [← Int.mul_assoc s 15, Int.mul_comm s 15, Int.mul_assoc,
          ← Int.mul_assoc s 15, Int.mul_comm s 15, Int.mul_assoc]
    omega
  rw [h1, h2, h3, h4, h5]
  omega

end SuperadditivityResolution
