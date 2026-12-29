import Init
-- Constructive Lean 4.36.0 port (TEP-BUILDER v2 Sprint 9) of ARR-2026-5KKFCKWG2S8CA9SB (src/lean/SphereAtiyahBottFreezing.lean).
-- Tactic-only changes replace Classical.choice-emitting by_cases/omega-on-iff with pure Nat.decLe/Nat.decLt/Nat.decEq/Int.decLt.

/-
  SphereAtiyahBottFreezing.lean
  Pure-Init Lean 4.36.0 formalization of the exact discrete algebraic,
  root-system, minuscule-coweight pi_1(G) dichotomy, dimension-completeness,
  and topological-barrier identities for Cycle #47:
    "Exact Discrete Atiyah-Bott Morse Theory, Universal pi_1(G)
     Minuscule-Coweight Dichotomy, and Unconditional Exponential
     Topological Freezing on the Simply-Connected Sphere S_L^2"

  Zero external dependencies (pure Lean 4 Init), 0 sorry, standard core axioms only.
-/

namespace SphereAtiyahBottFreezing

/-! ## 1. Discrete Atiyah-Bott Morse Contribution & Minuscule Characterization -/

/-- Morse index contribution `max(0, |w| - 1)` of a single positive root with pairing `w : Int`. -/
def morseContrib (w : Int) : Nat :=
  w.natAbs - 1

/-- Theorem 1: A root pairing has zero Morse contribution iff `|w| <= 1` (minuscule condition). -/
theorem morseContrib_eq_zero_iff (w : Int) :
    morseContrib w = 0 ↔ w.natAbs ≤ 1 := by
  unfold morseContrib
  exact ⟨fun h => by omega, fun h => by omega⟩

/-- Theorem 2: Any root pairing with `|w| >= 2` contributes at least 2 negative modes (multiplicity 2). -/
theorem morseContrib_two_of_ge_two (w : Int) (h : 2 ≤ w.natAbs) :
    2 ≤ 2 * morseContrib w := by
  unfold morseContrib
  omega

/-- Theorem 3: Exact count of negative Fourier modes `k in {1, ..., L-1}` with `k < w` equals `w - 1`. -/
theorem negative_mode_count (w L : Nat) (hw : 1 ≤ w) (hwL : w < L) :
    ((List.range (L - 1)).filter (fun idx => idx + 1 < w)).length = w - 1 := by
  have hgen : ∀ n k : Nat, k ≤ n →
      ((List.range n).filter (fun idx => idx < k)).length = k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
    | succ m ih =>
      intro k hk
      rw [List.range_succ, List.filter_append, List.length_append]
      match Nat.decLe k m with
      | isTrue hkm =>
        have hnot : ¬ (m < k) := by omega
        simp [hnot, ih k hkm]
      | isFalse hkm =>
        have hkeq : k = m + 1 := by omega
        subst hkeq
        have hlt : m < m + 1 := by omega
        have hall : ∀ idx ∈ List.range m, idx < m + 1 := by
          intro idx hidx
          rw [List.mem_range] at hidx
          omega
        have hfilt : (List.range m).filter (fun idx => idx < m + 1) = List.range m := by
          rw [List.filter_eq_self]
          intro a ha
          exact decide_eq_true (hall a ha)
        simp [hlt, hfilt]
  have heq :
      (List.range (L - 1)).filter (fun idx => idx + 1 < w) =
      (List.range (L - 1)).filter (fun idx => idx < w - 1) := by
    congr 1
    funext idx
    exact Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨fun h => by omega, fun h => by omega⟩)
  rw [heq]
  exact hgen (L - 1) (w - 1) (by omega)

/-! ## 2. Universal pi_1(G) Minuscule-Coweight Dichotomy Across SU(N), Sp(n), U(N), SO(N), PSU(N) -/

/-- Sum of an integer list (trace of a coweight vector). -/
def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

/-- Auxiliary lemma: if all elements of a list are non-negative and one is positive, sum > 0. -/
theorem listSum_pos_of_nonneg_and_pos (xs : List Int)
    (hnonneg : ∀ x ∈ xs, 0 ≤ x) (hpos : ∃ x ∈ xs, 0 < x) :
    0 < listSum xs := by
  induction xs with
  | nil =>
    rcases hpos with ⟨_, hmem, _⟩
    cases hmem
  | cons a rest ih =>
    simp only [listSum]
    have ha : 0 ≤ a := hnonneg a (by simp)
    have hrest_nonneg : ∀ x ∈ rest, 0 ≤ x := fun x hx => hnonneg x (by simp [hx])
    have hrest_sum : 0 ≤ listSum rest := by
      clear ih hpos ha hnonneg
      induction rest with
      | nil => decide
      | cons b bs ihb =>
        simp only [listSum]
        have hb : 0 ≤ b := hrest_nonneg b (by simp)
        have hbs : 0 ≤ listSum bs := ihb (fun x hx => hrest_nonneg x (by simp [hx]))
        omega
    rcases hpos with ⟨x, hx, hxpos⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxrest
    · omega
    · have h := ih hrest_nonneg ⟨x, hxrest, hxpos⟩
      omega

/-- Auxiliary lemma: if all elements of a list are non-positive and one is negative, sum < 0. -/
theorem listSum_neg_of_nonpos_and_neg (xs : List Int)
    (hnonpos : ∀ x ∈ xs, x ≤ 0) (hneg : ∃ x ∈ xs, x < 0) :
    listSum xs < 0 := by
  induction xs with
  | nil =>
    rcases hneg with ⟨_, hmem, _⟩
    cases hmem
  | cons a rest ih =>
    simp only [listSum]
    have ha : a ≤ 0 := hnonpos a (by simp)
    have hrest_nonpos : ∀ x ∈ rest, x ≤ 0 := fun x hx => hnonpos x (by simp [hx])
    have hrest_sum : listSum rest ≤ 0 := by
      clear ih hneg ha hnonpos
      induction rest with
      | nil => decide
      | cons b bs ihb =>
        simp only [listSum]
        have hb : b ≤ 0 := hrest_nonpos b (by simp)
        have hbs : listSum bs ≤ 0 := ihb (fun x hx => hrest_nonpos x (by simp [hx]))
        omega
    rcases hneg with ⟨x, hx, hxneg⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxrest
    · omega
    · have h := ih hrest_nonpos ⟨x, hxrest, hxneg⟩
      omega

/-- Constructive dichotomy on a finite list of integers: either an element is `< 0`, or all are `>= 0`. -/
theorem exists_neg_or_all_nonneg (xs : List Int) :
    (∃ b ∈ xs, b < 0) ∨ (∀ y ∈ xs, 0 ≤ y) := by
  induction xs with
  | nil =>
    exact Or.inr (fun _ h => nomatch h)
  | cons a rest ih =>
    match Int.decLt a 0 with
    | isTrue ha => exact Or.inl ⟨a, List.mem_cons_self, ha⟩
    | isFalse ha =>
      rcases ih with ⟨b, hb, hblt⟩ | hall
      · exact Or.inl ⟨b, by simp [hb], hblt⟩
      · refine Or.inr ?_
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hyr
        · omega
        · exact hall y hyr

/-- Constructive dichotomy on a finite list of integers: either an element is `> 0`, or all are `<= 0`. -/
theorem exists_pos_or_all_nonpos (xs : List Int) :
    (∃ a ∈ xs, 0 < a) ∨ (∀ y ∈ xs, y ≤ 0) := by
  induction xs with
  | nil =>
    exact Or.inr (fun _ h => nomatch h)
  | cons a rest ih =>
    match Int.decLt 0 a with
    | isTrue ha => exact Or.inl ⟨a, List.mem_cons_self, ha⟩
    | isFalse ha =>
      rcases ih with ⟨b, hb, hbpos⟩ | hall
      · exact Or.inl ⟨b, by simp [hb], hbpos⟩
      · refine Or.inr ?_
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hyr
        · omega
        · exact hall y hyr

/-- Theorem 4 (Traceless Coweight Root-Difference Bound): Every non-zero integer list
    `m` with `listSum m = 0` contains entries `a, b` satisfying `|a - b| >= 2`. -/
theorem su_nontrivial_coweight_has_root_ge_two (m : List Int)
    (htrace : listSum m = 0) (hnz : ∃ x ∈ m, x ≠ 0) :
    ∃ a ∈ m, ∃ b ∈ m, 2 ≤ (a - b).natAbs := by
  rcases hnz with ⟨x, hxm, hxnz⟩
  match Int.decLt 0 x with
  | isTrue hxpos =>
    rcases exists_neg_or_all_nonneg m with ⟨b, hbm, hbneg⟩ | hnonneg
    · refine ⟨x, hxm, b, hbm, ?_⟩
      omega
    · have hsumpos := listSum_pos_of_nonneg_and_pos m hnonneg ⟨x, hxm, hxpos⟩
      omega
  | isFalse hxpos =>
    have hxneg : x < 0 := by omega
    rcases exists_pos_or_all_nonpos m with ⟨a, ham, hapos⟩ | hnonpos
    · refine ⟨a, ham, x, hxm, ?_⟩
      omega
    · have hsumneg := listSum_neg_of_nonpos_and_neg m hnonpos ⟨x, hxm, hxneg⟩
      omega

/-- Theorem 5 (Sp(n) pi_1 = 0 Dichotomy): Every non-zero integer coweight `m` of Sp(n)
    activates a long root `2 e_a` with `|2 m_a| >= 2`, forcing Morse index >= 2. -/
theorem sp_nontrivial_coweight_has_long_root_ge_two (m : List Int)
    (hnz : ∃ x ∈ m, x ≠ 0) :
    ∃ a ∈ m, 2 ≤ (2 * a).natAbs ∧ 2 ≤ 2 * morseContrib (2 * a) := by
  rcases hnz with ⟨a, ham, hanz⟩
  refine ⟨a, ham, ?_, ?_⟩
  · omega
  · unfold morseContrib
    omega

/-- Theorem 6 (U(N) pi_1 = Z Minuscule Stability): Any coweight with entries in `{k, k+1}`
    satisfies `|m_a - m_b| <= 1` on every root, hence zero root Morse index. -/
theorem un_minuscule_all_roots_le_one (k : Int) (m : List Int)
    (hmin : ∀ x ∈ m, x = k ∨ x = k + 1) :
    ∀ a ∈ m, ∀ b ∈ m, morseContrib (a - b) = 0 := by
  intro a ha b hb
  rw [morseContrib_eq_zero_iff]
  rcases hmin a ha with rfl | rfl <;> rcases hmin b hb with rfl | rfl <;> omega

/-- Theorem 7 (SO(N) Fundamental Coweight Root Pairings): For `m = (1, 0, ..., 0)`,
    every `B_r` / `D_r` root pairing (`e_a - e_b`, `e_a + e_b`, `e_a`) with `a < b` has
    zero `morseContrib`. -/
theorem so_fundamental_coweight_minuscule (a b : Nat) (hab : a < b) :
    let m : Nat → Int := fun i => if i = 0 then 1 else 0
    morseContrib (m a - m b) = 0 ∧
    morseContrib (m a + m b) = 0 ∧
    morseContrib (m a) = 0 := by
  intro m
  have hb0 : b ≠ 0 := by omega
  match Nat.decEq a 0 with
  | isTrue ha0 => subst ha0; simp [m, hb0, morseContrib]
  | isFalse ha0 => simp [m, ha0, hb0, morseContrib]

/-- Theorem 8 (SO(4) Double-Instanton Root Pairing): For `m = (1, 1)`, the root `e_1 + e_2`
    gives pairing `2` and `2 * morseContrib 2 = 2`. -/
theorem so4_double_instanton_unstable :
    let m1 : Int := 1
    let m2 : Int := 1
    (m1 + m2).natAbs = 2 ∧ 2 * morseContrib (m1 + m2) = 2 := by
  decide

/-- Theorem 9 (PSU(N) k-th Block-Indicator Root Pairings): Every pairwise difference
    between block-1 (`1`) and block-2 (`0`) has `morseContrib = 0`. -/
theorem psu_hooft_instanton_minuscule (k a b : Nat) :
    let block : Nat → Int := fun i => if i < k then 1 else 0
    morseContrib (block a - block b) = 0 := by
  intro block
  rw [morseContrib_eq_zero_iff]
  match Nat.decLt a k, Nat.decLt b k with | isTrue ha, isTrue hb => simp [block, ha, hb] | isTrue ha, isFalse hb => simp [block, ha, hb] | isFalse ha, isTrue hb => simp [block, ha, hb] | isFalse ha, isFalse hb => simp [block, ha, hb]

/-! ## 3. Exact PSU(N) Adjoint Hessian Cancellation, Dimension Completeness & Cut-Locus Bounds -/

/-- Theorem 10 (Exact PSU(N) Cartan Cancellation): The k-dependent weights in the
    instanton Cartan mode `v_k` collapse identically to `N^2`, making `lambda = 2N cos(2pi/L)`
    completely independent of `k in {1, ..., N-1}`. -/
theorem psu_cartan_cancellation (N k : Nat) (hk : k ≤ N) :
    (N - k) * (N - k) + k * k + 2 * k * (N - k) = N * N := by
  have hsplit : N = (N - k) + k := by omega
  calc
    (N - k) * (N - k) + k * k + 2 * k * (N - k)
        = ((N - k) + k) * ((N - k) + k) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have hc : k * (N - k) = (N - k) * k := Nat.mul_comm k (N - k)
          have ha : 2 * k * (N - k) = 2 * (k * (N - k)) := Nat.mul_assoc 2 k (N - k)
          omega
    _ = N * N := by rw [← hsplit]

/-- Theorem 11 (Exact PSU(N) Adjoint Hessian Basis Completeness):
    `1 + (k^2 - 1) + ((N - k)^2 - 1) + 2k(N - k) = N^2 - 1` for all `1 <= k < N`. -/
theorem psu_dimension_decomposition (N k : Nat) (hk1 : 1 ≤ k) (hkN : k < N) :
    1 + (k * k - 1) + ((N - k) * (N - k) - 1) + 2 * k * (N - k) = N * N - 1 := by
  have h1 : 1 ≤ k * k := Nat.mul_le_mul hk1 hk1
  have h2 : 1 ≤ (N - k) * (N - k) := by
    have hnk : 1 ≤ N - k := by omega
    exact Nat.mul_le_mul hnk hnk
  have h3 := psu_cartan_cancellation N k (by omega)
  omega

/-- Theorem 12 (Exact Total PSU(N) Hessian Dimension across L-1 Fourier modes). -/
theorem psu_total_hessian_dim (N k L : Nat) (hk1 : 1 ≤ k) (hkN : k < N) :
    (L - 1) * (1 + (k * k - 1) + ((N - k) * (N - k) - 1) + 2 * k * (N - k)) =
    (L - 1) * (N * N - 1) := by
  rw [psu_dimension_decomposition N k hk1 hkN]

/-- Theorem 13 (Exact PSU(N) Cut-Locus Action Cost Identity): `N^2 - (N - 2)^2 = 4(N - 1)`. -/
theorem psu_cut_locus_cost_identity (N : Nat) (hN : 2 ≤ N) :
    N * N - (N - 2) * (N - 2) = 4 * (N - 1) := by
  have hsplit : N = (N - 2) + 2 := by omega
  have hsq : N * N = (N - 2) * (N - 2) + 4 * (N - 2) + 4 := by
    conv => lhs; rw [hsplit]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

/-- Theorem 14 (Monotonicity of PSU(N) Cut-Locus Cost): `r <= N - 2` implies `N^2 - r^2 >= 4(N - 1)`. -/
theorem psu_cut_locus_monotone (N r : Nat) (hN : 2 ≤ N) (hr : r ≤ N - 2) :
    4 * (N - 1) ≤ N * N - r * r := by
  have hrr : r * r ≤ (N - 2) * (N - 2) := Nat.mul_le_mul hr hr
  have hid := psu_cut_locus_cost_identity N hN
  have hle : (N - 2) * (N - 2) ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Theorem 15 (PSU(N) Instanton Trace-Squared Identity): `N^2 - (k^2 + (N - k)^2) = 2k(N - k)`. -/
theorem psu_instanton_trace_identity (N k : Nat) (hk : k ≤ N) :
    N * N - (k * k + (N - k) * (N - k)) = 2 * k * (N - k) := by
  have h := psu_cartan_cancellation N k hk
  omega

/-- Theorem 16 (Universal PSU(N) k=1 Barrier Threshold L >= 10): By Archimedes' bound
    `pi < 22/7`, `22^2 = 484 < 490 = 10 * 7^2`, guaranteeing `pi^2 / L < 1` for all `L >= 10`. -/
theorem psu_k1_barrier_threshold_L10 (L : Nat) (hL : 10 ≤ L) :
    22 * 22 < L * (7 * 7) := by
  have h10 : 22 * 22 < 10 * (7 * 7) := by omega
  have hmon : 10 * (7 * 7) ≤ L * (7 * 7) := Nat.mul_le_mul_right _ hL
  omega

/-! ## 4. Exact Lie-Algebra Dimension Completeness for U(N), SO(2r), SO(2r+1), Sp(n) -/

/-- Theorem 17: Completeness of the U(N) Cartan + root eigenbasis (`N + N(N-1) = N^2`). -/
theorem un_dimension_decomposition (N : Nat) (hN : 1 ≤ N) :
    N + N * (N - 1) = N * N := by
  have hsplit : N = (N - 1) + 1 := by omega
  conv => rhs; rhs; rw [hsplit]
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Theorem 18: Completeness of the SO(2r) (`D_r`) Cartan + root eigenbasis:
    `r + 2 * r(r-1) = r(2r - 1)`. -/
theorem so_even_dimension_decomposition (r : Nat) (hr : 1 ≤ r) :
    r + 2 * (r * (r - 1)) = r * (2 * r - 1) := by
  have h1 : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
  rw [h1, Nat.mul_add, Nat.mul_one]
  have h2 : r * (2 * (r - 1)) = 2 * (r * (r - 1)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm r 2, Nat.mul_assoc]
  omega

/-- Theorem 19: Completeness of the SO(2r+1) (`B_r`) Cartan + root eigenbasis:
    `r + 2 * r(r-1) + 2r = r(2r + 1)`. -/
theorem so_odd_dimension_decomposition (r : Nat) (hr : 1 ≤ r) :
    r + 2 * (r * (r - 1)) + 2 * r = r * (2 * r + 1) := by
  have h := so_even_dimension_decomposition r hr
  have h1 : r * (2 * r + 1) = r * (2 * r - 1) + 2 * r := by
    have h2 : 2 * r + 1 = (2 * r - 1) + 2 := by omega
    rw [h2, Nat.mul_add]
    have hc : r * 2 = 2 * r := Nat.mul_comm r 2
    omega
  omega

/-- Theorem 20: Completeness of the Sp(n) (`C_n`) Cartan + root eigenbasis:
    `n + 2 * n(n-1) + 2n = n(2n + 1)`. -/
theorem sp_dimension_decomposition (n : Nat) (hn : 1 ≤ n) :
    n + 2 * (n * (n - 1)) + 2 * n = n * (2 * n + 1) :=
  so_odd_dimension_decomposition n hn

/-! ## 5. SU(2) Global Vacuum Uniqueness, Acute-Angle SU(N) Abelianization, and Sphere Topology -/

/-- Theorem 21 (SU(2) Mixed-Sign Instability): For `L >= 3`, the zero-sum Cartan variation
    `y = (1, ..., 1, -(L-1))` yields strictly negative quadratic form `-(L-1)(L-2) < 0`. -/
theorem su2_mixed_sign_negative_variation (L : Int) (hL : 3 ≤ L) :
    (L - 1) * 1 + (-(L - 1)) = 0 ∧
    (L - 1) * (1 * 1) - (-(L - 1)) * (-(L - 1)) = -(L - 1) * (L - 2) ∧
    -(L - 1) * (L - 2) < 0 := by
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : (-(L - 1)) * (-(L - 1)) = (L - 1) * (L - 1) := by
      exact Int.neg_mul_neg (L - 1) (L - 1)
    rw [h1]
    have h2 : (L - 1) * (L - 1) = (L - 1) * (L - 2) + (L - 1) := by
      have hs : L - 1 = (L - 2) + 1 := by omega
      conv => lhs; rhs; rw [hs]
      rw [Int.mul_add, Int.mul_one]
    have h3 : -(L - 1) * (L - 2) = -((L - 1) * (L - 2)) := Int.neg_mul (L - 1) (L - 2)
    omega
  · have ha : 0 < L - 1 := by omega
    have hb : 0 < L - 2 := by omega
    have hp : 0 < (L - 1) * (L - 2) := Int.mul_pos ha hb
    have h3 : -(L - 1) * (L - 2) = -((L - 1) * (L - 2)) := Int.neg_mul (L - 1) (L - 2)
    omega

/-- Theorem 22 (Integer Zero-Multiple Bound for N <= 4): If `N <= 4` and `|4*q| < N`,
    then `q = 0` (the discrete arithmetic step forcing `sum_a theta_a = 0` when each
    angle lies in `(-pi/2, pi/2)`). -/
theorem su_n_acute_angle_zero_lock (N : Nat) (hN : N ≤ 4) (q : Int)
    (hbound : (4 * q).natAbs < N) :
    q = 0 := by
  omega

/-- Theorem 23 (Euler Formula on Cellular Sphere S_L^2): Any CW-sphere with `V + L = E + 2`
    and spanning tree of `V - 1` edges has `E - (V - 1) = L - 1` co-tree edges. -/
theorem euler_sphere_cotree_count (V E L : Nat) (hV : 1 ≤ V) (hL : 1 ≤ L)
    (heuler : V + L = E + 2) :
    E - (V - 1) = L - 1 := by
  omega

/-- Theorem 24 (Conjugation-Orbit Codimension Positivity): For `L >= 3` and `1 <= k < N`,
    the broken-root gauge-orbit dimension `2k(N-k)` is strictly less than `(L-1)(N^2-1)`. -/
theorem psu_transverse_dim_pos (N k L : Nat) (hL : 3 ≤ L) (hk1 : 1 ≤ k) (hkN : k < N) :
    2 * k * (N - k) < (L - 1) * (N * N - 1) := by
  have hdec := psu_dimension_decomposition N k hk1 hkN
  have hle : 2 * k * (N - k) < N * N - 1 := by omega
  have hL2 : 2 ≤ L - 1 := by omega
  have hmul : 2 * (N * N - 1) ≤ (L - 1) * (N * N - 1) := Nat.mul_le_mul_right _ hL2
  omega

/-- Theorem 25 (PSU(N) L = 3 Unbroken-Block Instability Criterion): At `L = 3` (`cos(2pi/3) = -1/2`),
    the unbroken `su(k)` eigenvalue `3k - N` is strictly negative iff `3k < N`, and whenever
    `2 <= k` and `3k < N` (hence `N >= 7`), adding its `2(k^2 - 1)` negative modes to the 2 Cartan
    modes raises the exact Morse index to `2 + 2(k^2 - 1) = 2k^2 >= 8`. -/
theorem psu_L3_unbroken_block_neg_index (N k : Nat) (hk : 2 ≤ k) (h3k : 3 * k < N) :
    (3 * (k : Int) - (N : Int) < 0) ∧
    (7 ≤ N) ∧
    (2 + 2 * (k * k - 1) = 2 * (k * k)) ∧
    (8 ≤ 2 * (k * k)) := by
  have hkk : 4 ≤ k * k := Nat.mul_le_mul hk hk
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Theorem 26 (U(1) Mountain-Pass Combinatorial Saddle Split): For any `L >= 5` and any
    multi-flip saddle with `2 <= b <= L` negative-cosine plaquettes (`a = L - b`), either
    `b >= a` (giving action `L + (b - a) cos alpha >= L`), or `a - b <= L - 4` (giving
    action `>= L - (L - 4)` strictly above the `b = 1` saddle `L - (L - 2) cos(pi/(L-2))`). -/
theorem u1_saddle_b_ge_2_combinatorial_margin (L b : Nat) (hL : 5 ≤ L) (hb : 2 ≤ b) (hbL : b ≤ L) :
    (L - b ≤ b) ∨ ((L - b) - b ≤ L - 4) := by
  omega

end SphereAtiyahBottFreezing
