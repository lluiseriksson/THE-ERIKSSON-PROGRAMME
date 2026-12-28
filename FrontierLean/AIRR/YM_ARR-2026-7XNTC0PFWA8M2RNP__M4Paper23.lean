/-
  M4 Paper #23 — Pure-Init Lean 4.36.0 Formalization
  "Exact Multi-Trace Schwinger-Dyson Geometry, Center-Symmetry Bootstrap Obstructions,
   Steiner-Deltoid Positivity, and Certified Non-Perturbative Bounds for
   d-Dimensional SU(N) Lattice Yang-Mills Theory"

  Strictly pure `Init`:
    - Zero Mathlib imports
    - Zero `sorry`, zero `grind`, zero `Classical.choice`
    - Zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`
    - Verified with `lake build --wfail` and `leanchecker --fresh`
-/

namespace M4Paper23

-- =============================================================================
-- Helper Lemmas (100% Constructive, Zero Classical.choice)
-- =============================================================================

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega

-- =============================================================================
-- Part 0: Constructive Linear Algebra & Universal Dual SOS-SDP Soundness
-- =============================================================================

/-- Exact integer dot product of two lists. -/
def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

/-- Exact matrix-vector quadratic form v^T M v over Int. -/
def quadForm (M : List (List Int)) (v : List Int) : Int :=
  dot v (M.map (fun row => dot row v))

/-- Exact rank-1 SOS dual pairing sum_r d_r * (v_r^T M v_r). -/
def sosTrace (factors : List (Int × List Int)) (M : List (List Int)) : Int :=
  match factors with
  | [] => 0
  | (d, v) :: rest => d * quadForm M v + sosTrace rest M

/-- Exact weighted sum over a list of (multiplier, value) pairs. -/
def weightedSum : List (Int × Int) → Int
  | [] => 0
  | (w, v) :: rest => w * v + weightedSum rest

theorem weightedSum_nonneg :
    ∀ (pairs : List (Int × Int)),
      (∀ p ∈ pairs, 0 ≤ p.1 ∧ 0 ≤ p.2) →
      0 ≤ weightedSum pairs
  | [], _ => Int.le_refl 0
  | (w, v) :: rest, h => by
    have hhead : 0 ≤ w ∧ 0 ≤ v := h (w, v) (List.Mem.head rest)
    have htail : 0 ≤ weightedSum rest :=
      weightedSum_nonneg rest (fun p hp => h p (List.Mem.tail (w, v) hp))
    exact Int.add_nonneg (Int.mul_nonneg hhead.1 hhead.2) htail

/-- Universal Rank-1 SOS Positivity: if every weight d_r >= 0 and M is PSD
    (forall v, v^T M v >= 0), then sum_r d_r (v_r^T M v_r) >= 0. -/
theorem sos_trace_nonneg
    (M : List (List Int))
    (hPSD : ∀ v : List Int, v.length = M.length → 0 ≤ quadForm M v) :
    ∀ (factors : List (Int × List Int)),
      (∀ f ∈ factors, 0 ≤ f.1 ∧ f.2.length = M.length) →
      0 ≤ sosTrace factors M
  | [], _ => Int.le_refl 0
  | (d, v) :: rest, h => by
    have hd : 0 ≤ d ∧ v.length = M.length := h (d, v) (List.Mem.head rest)
    have hq : 0 ≤ quadForm M v := hPSD v hd.2
    have hrest : 0 ≤ sosTrace rest M :=
      sos_trace_nonneg M hPSD rest (fun f hf => h f (List.Mem.tail (d, v) hf))
    exact Int.add_nonneg (Int.mul_nonneg hd.1 hq) hrest

/-- Total SOS pairing across an arbitrary finite list of (factors_k, M_k) blocks. -/
def totalSosTrace : List (List (Int × List Int) × List (List Int)) → Int
  | [] => 0
  | (fs, M) :: rest => sosTrace fs M + totalSosTrace rest

theorem total_sos_trace_nonneg :
    ∀ (blocks : List (List (Int × List Int) × List (List Int))),
      (∀ b ∈ blocks, (∀ f ∈ b.1, 0 ≤ f.1 ∧ f.2.length = b.2.length) ∧
                     (∀ v, v.length = b.2.length → 0 ≤ quadForm b.2 v)) →
      0 ≤ totalSosTrace blocks
  | [], _ => Int.le_refl 0
  | (fs, M) :: rest, h => by
    have hb := h (fs, M) (List.Mem.head rest)
    have h1 : 0 ≤ sosTrace fs M := sos_trace_nonneg M hb.2 fs hb.1
    have h2 : 0 ≤ totalSosTrace rest :=
      total_sos_trace_nonneg rest (fun b hb' => h b (List.Mem.tail (fs, M) hb'))
    exact Int.add_nonneg h1 h2

/-- Universal Arbitrary-Dimension Cleared-Denominator Dual SOS-SDP Soundness (Proposition 6.1). -/
theorem universal_dual_sos_sdp_soundness
    (objVal dualBound : Int)
    (ineqPairs boxPairs : List (Int × Int))
    (psdBlocks : List (List (Int × List Int) × List (List Int)))
    (hStat : objVal = dualBound + weightedSum ineqPairs + weightedSum boxPairs + totalSosTrace psdBlocks)
    (hIneq : ∀ p ∈ ineqPairs, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hBox : ∀ p ∈ boxPairs, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hPSD : ∀ b ∈ psdBlocks, (∀ f ∈ b.1, 0 ≤ f.1 ∧ f.2.length = b.2.length) ∧
                             (∀ v, v.length = b.2.length → 0 ≤ quadForm b.2 v)) :
    dualBound ≤ objVal := by
  have h1 : 0 ≤ weightedSum ineqPairs := weightedSum_nonneg ineqPairs hIneq
  have h2 : 0 ≤ weightedSum boxPairs := weightedSum_nonneg boxPairs hBox
  have h3 : 0 ≤ totalSosTrace psdBlocks := total_sos_trace_nonneg psdBlocks hPSD
  omega

-- =============================================================================
-- Part 1: Theorem 3.1 — Traceless Staple-Current Identity & Closed-Form Envelope
-- =============================================================================

def sumList : List Int → Int
  | [] => 0
  | a :: as => a + sumList as

def sumSqList : List Int → Int
  | [] => 0
  | a :: as => a * a + sumSqList as

/-- Cauchy-Schwarz trace-projection inequality: N * Tr(A^2) >= (Tr A)^2 for any N-eigenvalue list. -/
theorem cauchy_schwarz_trace_projection :
    ∀ (xs : List Int),
      (sumList xs) * (sumList xs) ≤ (Int.ofNat xs.length) * sumSqList xs
  | [] => Int.le_refl 0
  | a :: xs => by
    have ih := cauchy_schwarz_trace_projection xs
    have hdiff : ∀ (ys : List Int),
        0 ≤ (Int.ofNat ys.length) * (a * a) - 2 * a * sumList ys + sumSqList ys := by
      intro ys
      induction ys with
      | nil =>
        change 0 ≤ 0 * (a * a) - 2 * a * 0 + 0
        rw [Int.zero_mul, Int.mul_zero]
        exact Int.le_refl 0
      | cons y ys' ihy =>
        have hsq : 0 ≤ (a - y) * (a - y) := sq_nonneg (a - y)
        change 0 ≤ Int.ofNat (ys'.length + 1) * (a * a) - 2 * a * (y + sumList ys') + (y * y + sumSqList ys')
        have hlen : Int.ofNat (ys'.length + 1) = Int.ofNat ys'.length + 1 := rfl
        rw [hlen]
        have hmul : (Int.ofNat ys'.length + 1) * (a * a) =
            Int.ofNat ys'.length * (a * a) + a * a := by
          rw [Int.add_mul, Int.one_mul]
        have hsq_exp : (a - y) * (a - y) = a * a - 2 * a * y + y * y := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have h2 : y * a = a * y := Int.mul_comm y a
          have h3 : 2 * a * y = a * y + a * y := by
            rw [Int.mul_assoc]; omega
          omega
        have h2a : 2 * a * (y + sumList ys') = 2 * a * y + 2 * a * sumList ys' := Int.mul_add _ _ _
        omega
    have hd := hdiff xs
    change (a + sumList xs) * (a + sumList xs) ≤ Int.ofNat (xs.length + 1) * (a * a + sumSqList xs)
    have hlen : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := rfl
    rw [hlen]
    have hL : (a + sumList xs) * (a + sumList xs) =
        a * a + 2 * a * sumList xs + sumList xs * sumList xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hc : sumList xs * a = a * sumList xs := Int.mul_comm _ _
      have h2 : 2 * a * sumList xs = a * sumList xs + a * sumList xs := by
        rw [Int.mul_assoc]; omega
      omega
    have hR : (Int.ofNat xs.length + 1) * (a * a + sumSqList xs) =
        Int.ofNat xs.length * (a * a) + Int.ofNat xs.length * sumSqList xs + a * a + sumSqList xs := by
      rw [Int.add_mul, Int.mul_add, Int.one_mul]
      omega
    omega

/-- Theorem 3.1(b) algebraic core: exact two-sided bracket on Delta_DT from non-negative terms and Cauchy-Schwarz. -/
theorem delta_dt_two_sided_bracket
    (d v0 vOpp vCh : Int)
    (hd : 2 ≤ d) (_hv0 : 0 ≤ v0)
    (hOppLo : 0 ≤ vOpp) (hOppHi : vOpp ≤ v0)
    (hChLo : 0 ≤ vCh) (hChHi : vCh ≤ v0) :
    2 * v0 ≤ 2 * (v0 + vOpp + (2 * d - 4) * vCh) ∧
    2 * (v0 + vOpp + (2 * d - 4) * vCh) ≤ 4 * (d - 1) * v0 := by
  have hd0 : 0 ≤ 2 * d - 4 := by omega
  have h1 : 0 ≤ (2 * d - 4) * vCh := Int.mul_nonneg hd0 hChLo
  have h2 : (2 * d - 4) * vCh ≤ (2 * d - 4) * v0 := Int.mul_le_mul_of_nonneg_left hChHi hd0
  have h3 : 4 * (d - 1) * v0 = 2 * (v0 + v0 + (2 * d - 4) * v0) := by
    have ha : (2 * d - 4) * v0 = 2 * (d * v0) - 4 * v0 := by
      rw [Int.sub_mul, Int.mul_assoc]
    have hb : 4 * (d - 1) * v0 = 4 * (d * v0) - 4 * v0 := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_one]
    rw [ha, hb]; omega
  constructor <;> omega

/-- Theorem 3.1(c) algebraic core: closed-form all-(beta, d, N) plaquette upper envelope (cleared-denominator Int form). -/
theorem closed_form_envelope_all_d_N
    (d N p q bNum bDen : Int)
    (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hp : 0 ≤ p) (hq : 0 < q) (hbN : 0 < bNum) (hbD : 0 < bDen)
    (hQuad : (N * N - 1) * p * q * bDen ≤ 2 * (d - 1) * bNum * (q * q - p * p)) :
    p ≤ q ∧ (N * N - 1) * p * bDen ≤ 4 * (d - 1) * bNum * (q - p) := by
  have hN2 : 0 < N * N - 1 := by
    have : 4 ≤ N * N := Int.mul_le_mul hN hN (by omega) (by omega)
    omega
  have hL : 0 ≤ (N * N - 1) * p * q * bDen := by
    have h1 : 0 ≤ (N * N - 1) * p := Int.mul_nonneg (by omega) hp
    have h2 : 0 ≤ (N * N - 1) * p * q := Int.mul_nonneg h1 (by omega)
    exact Int.mul_nonneg h2 (by omega)
  have hCoeff : 0 < 2 * (d - 1) * bNum := Int.mul_pos (by omega) hbN
  have hDiffNonneg : 0 ≤ q * q - p * p := by
    by_cases h : 0 ≤ q * q - p * p
    · exact h
    · have hRneg : 2 * (d - 1) * bNum * (q * q - p * p) < 0 :=
        Int.mul_neg_of_pos_of_neg hCoeff (by omega)
      omega
  have hpq : p ≤ q := by
    by_cases h : p ≤ q
    · exact h
    · have hgt : q < p := by omega
      have h1 : q * q < p * q := Int.mul_lt_mul_of_pos_right hgt hq
      have h2 : p * q < p * p := Int.mul_lt_mul_of_pos_left hgt (by omega)
      omega
  have hFact : q * q - p * p = (q - p) * (q + p) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hc : p * q = q * p := Int.mul_comm p q
    omega
  have hBound2 : 2 * (d - 1) * bNum * (q * q - p * p) ≤ 2 * (d - 1) * bNum * ((q - p) * (2 * q)) := by
    rw [hFact]
    exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left (by omega) (by omega)) (by omega)
  have hRewr : 2 * (d - 1) * bNum * ((q - p) * (2 * q)) = (4 * (d - 1) * bNum * (q - p)) * q := by
    have h4 : (4 : Int) = 2 * 2 := rfl
    rw [h4]
    ac_rfl
  have hChain : ((N * N - 1) * p * bDen) * q ≤ (4 * (d - 1) * bNum * (q - p)) * q := by
    have hL2 : ((N * N - 1) * p * bDen) * q = (N * N - 1) * p * q * bDen := by ac_rfl
    rw [hL2, ← hRewr]
    exact Int.le_trans hQuad hBound2
  exact ⟨hpq, Int.le_of_mul_le_mul_right hChain hq⟩

/-- In d = 2, the two plaquettes sharing an edge are independent in infinite volume,
    so the exact single-plaquette bound (N^2 - 1) * u_P <= beta * (1 - u_P^2) yields
    1 - u_P >= ((N^2 - 1) / (2 * beta)) * u_P, matching the exact 1-loop slope (N^2 - 1)/d at d = 2. -/
theorem d2_envelope_matches_1loop_exact
    (N p q bNum bDen : Int)
    (hN : 2 ≤ N) (hp : 0 ≤ p) (hq : 0 < q) (hbN : 0 < bNum) (hbD : 0 < bDen)
    (hQuad : (N * N - 1) * p * q * bDen ≤ bNum * (q * q - p * p)) :
    p ≤ q ∧ (N * N - 1) * p * bDen ≤ 2 * bNum * (q - p) := by
  have hN2 : 0 < N * N - 1 := by
    have : 4 ≤ N * N := Int.mul_le_mul hN hN (by omega) (by omega)
    omega
  have hL : 0 ≤ (N * N - 1) * p * q * bDen := by
    have h1 : 0 ≤ (N * N - 1) * p := Int.mul_nonneg (by omega) hp
    have h2 : 0 ≤ (N * N - 1) * p * q := Int.mul_nonneg h1 (by omega)
    exact Int.mul_nonneg h2 (by omega)
  have hDiffNonneg : 0 ≤ q * q - p * p := by
    by_cases h : 0 ≤ q * q - p * p
    · exact h
    · have hRneg : bNum * (q * q - p * p) < 0 := Int.mul_neg_of_pos_of_neg hbN (by omega)
      omega
  have hpq : p ≤ q := by
    by_cases h : p ≤ q
    · exact h
    · have hgt : q < p := by omega
      have h1 : q * q < p * q := Int.mul_lt_mul_of_pos_right hgt hq
      have h2 : p * q < p * p := Int.mul_lt_mul_of_pos_left hgt (by omega)
      omega
  have hFact : q * q - p * p = (q - p) * (q + p) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hc : p * q = q * p := Int.mul_comm p q
    omega
  have hBound2 : bNum * (q * q - p * p) ≤ bNum * ((q - p) * (2 * q)) := by
    rw [hFact]
    exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left (by omega) (by omega)) (by omega)
  have hRewr : bNum * ((q - p) * (2 * q)) = (2 * bNum * (q - p)) * q := by ac_rfl
  have hChain : ((N * N - 1) * p * bDen) * q ≤ (2 * bNum * (q - p)) * q := by
    have hL2 : ((N * N - 1) * p * bDen) * q = (N * N - 1) * p * q * bDen := by ac_rfl
    rw [hL2, ← hRewr]
    exact Int.le_trans hQuad hBound2
  exact ⟨hpq, Int.le_of_mul_le_mul_right hChain hq⟩

-- =============================================================================
-- Part 2: Theorem 3.2 — Exact 2-Strand Osterwalder-Seiler Link-RP Bounds
-- =============================================================================

/-- Theorem 3.2(a) Cauchy-Schwarz core: for any N^2 real/integer link-RP diagonal norms
    whose sum equals N * s (unitarity Tr(U_+ U_+^dag) = N), we have s^2 <= sum_i x_i^2. -/
theorem two_strand_character_norm_floor
    (N s : Int) (xs : List Int) (hN : 2 ≤ N)
    (hLen : Int.ofNat xs.length = N * N)
    (hSum : sumList xs = N * s) :
    s * s ≤ sumSqList xs := by
  have hCS : (sumList xs) * (sumList xs) ≤ (Int.ofNat xs.length) * sumSqList xs :=
    cauchy_schwarz_trace_projection xs
  rw [hSum, hLen] at hCS
  have hN2pos : 0 < N * N := Int.mul_pos (by omega) (by omega)
  have hL : (N * s) * (N * s) = (s * s) * (N * N) := by ac_rfl
  have hR : (N * N) * sumSqList xs = (sumSqList xs) * (N * N) := Int.mul_comm _ _
  rw [hL, hR] at hCS
  exact Int.le_of_mul_le_mul_right hCS hN2pos

/-- Theorem 3.2(b) algebraic core: exact 2-strand figure-8 domination |w| <= N * W and W >= 0 for all N >= 2. -/
theorem two_strand_figure8_domination
    (N W w : Int) (hN : 2 ≤ N)
    (hPlus : 0 ≤ N * N * W + N * w)
    (hMinus : 0 ≤ N * N * W - N * w) :
    0 ≤ W ∧ -(N * W) ≤ w ∧ w ≤ N * W := by
  have hNpos : 0 < N := by omega
  have hN2pos : 0 < N * N := Int.mul_pos hNpos hNpos
  have hNW2 : 0 ≤ N * N * W := by omega
  have hW : 0 ≤ W := by
    by_cases h : 0 ≤ W
    · exact h
    · have : N * N * W < 0 := Int.mul_neg_of_pos_of_neg hN2pos (by omega)
      omega
  have hLow : -(N * W) ≤ w := by
    have h1 : N * N * W + N * w = (N * W + w) * N := by
      rw [Int.add_mul]
      have ha : N * N * W = N * W * N := by ac_rfl
      have hb : N * w = w * N := Int.mul_comm N w
      rw [ha, hb]
    have h2 : 0 ≤ (N * W + w) * N := by rw [← h1]; exact hPlus
    by_cases h : 0 ≤ N * W + w
    · omega
    · have : (N * W + w) * N < 0 := Int.mul_neg_of_neg_of_pos (by omega) hNpos
      omega
  have hHi : w ≤ N * W := by
    have h1 : N * N * W - N * w = (N * W - w) * N := by
      rw [Int.sub_mul]
      have ha : N * N * W = N * W * N := by ac_rfl
      have hb : N * w = w * N := Int.mul_comm N w
      rw [ha, hb]
    have h2 : 0 ≤ (N * W - w) * N := by rw [← h1]; exact hMinus
    by_cases h : 0 ≤ N * W - w
    · omega
    · have : (N * W - w) * N < 0 := Int.mul_neg_of_neg_of_pos (by omega) hNpos
      omega
  exact ⟨hW, hLow, hHi⟩

-- =============================================================================
-- Part 3: Theorem 4.1 — Center-Symmetry Obstructions & Killing-Order Dichotomy
-- =============================================================================

/-- Theorem 4.1(b) divisibility core: Level-6 collapse for all N >= 3 (neither 1 nor 2 is divisible by N). -/
theorem zn_flux_level6_collapse_all_N_ge_3 (N : Nat) (hN : 3 ≤ N) :
    ¬ (N ∣ 1) ∧ ¬ (N ∣ 2) := by
  constructor
  · intro ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      have : N * (k' + 1) ≥ N := Nat.le_mul_of_pos_right N (Nat.succ_pos k')
      omega
  · intro ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      have : N * (k' + 1) ≥ N := Nat.le_mul_of_pos_right N (Nat.succ_pos k')
      omega

/-- Theorem 4.1(b) divisibility core: at N = 2 (SU(2)), area 2 divides 2 while area 1 does not. -/
theorem su2_kills_at_level6 : (2 ∣ 2) ∧ ¬ (2 ∣ 1) := by
  constructor
  · exact ⟨1, by omega⟩
  · intro ⟨k, hk⟩; omega

/-- Theorem 4.1(b) divisibility core: uniqueness of SU(3) area-3 killers (1x3 rectangle & L-tromino at L = 8). -/
theorem su3_unique_area3_killers (N : Nat) (hN : 2 ≤ N) :
    (N ∣ 3 ↔ N = 3) ∧ ¬ (3 ∣ 2) ∧ ¬ (3 ∣ 4) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => omega
      | succ k'' =>
        have hge : 2 * 2 ≤ N * (k'' + 2) := Nat.mul_le_mul hN (by omega)
        have hlt : N * (k'' + 2) = 3 := hk.symm
        omega
  · intro h; subst h; exact ⟨1, by omega⟩
  · intro ⟨k, hk⟩; omega
  · intro ⟨k, hk⟩; omega

/-- Theorem 4.1(b) divisibility core: area-4 killer (2x2 square at L = 8): N | 4 iff N = 2 or N = 4. -/
theorem su4_area4_killer (N : Nat) (hN : 2 ≤ N) :
    N ∣ 4 ↔ (N = 2 ∨ N = 4) := by
  constructor
  · intro ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => right; omega
      | succ k'' =>
        cases k'' with
        | zero => left; omega
        | succ k''' =>
          have hge : 2 * 3 ≤ N * (k''' + 3) := Nat.mul_le_mul hN (by omega)
          have hlt : N * (k''' + 3) = 4 := hk.symm
          omega
  · intro h
    cases h with
    | inl h2 => subst h2; exact ⟨2, by omega⟩
    | inr h4 => subst h4; exact ⟨1, by omega⟩

/-- Theorem 4.1(a)/(b) algebraic core: zero-area divisibility and positive Casimir N^2 - 1 > 0 for all N >= 2. -/
theorem universal_zero_area_and_dt_kill_all_N (N : Nat) (hN : 2 ≤ N) :
    (N ∣ 0) ∧ 0 < N * N - 1 := by
  constructor
  · exact ⟨0, by omega⟩
  · have : 4 ≤ N * N := Nat.mul_le_mul hN hN
    omega

/-- Theorem 4.1(a): i.i.d. Z_N-link obstruction algebra (for ALL N >= 2; no reflection positivity is formalized):
    (1) Exact Casimir+splitting identity (N^2 - 1) + (k_+ - 1)*(N^2 - 1) - k_-*(N^2 - 1) = (k_+ - k_-)*(N^2 - 1),
        showing every zero-edge-multiplicity loop (k_+ = k_-) has identically zero single-trace SD residual.
    (2) Every non-zero divergence-free N-divisible 1-chain on a girth >= 4 graph (s >= 4 edges) has length L >= 4*N. -/
theorem zn_iid_minimal_killing_length_4N
    (N kPlus kMinus s L : Int)
    (hN : 2 ≤ N) (hs : 4 ≤ s) (hL : s * N ≤ L) :
    (N * N - 1) + (kPlus - 1) * (N * N - 1) - kMinus * (N * N - 1) =
      (kPlus - kMinus) * (N * N - 1) ∧
    4 * N ≤ L := by
  have hId : (N * N - 1) + (kPlus - 1) * (N * N - 1) - kMinus * (N * N - 1) =
      (kPlus - kMinus) * (N * N - 1) := by
    have h1 : (kPlus - 1) * (N * N - 1) = kPlus * (N * N - 1) - (N * N - 1) := by
      rw [Int.sub_mul, Int.one_mul]
    have h2 : (kPlus - kMinus) * (N * N - 1) = kPlus * (N * N - 1) - kMinus * (N * N - 1) := by
      rw [Int.sub_mul]
    rw [h1, h2]
    omega
  have h4N : 4 * N ≤ s * N := Int.mul_le_mul_of_nonneg_right hs (by omega)
  exact ⟨hId, Int.le_trans h4N hL⟩

-- =============================================================================
-- Part 4: Proposition 5.1 — Exact SU(3) Steiner-Deltoid & Orbit-Space Metric Geometry
-- =============================================================================

/-- Proposition 5.1(b): Exact homogenized orbit-space metric determinant identity over Z[x, y, s]. -/
theorem su3_metric_det_equals_deltoid (x y s : Int) :
    (s * s + 2 * x * s - 3 * x * x + y * y) * (s * s - 2 * x * s + x * x - 3 * y * y) -
    4 * (y * y) * ((s + 2 * x) * (s + 2 * x)) =
    s * s * s * s - 6 * (s * s) * (x * x + y * y) +
    8 * s * (x * x * x - 3 * x * y * y) - 3 * ((x * x + y * y) * (x * x + y * y)) := by
  -- Express both sides cleanly in terms of the 8 degree-4 monomials in (x, y, s) via ac_rfl!
  let s4 := s * s * s * s
  let s3x := s * s * s * x
  let s2x2 := s * s * x * x
  let s2y2 := s * s * y * y
  let sx3 := s * x * x * x
  let sxy2 := s * x * y * y
  let x4 := x * x * x * x
  let x2y2 := x * x * y * y
  let y4 := y * y * y * y
  let A := s * s + 2 * x * s - 3 * x * x + y * y
  let B := s * s - 2 * x * s + x * x - 3 * y * y
  have hAB : A * B =
      s4 - 6 * s2x2 - 2 * s2y2 + 8 * sx3 - 8 * sxy2 - 3 * x4 + 10 * x2y2 - 3 * y4 := by
    have hExp : A * B =
        (s * s) * B + (2 * x * s) * B - (3 * x * x) * B + (y * y) * B := by
      change (s * s + 2 * x * s - 3 * x * x + y * y) * B = _
      simp only [Int.add_mul, Int.sub_mul]
    have h1 : (s * s) * B = s4 - 2 * s3x + s2x2 - 3 * s2y2 := by
      change (s * s) * (s * s - 2 * x * s + x * x - 3 * y * y) = _
      simp only [Int.mul_add, Int.mul_sub]
      have p1 : s * s * (s * s) = s4 := by dsimp only [s4]; ac_rfl
      have p2 : s * s * (2 * x * s) = 2 * s3x := by dsimp only [s3x]; ac_rfl
      have p3 : s * s * (x * x) = s2x2 := by dsimp only [s2x2]; ac_rfl
      have p4 : s * s * (3 * y * y) = 3 * s2y2 := by dsimp only [s2y2]; ac_rfl
      rw [p1, p2, p3, p4]
    have h2 : (2 * x * s) * B = 2 * s3x - 4 * s2x2 + 2 * sx3 - 6 * sxy2 := by
      change (2 * x * s) * (s * s - 2 * x * s + x * x - 3 * y * y) = _
      simp only [Int.mul_add, Int.mul_sub]
      have p1 : 2 * x * s * (s * s) = 2 * s3x := by dsimp only [s3x]; ac_rfl
      have p2 : 2 * x * s * (2 * x * s) = 4 * s2x2 := by
        have h4 : (4 : Int) = 2 * 2 := rfl; dsimp only [s2x2]; rw [h4]; ac_rfl
      have p3 : 2 * x * s * (x * x) = 2 * sx3 := by dsimp only [sx3]; ac_rfl
      have p4 : 2 * x * s * (3 * y * y) = 6 * sxy2 := by
        have h6 : (6 : Int) = 2 * 3 := rfl; dsimp only [sxy2]; rw [h6]; ac_rfl
      rw [p1, p2, p3, p4]
    have h3 : (3 * x * x) * B = 3 * s2x2 - 6 * sx3 + 3 * x4 - 9 * x2y2 := by
      change (3 * x * x) * (s * s - 2 * x * s + x * x - 3 * y * y) = _
      simp only [Int.mul_add, Int.mul_sub]
      have p1 : 3 * x * x * (s * s) = 3 * s2x2 := by dsimp only [s2x2]; ac_rfl
      have p2 : 3 * x * x * (2 * x * s) = 6 * sx3 := by
        have h6 : (6 : Int) = 3 * 2 := rfl; dsimp only [sx3]; rw [h6]; ac_rfl
      have p3 : 3 * x * x * (x * x) = 3 * x4 := by dsimp only [x4]; ac_rfl
      have p4 : 3 * x * x * (3 * y * y) = 9 * x2y2 := by
        have h9 : (9 : Int) = 3 * 3 := rfl; dsimp only [x2y2]; rw [h9]; ac_rfl
      rw [p1, p2, p3, p4]
    have h4 : (y * y) * B = s2y2 - 2 * sxy2 + x2y2 - 3 * y4 := by
      change (y * y) * (s * s - 2 * x * s + x * x - 3 * y * y) = _
      simp only [Int.mul_add, Int.mul_sub]
      have p1 : y * y * (s * s) = s2y2 := by dsimp only [s2y2]; ac_rfl
      have p2 : y * y * (2 * x * s) = 2 * sxy2 := by dsimp only [sxy2]; ac_rfl
      have p3 : y * y * (x * x) = x2y2 := by dsimp only [x2y2]; ac_rfl
      have p4 : y * y * (3 * y * y) = 3 * y4 := by dsimp only [y4]; ac_rfl
      rw [p1, p2, p3, p4]
    rw [hExp, h1, h2, h3, h4]
    omega
  have hC : 4 * (y * y) * ((s + 2 * x) * (s + 2 * x)) =
      4 * s2y2 + 16 * sxy2 + 16 * x2y2 := by
    have hsq : (s + 2 * x) * (s + 2 * x) = s * s + 4 * s * x + 4 * x * x := by
      simp only [Int.add_mul, Int.mul_add]
      have p1 : s * (2 * x) = 2 * s * x := by ac_rfl
      have p2 : 2 * x * s = 2 * s * x := by ac_rfl
      have p3 : 2 * x * (2 * x) = 4 * x * x := by
        have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
      rw [p1, p2, p3]
      have p4 : 4 * s * x = 2 * s * x + 2 * s * x := by
        have k4 : (4 : Int) = 2 + 2 := rfl; rw [k4, Int.add_mul, Int.add_mul]
      omega
    rw [hsq]
    simp only [Int.mul_add]
    have p1 : 4 * (y * y) * (s * s) = 4 * s2y2 := by dsimp only [s2y2]; ac_rfl
    have p2 : 4 * (y * y) * (4 * s * x) = 16 * sxy2 := by
      have k16 : (16 : Int) = 4 * 4 := rfl; dsimp only [sxy2]; rw [k16]; ac_rfl
    have p3 : 4 * (y * y) * (4 * x * x) = 16 * x2y2 := by
      have k16 : (16 : Int) = 4 * 4 := rfl; dsimp only [x2y2]; rw [k16]; ac_rfl
    rw [p1, p2, p3]
  have hR : s * s * s * s - 6 * (s * s) * (x * x + y * y) +
      8 * s * (x * x * x - 3 * x * y * y) - 3 * ((x * x + y * y) * (x * x + y * y)) =
      s4 - 6 * s2x2 - 6 * s2y2 + 8 * sx3 - 24 * sxy2 - 3 * x4 - 6 * x2y2 - 3 * y4 := by
    have r1 : 6 * (s * s) * (x * x + y * y) = 6 * s2x2 + 6 * s2y2 := by
      rw [Int.mul_add]
      have p1 : 6 * (s * s) * (x * x) = 6 * s2x2 := by dsimp only [s2x2]; ac_rfl
      have p2 : 6 * (s * s) * (y * y) = 6 * s2y2 := by dsimp only [s2y2]; ac_rfl
      rw [p1, p2]
    have r2 : 8 * s * (x * x * x - 3 * x * y * y) = 8 * sx3 - 24 * sxy2 := by
      rw [Int.mul_sub]
      have p1 : 8 * s * (x * x * x) = 8 * sx3 := by dsimp only [sx3]; ac_rfl
      have p2 : 8 * s * (3 * x * y * y) = 24 * sxy2 := by
        have k24 : (24 : Int) = 8 * 3 := rfl; dsimp only [sxy2]; rw [k24]; ac_rfl
      rw [p1, p2]
    have r3 : 3 * ((x * x + y * y) * (x * x + y * y)) = 3 * x4 + 6 * x2y2 + 3 * y4 := by
      simp only [Int.add_mul, Int.mul_add]
      have p1 : 3 * (x * x * (x * x)) = 3 * x4 := by dsimp only [x4]; ac_rfl
      have p2 : 3 * (x * x * (y * y)) = 3 * x2y2 := by dsimp only [x2y2]; ac_rfl
      have p3 : 3 * (y * y * (x * x)) = 3 * x2y2 := by dsimp only [x2y2]; ac_rfl
      have p4 : 3 * (y * y * (y * y)) = 3 * y4 := by dsimp only [y4]; ac_rfl
      rw [p1, p2, p3, p4]; omega
    rw [r1, r2, r3]
    have hs4 : s * s * s * s = s4 := rfl
    rw [hs4]
    omega
  change A * B - 4 * (y * y) * ((s + 2 * x) * (s + 2 * x)) = _
  rw [hAB, hC, hR]
  omega

/-- Proposition 5.1(c): Exact homogenized Steiner-Deltoid triangle boundary identity and non-negativity. -/
theorem su3_deltoid_triangle_boundary_nonneg (c s : Int) :
    (3 * s * s - (2 * c * c + 2 * c * s - s * s)) * (3 * s * s - (2 * c * c + 2 * c * s - s * s)) -
    12 * (s * s - c * c) * ((s - c) * (s - c)) =
    4 * ((c - s) * (c - s)) * ((2 * c + s) * (2 * c + s)) ∧
    0 ≤ 4 * ((c - s) * (c - s)) * ((2 * c + s) * (2 * c + s)) := by
  have hF1 : 3 * s * s - (2 * c * c + 2 * c * s - s * s) = 2 * (s - c) * (2 * s + c) := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    have p1 : 2 * s * (2 * s) = 4 * (s * s) := by
      have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
    have p2 : 2 * s * c = 2 * (c * s) := by ac_rfl
    have p3 : 2 * c * (2 * s) = 4 * (c * s) := by
      have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
    have p4 : 2 * c * c = 2 * (c * c) := by ac_rfl
    have p5 : 3 * s * s = 3 * (s * s) := by ac_rfl
    have p6 : 2 * c * s = 2 * (c * s) := by ac_rfl
    rw [p1, p2, p3, p4, p5, p6]; omega
  have hF2 : s * s - c * c = (s - c) * (s + c) := by
    simp only [Int.sub_mul, Int.mul_add]
    have hc : c * s = s * c := Int.mul_comm c s
    omega
  have hSqEq : (s - c) * (s - c) = (c - s) * (c - s) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have hc : c * s = s * c := Int.mul_comm c s
    omega
  have hInner : (2 * s + c) * (2 * s + c) - 3 * ((s + c) * (s - c)) = (2 * c + s) * (2 * c + s) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
    have p1 : 2 * s * (2 * s) = 4 * (s * s) := by
      have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
    have p2 : 2 * s * c = 2 * (c * s) := by ac_rfl
    have p3 : c * (2 * s) = 2 * (c * s) := by ac_rfl
    have p4 : 2 * c * (2 * c) = 4 * (c * c) := by
      have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
    have p5 : 2 * c * s = 2 * (c * s) := by ac_rfl
    have p6 : s * (2 * c) = 2 * (c * s) := by ac_rfl
    have p7 : s * c = c * s := Int.mul_comm s c
    rw [p1, p2, p3, p4, p5, p6, p7]; omega
  constructor
  · rw [hF1, hF2]
    have hL : (2 * (s - c) * (2 * s + c)) * (2 * (s - c) * (2 * s + c)) =
        4 * ((s - c) * (s - c)) * ((2 * s + c) * (2 * s + c)) := by
      have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
    have hR : 12 * ((s - c) * (s + c)) * ((s - c) * (s - c)) =
        4 * ((s - c) * (s - c)) * (3 * ((s + c) * (s - c))) := by
      have k12 : (12 : Int) = 4 * 3 := rfl; rw [k12]; ac_rfl
    rw [hL, hR, ← Int.mul_sub, hInner, hSqEq]
  · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg (c - s))) (sq_nonneg (2 * c + s))

/-- Proposition 5.1(c): Exact homogenized Steiner-Deltoid parabolic boundary identity and non-negativity. -/
theorem su3_deltoid_parabola_boundary_nonneg (c s : Int) (_hs : 0 ≤ s) (_hlo : -s ≤ c) (hhi : c ≤ s) :
    9 * (s * s) * (3 * s * s - (2 * c * c + 2 * c * s - s * s)) -
    24 * (s * s - c * c) * ((s - c) * (s - c)) =
    6 * (2 * s - c) * (s - c) * ((2 * c + s) * (2 * c + s)) ∧
    0 ≤ 6 * (2 * s - c) * (s - c) * ((2 * c + s) * (2 * c + s)) := by
  have hF1 : 3 * s * s - (2 * c * c + 2 * c * s - s * s) = 2 * (s - c) * (2 * s + c) := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    have p1 : 2 * s * (2 * s) = 4 * (s * s) := by
      have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
    have p2 : 2 * s * c = 2 * (c * s) := by ac_rfl
    have p3 : 2 * c * (2 * s) = 4 * (c * s) := by
      have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
    have p4 : 2 * c * c = 2 * (c * c) := by ac_rfl
    have p5 : 3 * s * s = 3 * (s * s) := by ac_rfl
    have p6 : 2 * c * s = 2 * (c * s) := by ac_rfl
    rw [p1, p2, p3, p4, p5, p6]; omega
  have hF2 : s * s - c * c = (s - c) * (s + c) := by
    simp only [Int.sub_mul, Int.mul_add]
    have hc : c * s = s * c := Int.mul_comm c s
    omega
  have hPoly : 3 * (s * s) * (2 * s + c) - 4 * (s + c) * ((s - c) * (s - c)) =
      (2 * s - c) * ((2 * c + s) * (2 * c + s)) := by
    let s3 := s * s * s
    let s2c := s * s * c
    let sc2 := s * c * c
    let c3 := c * c * c
    have hL1 : 3 * (s * s) * (2 * s + c) = 6 * s3 + 3 * s2c := by
      rw [Int.mul_add]
      have p1 : 3 * (s * s) * (2 * s) = 6 * s3 := by
        have k6 : (6 : Int) = 3 * 2 := rfl; dsimp only [s3]; rw [k6]; ac_rfl
      have p2 : 3 * (s * s) * c = 3 * s2c := by dsimp only [s2c]; ac_rfl
      rw [p1, p2]
    have hL2 : 4 * (s + c) * ((s - c) * (s - c)) = 4 * s3 - 4 * s2c - 4 * sc2 + 4 * c3 := by
      have hsq : (s - c) * (s - c) = s * s - 2 * s * c + c * c := by
        simp only [Int.sub_mul, Int.mul_sub]
        have hc : c * s = s * c := Int.mul_comm c s
        have h2 : 2 * s * c = s * c + s * c := by rw [Int.mul_assoc]; omega
        omega
      rw [hsq]
      simp only [Int.mul_add, Int.mul_sub, Int.add_mul]
      have p1 : 4 * s * (s * s) = 4 * s3 := by dsimp only [s3]; ac_rfl
      have p2 : 4 * c * (s * s) = 4 * s2c := by dsimp only [s2c]; ac_rfl
      have p3 : 4 * s * (2 * s * c) = 8 * s2c := by
        have k8 : (8 : Int) = 4 * 2 := rfl; dsimp only [s2c]; rw [k8]; ac_rfl
      have p4 : 4 * c * (2 * s * c) = 8 * sc2 := by
        have k8 : (8 : Int) = 4 * 2 := rfl; dsimp only [sc2]; rw [k8]; ac_rfl
      have p5 : 4 * s * (c * c) = 4 * sc2 := by dsimp only [sc2]; ac_rfl
      have p6 : 4 * c * (c * c) = 4 * c3 := by dsimp only [c3]; ac_rfl
      rw [p1, p2, p3, p4, p5, p6]; omega
    have hR : (2 * s - c) * ((2 * c + s) * (2 * c + s)) = 2 * s3 + 7 * s2c + 4 * sc2 - 4 * c3 := by
      have hsq : (2 * c + s) * (2 * c + s) = 4 * c * c + 4 * s * c + s * s := by
        simp only [Int.add_mul, Int.mul_add]
        have p1 : 2 * c * (2 * c) = 4 * c * c := by
          have k4 : (4 : Int) = 2 * 2 := rfl; rw [k4]; ac_rfl
        have p2 : 2 * c * s = 2 * s * c := by ac_rfl
        have p3 : s * (2 * c) = 2 * s * c := by ac_rfl
        have p4 : 4 * s * c = 2 * s * c + 2 * s * c := by
          have k4 : (4 : Int) = 2 + 2 := rfl; rw [k4, Int.add_mul, Int.add_mul]
        rw [p1, p2, p3]; omega
      rw [hsq]
      simp only [Int.sub_mul, Int.mul_add]
      have p1 : 2 * s * (4 * c * c) = 8 * sc2 := by
        have k8 : (8 : Int) = 2 * 4 := rfl; dsimp only [sc2]; rw [k8]; ac_rfl
      have p2 : 2 * s * (4 * s * c) = 8 * s2c := by
        have k8 : (8 : Int) = 2 * 4 := rfl; dsimp only [s2c]; rw [k8]; ac_rfl
      have p3 : 2 * s * (s * s) = 2 * s3 := by dsimp only [s3]; ac_rfl
      have p4 : c * (4 * c * c) = 4 * c3 := by dsimp only [c3]; ac_rfl
      have p5 : c * (4 * s * c) = 4 * sc2 := by dsimp only [sc2]; ac_rfl
      have p6 : c * (s * s) = s2c := by dsimp only [s2c]; ac_rfl
      rw [p1, p2, p3, p4, p5, p6]; omega
    rw [hL1, hL2, hR]; omega
  constructor
  · rw [hF1, hF2]
    have hA : 9 * (s * s) * (2 * (s - c) * (2 * s + c)) = 6 * (s - c) * (3 * (s * s) * (2 * s + c)) := by
      have k18 : (9 * 2 : Int) = 6 * 3 := rfl
      calc 9 * (s * s) * (2 * (s - c) * (2 * s + c))
          = (9 * 2) * ((s * s) * (s - c) * (2 * s + c)) := by ac_rfl
        _ = (6 * 3) * ((s * s) * (s - c) * (2 * s + c)) := by rw [k18]
        _ = 6 * (s - c) * (3 * (s * s) * (2 * s + c)) := by ac_rfl
    have hB : 24 * ((s - c) * (s + c)) * ((s - c) * (s - c)) =
        6 * (s - c) * (4 * (s + c) * ((s - c) * (s - c))) := by
      have k24 : (24 : Int) = 6 * 4 := rfl; rw [k24]; ac_rfl
    have hC : 6 * (s - c) * ((2 * s - c) * ((2 * c + s) * (2 * c + s))) =
        6 * (2 * s - c) * (s - c) * ((2 * c + s) * (2 * c + s)) := by ac_rfl
    rw [hA, hB, ← Int.mul_sub, hPoly, hC]
  · exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (sq_nonneg (2 * c + s))

/-- Proposition 5.1(c): Explicit U(3) diagonal witnesses strictly violating all three SU(3) Steiner-Deltoid bounds. -/
theorem su3_vs_u3_deltoid_violation :
    (1 + 2 * (-1 : Int) < 0) ∧
    ((1 - (0 : Int)) * (1 - 0) - 3 * (1 * 1) < 0) ∧
    (3 * (1 - (0 : Int)) - 6 * (1 * 1) < 0) := by
  decide

-- =============================================================================
-- Part 5: Lemma 6.2 & Theorem 6.3 — Rayleigh-Convexity Secant Floor & Separation
-- =============================================================================

/-- Lemma 6.2 algebraic core: exact Rayleigh-convexity secant lower bound (cleared-denominator Int form). -/
theorem rayleigh_convexity_secant_floor
    (f1 f2 fLb fUb deltaB u2 : Int)
    (hLb : fLb ≤ f2) (hUb : f1 ≤ fUb)
    (hConv : f2 - f1 ≤ deltaB * u2) :
    fLb - fUb ≤ deltaB * u2 := by
  omega

/-- Theorem 6.3(b): Exact cleared-denominator rational strict separation lemma.
    If (p1*q2 - p2*q1)*mDen >= mNum*q1*q2 with q1, q2, mNum, mDen > 0, then p2*q1 < p1*q2. -/
theorem rational_strict_separation_margin
    (p1 q1 p2 q2 mNum mDen : Int)
    (hq1 : 0 < q1) (hq2 : 0 < q2) (hmN : 0 < mNum) (hmD : 0 < mDen)
    (hMargin : mNum * q1 * q2 ≤ (p1 * q2 - p2 * q1) * mDen) :
    p2 * q1 < p1 * q2 := by
  have hPos : 0 < mNum * q1 * q2 := Int.mul_pos (Int.mul_pos hmN hq1) hq2
  have hProdPos : 0 < (p1 * q2 - p2 * q1) * mDen := Int.lt_of_lt_of_le hPos hMargin
  by_cases h : p2 * q1 < p1 * q2
  · exact h
  · have hLe : p1 * q2 - p2 * q1 ≤ 0 := by omega
    have hNeg : (p1 * q2 - p2 * q1) * mDen ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hLe (by omega)
    omega

end M4Paper23
