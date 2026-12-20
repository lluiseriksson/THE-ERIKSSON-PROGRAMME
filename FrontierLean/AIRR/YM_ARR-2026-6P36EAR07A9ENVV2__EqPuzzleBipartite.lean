/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6P36EAR07A9ENVV2/
  Paper: Antiblocking polar duals and Mahler products of symmetric slices of the bipartite subgraph polytope
  Source: papers/2026/12/6P/ARR-2026-6P36EAR07A9ENVV2/src/lean/EqPuzzleBipartite.lean (2026-12-20)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Lean 4 (v4.36.0, core library only, no Mathlib) companion to
  "Antiblocking polar duals and Mahler products of symmetric slices of the
  bipartite subgraph polytope" (Lluis Eriksson).

  SCOPE (stated honestly).  Lean core has no polytopes, volumes, limits or
  spectra, so this file does NOT formalise any theorem of the paper as a
  geometric statement.  It certifies three kinds of facts used in the proofs:
    (A) finite combinatorial statements checked by kernel evaluation
        (`decide +kernel`, no `native_decide`, no `ofReduceBool`):
        the Petersen inequality over all 1024 two-colourings, and the
        cut-pair lattice lemma together with MaxCut = 6t for C_n(1,2),
        n = 5, 9, 13, over all colourings;
    (B) universally quantified integer lemmas used verbatim in proofs:
        the integer program behind MaxCut(C_{4t+1}(1,2)) = 6t, the case
        analysis showing the OC corner lies in OC for every t >= 1, and the
        feasibility of the uniform point (g-1)/g;
    (C) cross-multiplied rational identities and inequalities (areas,
        Mahler products, gap values) appearing in the statements.
-/

namespace EqPuzzleBipartite

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hm
    exact hm

private theorem mul_const_mid (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc a b c, Int.mul_comm a b, Int.mul_assoc b a c]

-- ==========================================================================
-- (A) Finite combinatorial certificates (kernel evaluation)
-- ==========================================================================

/-- Colour of vertex `i` in the colouring encoded by the bits of `c`. -/
def bit (c i : Nat) : Nat := (c >>> i) % 2

/-- 1 if the edge `uv` is cut by colouring `c`, else 0. -/
def cutE (c u v : Nat) : Nat := if bit c u = bit c v then 0 else 1

/-- `allBelow p n = true` iff `p c = true` for every `c < n`. -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_spec (p : Nat → Bool) : ∀ n, allBelow p n = true → ∀ c, c < n → p c = true := by
  intro n
  induction n with
  | zero => intro _ c hc; exact absurd hc (Nat.not_lt_zero c)
  | succ n ih =>
    intro h c hc
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
    · exact ih h.2 c hlt
    · subst heq; exact h.1

/-- Petersen graph: outer 5-cycle on 0..4, spokes i -- 5+i, inner pentagram 5+i -- 5+(i+2). -/
def outerCut (c : Nat) : Nat := cutE c 0 1 + cutE c 1 2 + cutE c 2 3 + cutE c 3 4 + cutE c 4 0
def spokeCut (c : Nat) : Nat := cutE c 0 5 + cutE c 1 6 + cutE c 2 7 + cutE c 3 8 + cutE c 4 9
def innerCut (c : Nat) : Nat := cutE c 5 7 + cutE c 6 8 + cutE c 7 9 + cutE c 8 5 + cutE c 9 6

def petersenOk (c : Nat) : Bool :=
  decide (outerCut c + 2 * spokeCut c + innerCut c ≤ 16) &&
  !(spokeCut c == 5 && outerCut c == 4 && innerCut c == 4)

theorem petersen_all_colourings : allBelow petersenOk 1024 = true := by decide +kernel

/-- Theorem 3(a), cut level: every 2-colouring of the Petersen graph satisfies
    c_out + 2 c_spk + c_inn <= 16.  Since every bipartite edge set lies in a cut
    and the coefficients are nonnegative, the inequality holds on BIP(Petersen). -/
theorem petersen_cut_inequality (c : Nat) (hc : c < 1024) :
    outerCut c + 2 * spokeCut c + innerCut c ≤ 16 := by
  have h := allBelow_spec petersenOk 1024 petersen_all_colourings c hc
  simp only [petersenOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- The bound is attained by cuts of each orbit type (4,5,2), (2,5,4), (4,4,4) (all with value 16). -/
theorem petersen_tight_examples :
    (outerCut 124 = 2 ∧ spokeCut 124 = 5 ∧ innerCut 124 = 4) ∧
    (outerCut 116 = 4 ∧ spokeCut 116 = 4 ∧ innerCut 116 = 4) ∧
    (outerCut 186 = 4 ∧ spokeCut 186 = 5 ∧ innerCut 186 = 2) := by decide +kernel

/-- Circulant C_n(1,2): cut counts of the step-`s` edges {i, i+s}. -/
def stepCut (n s c : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => cutE c i ((i + s) % n) + stepCut n s c i

def c1 (n c : Nat) : Nat := stepCut n 1 c n
def c2 (n c : Nat) : Nat := stepCut n 2 c n

/-- Lemma 3.1 (necessity part) and the bound c1 + c2 <= bound, for one colouring. -/
def circOk (n bound c : Nat) : Bool :=
  c1 n c % 2 == 0 && c2 n c % 2 == 0 && decide (c2 n c ≤ 2 * c1 n c) &&
  decide (2 * c1 n c + c2 n c ≤ 2 * n) && decide (c1 n c + c2 n c ≤ bound)

theorem circulant_c5_all : allBelow (circOk 5 6) 32 = true := by decide +kernel
theorem circulant_c9_all : allBelow (circOk 9 12) 512 = true := by decide +kernel
theorem circulant_c13_all : allBelow (circOk 13 18) 8192 = true := by decide +kernel

/-- Witnesses (0011)^t 1 attaining c1 + c2 = 6t for t = 1, 2, 3, so MaxCut(C_{4t+1}(1,2)) = 6t there. -/
theorem circulant_maxcut_witnesses :
    c1 5 0b11100 + c2 5 0b11100 = 6 ∧
    c1 9 0b111001100 + c2 9 0b111001100 = 12 ∧
    c1 13 0b1110011001100 + c2 13 0b1110011001100 = 18 := by decide +kernel

-- ==========================================================================
-- (B) Universally quantified integer lemmas used in the proofs
-- ==========================================================================

/-- Integer program of Lemma 3.1 for n = 4t+1: with c1 = 2a, c2 = 2b,
    2c1 + c2 <= 2n and c2 <= 2 c1 force c1 + c2 <= 6t. -/
theorem circulant_lattice_bound (a b t : Nat) (h1 : 2 * a + b ≤ 4 * t + 1) (h2 : b ≤ 2 * a) :
    a + b ≤ 3 * t := by
  omega

/-- Lemma 3.3: for every odd cycle of C_{4t+1}(1,2) with a1 step-1 and a2 step-2 edges,
    one of the four listed cases holds; in each case (2t-1) a1 + a2 >= 4t-1, i.e. the
    point (2t/(4t-1), (4t-2)/(4t-1)) satisfies the odd-cycle inequality of that cycle. -/
theorem circulant_corner_in_oc (t a1 a2 : Int) (ht : 1 ≤ t)
    (h : (2 ≤ a1 ∧ 1 ≤ a2) ∨ (a1 = 0 ∧ a2 = 4 * t + 1) ∨ (a1 = 4 * t + 1 ∧ a2 = 0) ∨
      (a1 = 1 ∧ 2 * t ≤ a2)) :
    4 * t - 1 ≤ (2 * t - 1) * a1 + a2 := by
  have hp : 0 ≤ 2 * t - 1 := by omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm : (2 * t - 1) * 2 ≤ (2 * t - 1) * a1 := Int.mul_le_mul_of_nonneg_left h1 hp
    omega
  · subst h1; subst h2; simp; omega
  · subst h2
    have hm : 1 * a1 ≤ (2 * t - 1) * a1 := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · subst h1; omega

/-- Ramanujan slope: d^2 - 4(d-1) = (d-2)^2 > 0 for every d >= 3, i.e. 2 sqrt(d-1) < d. -/
theorem ramanujan_slope_positive (d : Int) (hd : 3 ≤ d) :
    (d * d - 4 * (d - 1) = (d - 2) * (d - 2)) ∧ (0 < (d - 2) * (d - 2)) := by
  have h1 : (d - 2) * (d - 2) = d * d - 4 * d + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hpos : 0 < (d - 2) * (d - 2) := Int.mul_pos (by omega) (by omega)
  exact ⟨by rw [h1]; omega, hpos⟩

-- ==========================================================================
-- (C) Rational identities and inequalities appearing in the statements
-- ==========================================================================

/-- K_4: 6! Vol = 400, 6! Vol* = 25/8, 400 * (25/8) / 720 = 125/72; 41 bipartite of 64 subsets. -/
theorem k4_mahler_arithmetic :
    (400 * 25 * 72 = 8 * 720 * 125) ∧ (41 + 23 = 64) := by
  exact ⟨by omega, by omega⟩

/-- Hoffman-Singleton: MaxCut <= |E|/2 + 3n/4 = 125 is attained; EB = 50, EB_OC = 175/5 = 35, ratio 10/7. -/
theorem hoffman_singleton_gap_arithmetic :
    (2 * 175 + 50 * 3 = 4 * 125) ∧ (175 - 125 = 50) ∧ (35 * 5 = 175) ∧ (50 * 7 = 35 * 10) := by
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Paley P_9 = K_3 x K_3 (18 edges, MaxCut 12, EB = EB_OC = 6), P_13 (39, 26, 13, 13),
    P_17 (68 edges, MaxCut 44, EB 24, EB_OC 68/3, ratio 18/17). -/
theorem paley_small_cases :
    (9 * 8 = 4 * 18) ∧ (18 - 12 = 6) ∧ (18 = 3 * 6) ∧
    (13 * 12 = 4 * 39) ∧ (39 - 26 = 13) ∧ (39 = 3 * 13) ∧
    (17 * 16 = 4 * 68) ∧ (68 - 44 = 24) ∧ (24 * 3 * 17 = 68 * 18) := by
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- K_5 = C_5(1,2): MaxCut 6, OC value 20/3, EB = 4, EB_OC = 10/3, ratio 6/5. -/
theorem k5_gap_arithmetic :
    (6 * 3 * 10 = 20 * 9) ∧ (10 - 6 = 4) ∧ (4 * 3 * 5 = 10 * 6) := by
  exact ⟨by omega, by omega, by omega⟩

/-- Rational C^1 Turan-Dome Limit Integral Identities:
    Area = 1/4 + 1/6 = 5/12, Dual Area = 1/2 + 11/12 = 17/12, 2!*M_AB = 2*(5/12)*(17/12) = 85/72. -/
theorem turan_dome_rational_c1_limit_identities :
    (3 + 2 = 5) ∧ (6 + 11 = 17) ∧ (2 * 5 * 17 * 72 = 12 * 12 * 85) ∧ (10 * 8 < 85) := by
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Odd-k = 2m+1 Turan-dome area strictly decreasing to 5/12 for all m >= 1:
    5*(m+1)/(6*(2m+1)) > 5/12 <=> 10*(m+1) > 5*(2m+1) <=> 5 > 0. -/
theorem turan_dome_odd_area_above_5_12 (m : Int) :
    (5 * (2 * m + 1) < 10 * (m + 1)) ∧
    ((m + 2) * (2 * m + 1) < (m + 1) * (2 * m + 3)) := by
  have h1 : (m + 2) * (2 * m + 1) = 2 * (m * m) + 5 * m + 2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, mul_const_mid m 2 m]; omega
  have h2 : (m + 1) * (2 * m + 3) = 2 * (m * m) + 5 * m + 3 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, mul_const_mid m 2 m]; omega
  exact ⟨by omega, by rw [h1, h2]; omega⟩

/-- Even-k = 2m Turan-dome area (10m^2 - 1)/(12m(2m-1)) > 5/12 for all m >= 1:
    (10m^2 - 1) - 5*m*(2m - 1) = 5*m - 1 > 0. -/
theorem turan_dome_even_area_above_5_12 (m : Int) (hm : 1 ≤ m) :
    ((10 * (m * m) - 1) - 5 * m * (2 * m - 1) = 5 * m - 1) ∧ (0 < 5 * m - 1) := by
  have h1 : 5 * m * (2 * m - 1) = 10 * (m * m) - 5 * m := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc 5 m, mul_const_mid m 2 m, ← Int.mul_assoc 5 2]; rfl
  exact ⟨by rw [h1]; omega, by omega⟩

/-- Concrete Turan-dome parity oscillation below 85/72:
    10/9 < 83/72 < 169/144 < 1469/1260 < 12727/10800 < 85/72. -/
theorem turan_dome_parity_oscillation_concrete :
    (10 * 72 < 83 * 9) ∧ (83 * 144 < 169 * 72) ∧
    (169 * 10800 < 12727 * 144) ∧ (1469 * 10800 < 12727 * 1260) ∧
    (12727 * 72 < 85 * 10800) := by
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- K_n Pairwise Staircase Law for all m : Int:
    Both K_{2m-1} (EB = (m-1)^2, edges = (2m-1)(m-1)) and K_{2m} (EB = m(m-1), edges = m(2m-1))
    achieve the same Edge-Bipartization integrality gap 3(m-1)/(2m-1) < 3/2. -/
theorem kn_pairwise_staircase_law (m : Int) :
    (3 * ((m - 1) * (m - 1)) * (2 * m - 1) = ((2 * m - 1) * (m - 1)) * (3 * (m - 1))) ∧
    (3 * (m * (m - 1)) * (2 * m - 1) = (m * (2 * m - 1)) * (3 * (m - 1))) ∧
    (2 * (3 * (m - 1)) < 3 * (2 * m - 1)) := by
  have hA : 3 * ((m - 1) * (m - 1)) * (2 * m - 1) = ((2 * m - 1) * (m - 1)) * (3 * (m - 1)) := by
    generalize (m - 1 : Int) = u
    generalize (2 * m - 1 : Int) = v
    calc
      3 * (u * u) * v = 3 * (u * (u * v)) := by rw [Int.mul_assoc 3 (u * u) v, Int.mul_assoc u u v]
      _ = (u * v) * (3 * u) := by rw [Int.mul_comm u (u * v), mul_const_mid 3 (u * v) u]
      _ = (v * u) * (3 * u) := by rw [Int.mul_comm u v]
  have hB : 3 * (m * (m - 1)) * (2 * m - 1) = (m * (2 * m - 1)) * (3 * (m - 1)) := by
    generalize (m - 1 : Int) = u
    generalize (2 * m - 1 : Int) = v
    calc
      3 * (m * u) * v = 3 * (m * (u * v)) := by rw [Int.mul_assoc 3 (m * u) v, Int.mul_assoc m u v]
      _ = 3 * (m * (v * u)) := by rw [Int.mul_comm u v]
      _ = 3 * ((m * v) * u) := by rw [← Int.mul_assoc m v u]
      _ = (m * v) * (3 * u) := mul_const_mid 3 (m * v) u
  exact ⟨hA, hB, by omega⟩

/-- K_n staircase EB identities:
    for n=2m-1: (2m-1)(m-1) - m(m-1) = (m-1)^2; for n=2m: m(2m-1) - m^2 = m(m-1). -/
theorem kn_eb_edge_subtraction_identities (m : Int) :
    ((2 * m - 1) * (m - 1) - m * (m - 1) = (m - 1) * (m - 1)) ∧
    (m * (2 * m - 1) - m * m = m * (m - 1)) := by
  have h1 : (2 * m - 1) * (m - 1) - m * (m - 1) = (2 * m - 1 - m) * (m - 1) := (Int.sub_mul (2 * m - 1) m (m - 1)).symm
  have hs : 2 * m - 1 - m = m - 1 := by omega
  have h2 : m * (2 * m - 1) = 2 * (m * m) - m := by rw [Int.mul_sub, Int.mul_one, mul_const_mid m 2 m]
  have h3 : m * (m - 1) = m * m - m := by rw [Int.mul_sub, Int.mul_one]
  exact ⟨by rw [h1, hs], by rw [h2, h3]; omega⟩

/-- Period-4 frustration strict separation for all t >= 1 (n = 4t + 1):
    OC sum (6t-2)/(4t-1) > BIP bound 6t/(4t+1) <=> (6t-2)*(4t+1) - 6t*(4t-1) = 4t - 2 > 0. -/
theorem circulant_mod1_frustration_strict_gap (t : Int) (ht : 1 ≤ t) :
    ((6 * t - 2) * (4 * t + 1) - 6 * t * (4 * t - 1) = 4 * t - 2) ∧ (0 < 4 * t - 2) := by
  have h1 : (6 * t - 2) * (4 * t + 1) = 24 * (t * t) - 2 * t - 2 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_one]
    have h24 : 6 * t * (4 * t) = 24 * (t * t) := by
      rw [Int.mul_assoc 6 t, mul_const_mid t 4 t, ← Int.mul_assoc 6 4]; rfl
    rw [h24]; omega
  have h2 : 6 * t * (4 * t - 1) = 24 * (t * t) - 6 * t := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc 6 t, mul_const_mid t 4 t, ← Int.mul_assoc 6 4]; rfl
  exact ⟨by rw [h1, h2]; omega, by omega⟩

/-- C_{4t+1}(1,2) BIP 2*Area strictly below 3/2 for all t >= 1:
    3*(4t+1)^2 - 2*(24t^2 + 8t - 4) = 8*t + 11 > 0. -/
theorem circulant_mod1_bip_area_below_3_2 (t : Int) (ht : 1 ≤ t) :
    (3 * ((4 * t + 1) * (4 * t + 1)) - 2 * (24 * (t * t) + 8 * t - 4) = 8 * t + 11) ∧
    (0 < 8 * t + 11) := by
  have h1 : (4 * t + 1) * (4 * t + 1) = 16 * (t * t) + 8 * t + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    have h16 : 4 * t * (4 * t) = 16 * (t * t) := by
      rw [Int.mul_assoc 4 t, mul_const_mid t 4 t, ← Int.mul_assoc 4 4]; rfl
    rw [h16]; omega
  exact ⟨by rw [h1]; omega, by omega⟩

/-- C_{4t+3}(1,2) Mahler strictly above 9/8 for all t >= 1:
    24*(t+1)*(3t+1) - 9*(4t+3)*(2t+1) = 6*t - 3 > 0. -/
theorem circulant_mod3_mahler_above_9_8 (t : Int) (ht : 1 ≤ t) :
    (24 * ((t + 1) * (3 * t + 1)) - 9 * ((4 * t + 3) * (2 * t + 1)) = 6 * t - 3) ∧
    (0 < 6 * t - 3) := by
  have h1 : (t + 1) * (3 * t + 1) = 3 * (t * t) + 4 * t + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, mul_const_mid t 3 t]; omega
  have h2 : (4 * t + 3) * (2 * t + 1) = 8 * (t * t) + 10 * t + 3 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one]
    have h8 : 4 * t * (2 * t) = 8 * (t * t) := by
      rw [Int.mul_assoc 4 t, mul_const_mid t 2 t, ← Int.mul_assoc 4 2]; rfl
    rw [h8]; omega
  exact ⟨by rw [h1, h2]; omega, by omega⟩

/-- Unique interior peak 63/55 at t = 2 (n = 11) of C_{4t+3}(1,2) Mahler:
    63/55 > 8/7 (t = 1 and t = 3). -/
theorem circulant_mod3_unique_peak_n11 :
    (8 * 55 < 63 * 7) ∧ (3 * 2 * 4 * 7 = 7 * 3 * 8) ∧
    (3 * 3 * 7 * 55 = 11 * 5 * 63) ∧ (3 * 4 * 10 * 7 = 15 * 7 * 8) := by
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- C_{4t+2}(1,2) and Odd Wheel W_{2t+1} Mahler identity 9/8 - 1/(8k^2) for all t : Int:
    9*(2t+1)^2 - 4*(3t+2)*(3t+1) = 1. -/
theorem circulant_mod2_and_odd_wheel_constant_1_gap (t : Int) :
    9 * ((2 * t + 1) * (2 * t + 1)) - 4 * ((3 * t + 2) * (3 * t + 1)) = 1 := by
  have h1 : (2 * t + 1) * (2 * t + 1) = 4 * (t * t) + 4 * t + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    have h4 : 2 * t * (2 * t) = 4 * (t * t) := by
      rw [Int.mul_assoc 2 t, mul_const_mid t 2 t, ← Int.mul_assoc 2 2]; rfl
    rw [h4]; omega
  have h2 : (3 * t + 2) * (3 * t + 1) = 9 * (t * t) + 9 * t + 2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one]
    have h9 : 3 * t * (3 * t) = 9 * (t * t) := by
      rw [Int.mul_assoc 3 t, mul_const_mid t 3 t, ← Int.mul_assoc 3 3]; rfl
    rw [h9]; omega
  rw [h1, h2]; omega

/-- 3D Petersen facet separation at (2/3, 1, 2/3) in OC(Pet)^D5:
    5*(2/3) + 10*1 + 5*(2/3) = 50/3 > 16, ratio 16/(50/3) = 24/25. -/
theorem petersen_odd_k5_separation_ratio :
    (5 * 2 + 10 * 3 + 5 * 2 = 50) ∧ (16 * 3 < 50) ∧ (16 * 3 * 25 = 50 * 24) := by
  exact ⟨by omega, by omega, by omega⟩

/-- 3D Petersen volume cut & Mahler jump:
    1432/375 - 476/125 = 4/375, and 3!*M_AB jumps from 1253/1125 up to 357/320. -/
theorem petersen_3d_bip_vs_oc_mahler_jump :
    (1432 - 3 * 476 = 4) ∧
    (476 * 225 * 320 = 125 * 128 * 6 * 357) ∧
    (1432 * 7 * 1125 = 375 * 4 * 6 * 1253) ∧
    (1253 * 320 < 357 * 1125) := by
  exact ⟨by omega, by decide, by decide, by omega⟩

/-- Petersen zero uniform EB gap: 15 - 12 = 3 = 15/5. -/
theorem petersen_zero_uniform_eb_gap :
    (15 - 12 = 3) ∧ (3 * 5 = 15) := by
  exact ⟨by omega, by omega⟩

/-- even-k Mobius M_{2k} non-bipartite Mahler law for all k >= 2:
    (2k - 1)*(k + 1) = 2*k^2 + (k - 1) > 2*k^2. -/
theorem mobius_even_k_super_minimal_mahler (k : Int) (hk : 2 ≤ k) :
    ((2 * k - 1) * (k + 1) = 2 * (k * k) + (k - 1)) ∧ (0 < k - 1) := by
  have h1 : (2 * k - 1) * (k + 1) = 2 * (k * k) + k - 1 := by
    rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc 2 k k]; omega
  exact ⟨by rw [h1]; omega, by omega⟩

/-- odd-k Prism Y_k rectangular minimal Mahler identity:
    (2*(k-1)/k) * (k/(k-1)) / 2 = 1 for all k : Int. -/
theorem prism_odd_k_minimal_mahler (k : Int) :
    (2 * (k - 1)) * k = k * (k - 1) * 2 := by
  rw [Int.mul_comm (2 * (k - 1)) k, Int.mul_assoc k (k - 1) 2, Int.mul_comm (k - 1) 2]

/-- Wheel W_k odd-k Mahler sequence strictly rising to 9/8: 10/9 < 28/25 < 55/49 < 9/8. -/
theorem wheel_odd_mahler_sequence :
    (10 * 25 < 28 * 9) ∧ (28 * 49 < 55 * 25) ∧ (55 * 8 < 9 * 49) := by
  exact ⟨by omega, by omega, by omega⟩

/-- Paley P_q spectral gap strictly > 1 for all q >= 17:
    3*(q - 2 - sqrt(q)) > 2*(q - 1) <=> q - 4 > 3*sqrt(q) <=> (q-4)^2 - 9*q = q^2 - 17*q + 16 > 0. -/
theorem paley_spectral_gap_gt_1_all_q_ge_17 (q : Int) (hq : 17 ≤ q) :
    ((q - 4) * (q - 4) - 9 * q = (q - 16) * (q - 1)) ∧ (0 < (q - 16) * (q - 1)) := by
  have h1 : (q - 4) * (q - 4) = q * q - 8 * q + 16 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h2 : (q - 16) * (q - 1) = q * q - 17 * q + 16 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_one]; omega
  have hpos : 0 < (q - 16) * (q - 1) := Int.mul_pos (by omega) (by omega)
  exact ⟨by rw [h1, h2]; omega, hpos⟩

/-- Complete 6-rung strictly ordered Edge-Bipartization integrality gap ladder:
    1 < 18/17 (P_17) < 6/5 (K_5, K_6) < 9/7 (K_7, K_8) < 10/7 (Hoffman-Singleton) < 3/2 (K_n, P_q limit). -/
theorem global_eb_gap_6_rung_ladder :
    (17 < 18) ∧ (18 * 5 < 6 * 17) ∧ (6 * 7 < 9 * 5) ∧
    (9 < 10) ∧ (10 * 2 < 3 * 7) := by
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Paley P_q edge count & strongly-regular parameter check:
    for q = 4*t + 1: edges = q*t, lam = t - 1, mu = t, k = 2*t. -/
theorem paley_srg_parameter_identities (t : Int) :
    ((4 * t + 1) * (4 * t) = 4 * ((4 * t + 1) * t)) ∧
    ((4 * t + 1 - 5) = 4 * (t - 1)) ∧
    ((4 * t + 1 - 1) = 4 * t) := by
  have h1 : (4 * t + 1) * (4 * t) = 4 * ((4 * t + 1) * t) := by
    rw [mul_const_mid (4 * t + 1) 4 t]
  exact ⟨h1, by omega, by omega⟩

/-- C_{4t+1}(1, 2) OC intersection verification:
    at (2t/(4t-1), (4t-2)/(4t-1)): 2*x1 + x2 = 2 AND x1 + 2t*x2 = 2t for all t : Int. -/
theorem circulant_mod1_oc_corner_exact (t : Int) :
    (2 * (2 * t) + (4 * t - 2) = 2 * (4 * t - 1)) ∧
    (2 * t + 2 * t * (4 * t - 2) = 2 * t * (4 * t - 1)) := by
  have h1 : 2 * t * (4 * t - 2) = 8 * (t * t) - 4 * t := by
    rw [Int.mul_sub, Int.mul_assoc 2 t, mul_const_mid t 4 t, ← Int.mul_assoc 2 4]
    have h4 : 2 * t * 2 = 4 * t := by rw [Int.mul_comm (2 * t) 2, ← Int.mul_assoc 2 2]; rfl
    rw [h4]; rfl
  have h2 : 2 * t * (4 * t - 1) = 8 * (t * t) - 2 * t := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc 2 t, mul_const_mid t 4 t, ← Int.mul_assoc 2 4]; rfl
  exact ⟨by omega, by rw [h1, h2]; omega⟩

/-- C_{4t+3}(1, 2) shoelace identity for 5-gon (0,0), (4t+2,0), (4t+2,2), (2t+2,4t+2), (0,4t+2):
    twice area = 8*(t+1)*(3t+1) for all t : Int. -/
theorem circulant_mod3_5gon_shoelace (t : Int) :
    ((4 * t + 2) * 2) + ((4 * t + 2) * (4 * t + 2) - 2 * (2 * t + 2)) + ((2 * t + 2) * (4 * t + 2)) =
    8 * ((t + 1) * (3 * t + 1)) := by
  have h1 : (4 * t + 2) * (4 * t + 2) = 16 * (t * t) + 16 * t + 4 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h16 : 4 * t * (4 * t) = 16 * (t * t) := by
      rw [Int.mul_assoc 4 t, mul_const_mid t 4 t, ← Int.mul_assoc 4 4]; rfl
    rw [h16]; omega
  have h2 : (2 * t + 2) * (4 * t + 2) = 8 * (t * t) + 12 * t + 4 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h8 : 2 * t * (4 * t) = 8 * (t * t) := by
      rw [Int.mul_assoc 2 t, mul_const_mid t 4 t, ← Int.mul_assoc 2 4]; rfl
    rw [h8]; omega
  have h3 : (t + 1) * (3 * t + 1) = 3 * (t * t) + 4 * t + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, mul_const_mid t 3 t]; omega
  rw [h1, h2, h3]; omega

/-- C_{4t+1}(1, 2) shoelace identity for 6-gon (0,0), (4t,0), (4t,2), (2t+2,4t-2), (2t,4t), (0,4t):
    twice area = 24*t^2 + 8*t - 4 for all t : Int. -/
theorem circulant_mod1_6gon_shoelace (t : Int) :
    (4 * t * 2) + (4 * t * (4 * t - 2) - 2 * (2 * t + 2)) +
    ((2 * t + 2) * (4 * t) - (4 * t - 2) * (2 * t)) + (2 * t * (4 * t)) =
    24 * (t * t) + 8 * t - 4 := by
  have h1 : 4 * t * (4 * t - 2) = 16 * (t * t) - 8 * t := by
    rw [Int.mul_sub, Int.mul_assoc 4 t, mul_const_mid t 4 t, ← Int.mul_assoc 4 4]
    have h8 : 4 * t * 2 = 8 * t := by rw [Int.mul_comm (4 * t) 2, ← Int.mul_assoc 2 4]; rfl
    rw [h8]; rfl
  have h2 : (2 * t + 2) * (4 * t) = 8 * (t * t) + 8 * t := by
    rw [Int.add_mul, Int.mul_assoc 2 t, mul_const_mid t 4 t, ← Int.mul_assoc 2 4]
    have h8 : 2 * (4 * t) = 8 * t := by rw [← Int.mul_assoc 2 4]; rfl
    rw [h8]; rfl
  have h3 : (4 * t - 2) * (2 * t) = 8 * (t * t) - 4 * t := by
    rw [Int.sub_mul, Int.mul_assoc 4 t, mul_const_mid t 2 t, ← Int.mul_assoc 4 2]
    have h4 : 2 * (2 * t) = 4 * t := by rw [← Int.mul_assoc 2 2]; rfl
    rw [h4]; rfl
  have h4 : 2 * t * (4 * t) = 8 * (t * t) := by
    rw [Int.mul_assoc 2 t, mul_const_mid t 4 t, ← Int.mul_assoc 2 4]; rfl
  rw [h1, h2, h3, h4]; omega

/-- universal odd-cycle feasibility of (1 - 1/g) on any odd cycle length L >= g:
    L*(g - 1) <= g*(L - 1) <=> g <= L. -/
theorem universal_odd_girth_feasibility (L g : Int) (hLg : g ≤ L) :
    L * (g - 1) ≤ g * (L - 1) := by
  have h1 : L * (g - 1) = L * g - L := by rw [Int.mul_sub, Int.mul_one]
  have h2 : g * (L - 1) = L * g - g := by rw [Int.mul_sub, Int.mul_one, Int.mul_comm g L]
  rw [h1, h2]; omega

/-- spectral Max-Cut bound rearrangement:
    m - (m/2 - n*lam/4) = (2*m + n*lam)/4 = n*(d + lam)/4 when 2*m = d*n. -/
theorem spectral_eb_rearrangement (n d m lam : Int) (hdeg : 2 * m = d * n) :
    4 * m - (2 * m - n * lam) = n * (d + lam) := by
  rw [Int.mul_add, Int.mul_comm n d, ← hdeg]; omega

/-- Wheel W_{2m+1} shoelace twice area identity:
    (2m)*(m+1) + (2m)*(2m+1) = 2*m*(3m+2) for all m : Int. -/
theorem wheel_odd_shoelace_identity (m : Int) :
    2 * m * (m + 1) + 2 * m * (2 * m + 1) = 2 * m * (3 * m + 2) := by
  rw [← Int.mul_add (2 * m) (m + 1) (2 * m + 1)]
  have hs : m + 1 + (2 * m + 1) = 3 * m + 2 := by omega
  rw [hs]

/-- K_1 v K_k parabola maximum at m = k/2: 4*m*(k-m) <= k^2 <=> (k - 2*m)^2 >= 0. -/
theorem turan_parabola_maximum_identity (k m : Int) :
    4 * (m * (k - m)) ≤ k * k := by
  have hsq : 0 ≤ (k - 2 * m) * (k - 2 * m) := sq_nonneg (k - 2 * m)
  have h1 : (k - 2 * m) * (k - 2 * m) = k * k - 4 * (m * k) + 4 * (m * m) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, mul_const_mid k 2 m]
    have h4 : 2 * m * (2 * m) = 4 * (m * m) := by
      rw [Int.mul_assoc 2 m, mul_const_mid m 2 m, ← Int.mul_assoc 2 2]; rfl
    have hmk : 2 * m * k = 2 * (m * k) := Int.mul_assoc 2 m k
    rw [h4, hmk, Int.mul_comm k m]; omega
  have h2 : m * (k - m) = m * k - m * m := Int.mul_sub m k m
  rw [h1] at hsq
  rw [h2]; omega

/-- Mobius M_8 (k=4) & M_12 (k=6) non-bipartite Mahler values:
    k=4: 35/32 > 1; k=6: 77/72 > 1. -/
theorem mobius_concrete_even_k_mahler :
    (7 * 5 = 35) ∧ (2 * 4 * 4 = 32) ∧ (32 < 35) ∧
    (11 * 7 = 77) ∧ (2 * 6 * 6 = 72) ∧ (72 < 77) := by
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩



end EqPuzzleBipartite
