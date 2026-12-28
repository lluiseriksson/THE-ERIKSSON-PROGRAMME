-- Standalone zero-import Lean 4.36.0 verification kernel (11 zero-axiom, 1 [propext]) for Paper YM-9 v2:
-- Exact k-String Tension Enclosures, Z_N-Graded Homological Weight Floors,
-- Antisymmetric Binding vs. Single-Plaquette Symmetric Anti-Binding Dichotomy,
-- Dobrushin Uniqueness Rational Bound, Shen (arXiv:2611.39042) Exact Constant,
-- and 1:1 Directed Integer Verification of All 20 Certified Enclosures.
-- Pure constructive Nat arithmetic: 0 imports, 0 sorry; 11 of 12 theorems use 0 axioms, B_k_supermult_step uses only [propext].
-- Scope note: Haar integration, reflection positivity, Kotecky-Preiss cluster bounds,
-- and 160-digit interval enclosures (mpmath.iv) are proved analytically/in Python;
-- this kernel verifies the stated algebraic inequalities and integer cross-checks.

namespace YMKStringTensions

-- ============================================================================
-- 1. Homological Column-Sum & 5-Disjoint-Subset Z_N Charge Floor (0 axioms)
-- ============================================================================

/-- Sum of list of Nat weights. -/
def listSum : List Nat -> Nat
  | []      => 0
  | x :: xs => x + listSum xs

/-- Homological Z_N area floor: summing R*T disjoint column preimages each with
    cyclic Z_N norm >= k gives total charge weight >= k * (R * T). -/
theorem homological_area_floor (k : Nat) (cols : List Nat)
    (h : ∀ c, c ∈ cols -> k <= c) :
    k * cols.length <= listSum cols := by
  induction cols with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    have hc : k <= c := h c (List.Mem.head _)
    have hcs : k * cs.length <= listSum cs := ih (fun x hx => h x (List.Mem.tail _ hx))
    have hmul : k * (cs.length + 1) = k + k * cs.length := by
      rw [Nat.mul_succ, Nat.add_comm]
    change k * (cs.length + 1) <= c + listSum cs
    rw [hmul]
    exact Nat.add_le_add hc hcs

/-- Five-disjoint-subset Z_N charge floor for single-plaquette surface remainder:
    the 4 link-incident sets S(e_1)..S(e_4) and parallel column P_0 are pairwise
    disjoint subsets of S, each carrying Z_N norm >= q0, giving total >= 5 * q0. -/
theorem five_subset_charge_floor (q0 s1 s2 s3 s4 p0 : Nat)
    (h1 : q0 <= s1) (h2 : q0 <= s2) (h3 : q0 <= s3) (h4 : q0 <= s4) (h5 : q0 <= p0) :
    5 * q0 <= s1 + s2 + s3 + s4 + p0 := by
  have h5q : 5 * q0 = q0 + q0 + q0 + q0 + q0 := by
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
  rw [h5q]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) h5

/-- Remainder exponent dominance for every q0 >= 1: |k - q0| + 5 * q0 >= k + 4. -/
theorem graded_remainder_four_power_margin (k q0 diff : Nat)
    (hq : 1 <= q0) (htri : k <= diff + q0) :
    k + 4 <= diff + 5 * q0 := by
  have h4 : 4 <= 4 * q0 := by
    have h := Nat.mul_le_mul_left 4 hq
    rw [Nat.mul_one] at h
    exact h
  have hsum : k + 4 <= (diff + q0) + 4 * q0 := Nat.add_le_add htri h4
  have h5q : q0 + 4 * q0 = 5 * q0 := by
    rw [Nat.add_comm]
    exact (Nat.succ_mul 4 q0).symm
  rw [Nat.add_assoc, h5q] at hsum
  exact hsum

-- ============================================================================
-- 2. Binding Dichotomy, Dobrushin Rational Checks, and Shen Constant (0 axioms)
-- ============================================================================

/-- For every j >= 1 and N > j, N > N - j (each factor N/(N-j) > 1 for Lambda^k). -/
theorem binding_ak_factor_gt_one (N j : Nat) (hj : 1 <= j) (hjn : j < N) :
    N - j < N := by
  exact Nat.sub_lt (Nat.lt_trans (Nat.lt_of_lt_of_le Nat.zero_lt_one hj) hjn)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)

/-- For every j >= 1, N < N + j (each single-plaquette factor N/(N+j) < 1 for Sym^k). -/
theorem antibinding_sk_factor_lt_one (N j : Nat) (hj : 1 <= j) :
    N < N + j := by
  exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)

/-- Exact rational 4th-power verification for the v2 Dobrushin threshold:
    (3/5)^4 * (10/3) = 54/125 < 1. -/
theorem dobrushin_audit_four_power :
    (3 ^ 4) * 10 = 54 * 15 ∧ (5 ^ 4) * 3 = 125 * 15 ∧ 54 < 125 := by
  decide

/-- Stronger self-contained v2 Dobrushin bound: (42/59)^4 < 54/125 < 1. -/
theorem dobrushin_strong_lt_audit :
    (42 ^ 4) * 125 < 54 * (59 ^ 4) := by
  decide

/-- Exact arithmetic check for Theorem 2.2 KP root bound: (2/3)^6 / (1/3) = 64/243 > 1/6. -/
theorem kp_rho_lt_two_thirds :
    6 * 64 > 243 ∧ 3 * (2 ^ 6) = 3 * 64 ∧ 3 ^ 6 = 3 * 243 := by
  decide

/-- Exact arithmetic verification of the Shen (arXiv:2611.39042) Theorem 1.1 constant:
    D_0 = 2 * 48^2 * 81^2 = 30233088, 8 * D_0 = 2^12 * 3^10 = 241864704. -/
theorem shen_b_star_denom :
    2 * (48 ^ 2) * (81 ^ 2) = 30233088 ∧
    8 * (2 * (48 ^ 2) * (81 ^ 2)) = 241864704 ∧
    (2 ^ 12) * (3 ^ 10) = 241864704 := by
  decide

/-- Strict factor inequality underlying B_{k1} * B_{k2} < B_{k1 + k2}:
    for k1 >= 1, j >= 0, k1 + j < N implies N - k1 - j < N - j. -/
theorem B_k_supermult_step (N k1 j : Nat) (hk1 : 1 <= k1) (h : k1 + j < N) :
    N - (k1 + j) < N - j := by
  induction k1 with
  | zero => exact absurd hk1 (Nat.not_succ_le_zero 0)
  | succ k ih =>
    cases k with
    | zero =>
      change N - (1 + j) < N - j
      have hsub : N - (1 + j) = (N - j) - 1 := by
        rw [Nat.add_comm 1 j, Nat.sub_sub]
      rw [hsub]
      have hpos : 0 < N - j := by
        have : j < N := Nat.lt_trans (Nat.lt_succ_self j) (by rw [Nat.add_comm 1 j] at h; exact h)
        exact Nat.sub_pos_of_lt this
      exact Nat.sub_lt hpos Nat.zero_lt_one
    | succ k' =>
      have hprev : (k' + 1) + j < N := by
        have hstep : (k' + 1) + j < (k' + 2) + j := Nat.add_lt_add_right (Nat.lt_succ_self (k' + 1)) j
        exact Nat.lt_trans hstep h
      have h1 : N - ((k' + 2) + j) <= N - ((k' + 1) + j) := by
        exact Nat.sub_le_sub_left (Nat.le_of_lt (Nat.add_lt_add_right (Nat.lt_succ_self (k' + 1)) j)) N
      exact Nat.lt_of_le_of_lt h1 (ih (Nat.succ_pos k') hprev)

-- ============================================================================
-- 3. Exact Integer Verification of All 20 Certified k-String Enclosures (Scale 10^6)
--    1:1 identical with data/kstring_certs.json (zero float intermediates).
--    Note: bindAkLo > 1 and bindSkHi < 1 certify single-plaquette ratios
--    r_{Lambda^k}/r_fund^k > 1 and r_{Sym^k}/r_fund^k < 1 (NOT full sigma_{Sym^k}).
-- ============================================================================

structure KStringCert where
  name      : String
  d         : Nat
  N         : Nat
  k         : Nat
  sig1Lo    : Nat
  sig1Hi    : Nat
  sigKLo    : Nat
  sigKHi    : Nat
  ratioLo   : Nat
  ratioHi   : Nat
  casimirHi : Nat
  sineLo    : Nat
  sineHi    : Nat
  bindAkLo  : Nat
  bindSkHi  : Nat
  deriving Repr

def certValid (c : KStringCert) : Bool :=
  (c.d >= 3) && (c.N >= 4) && (2 <= c.k) && (2 * c.k <= c.N) &&
  (0 < c.sig1Lo) && (c.sig1Lo < c.sig1Hi) &&
  (0 < c.sigKLo) && (c.sigKLo < c.sigKHi) &&
  -- Exact outward-rounded ratio compatibility (matches JSON 1:1):
  (c.ratioLo * c.sig1Hi <= c.sigKLo * 1000000) &&
  (c.sigKHi * 1000000 <= c.ratioHi * c.sig1Lo) &&
  -- Exact Casimir upper bound check: casimirHi * (N - 1) >= k * (N - k) * 10^6:
  (c.k * (c.N - c.k) * 1000000 <= c.casimirHi * (c.N - 1)) &&
  -- Strict exclusion of BOTH Casimir AND Sine-Law scaling, while bracketing k:
  (c.casimirHi < c.sineLo) && (c.sineHi < c.ratioLo) &&
  (c.ratioLo < c.k * 1000000) && (c.k * 1000000 < c.ratioHi) &&
  -- Single-plaquette binding dichotomy: r_{Lambda^k}/r_fund^k > 1, r_{Sym^k}/r_fund^k < 1:
  (1000000 < c.bindAkLo) && (c.bindSkHi < 1000000)

def allCerts : List KStringCert := [
  { name := "d3_su4_k2_b1e-10", d := 3, N := 4, k := 2, sig1Lo := 21347344, sig1Hi := 26491587, sigKLo := 42694688, sigKHi := 52002345, ratioLo := 1611631, ratioHi := 2436011, casimirHi := 1333334, sineLo := 1414213, sineHi := 1414214, bindAkLo := 2666666, bindSkHi := 800000 },
  { name := "d3_su5_k2_b1e-14", d := 3, N := 5, k := 2, sig1Lo := 30780828, sig1Hi := 36148215, sigKLo := 61561656, sigKHi := 72073286, ratioLo := 1703034, ratioHi := 2341500, casimirHi := 1500000, sineLo := 1618033, sineHi := 1618034, bindAkLo := 1250000, bindSkHi := 833334 },
  { name := "d3_su6_k2_b1e-18", d := 3, N := 6, k := 2, sig1Lo := 40173111, sig1Hi := 45723198, sigKLo := 80346223, sigKHi := 91264075, ratioLo := 1757231, ratioHi := 2271771, casimirHi := 1600000, sineLo := 1732050, sineHi := 1732051, bindAkLo := 1200000, bindSkHi := 857143 },
  { name := "d3_su6_k3_b1e-10", d := 3, N := 6, k := 3, sig1Lo := 21752431, sig1Hi := 27302518, sigKLo := 65257293, sigKHi := 80626618, ratioLo := 2390156, ratioHi := 3706557, casimirHi := 1800000, sineLo := 1999999, sineHi := 2000001, bindAkLo := 3599999, bindSkHi := 642858 },
  { name := "d3_su8_k2_b1e-32", d := 3, N := 8, k := 2, sig1Lo := 72696979, sig1Hi := 78534754, sigKLo := 145393958, sigKHi := 156935976, ratioLo := 1851332, ratioHi := 2158769, casimirHi := 1714286, sineLo := 1847759, sineHi := 1847760, bindAkLo := 1142857, bindSkHi := 888889 },
  { name := "d3_su8_k3_b1e-14", d := 3, N := 8, k := 3, sig1Lo := 31250447, sig1Hi := 37088222, sigKLo := 93751342, sigKHi := 110843452, ratioLo := 2527792, ratioHi := 3546940, casimirHi := 2142858, sineLo := 2414213, sineHi := 2414214, bindAkLo := 1523809, bindSkHi := 711112 },
  { name := "d3_su8_k4_b1e-10", d := 3, N := 8, k := 4, sig1Lo := 22040107, sig1Hi := 27877882, sigKLo := 88160428, sigKHi := 109927161, ratioLo := 3162378, ratioHi := 4987597, casimirHi := 2285715, sineLo := 2613125, sineHi := 2613126, bindAkLo := 4876190, bindSkHi := 517172 },
  { name := "d4_su4_k2_b1e-10", d := 4, N := 4, k := 2, sig1Lo := 20682780, sig1Hi := 26491587, sigKLo := 41365560, sigKHi := 52002345, ratioLo := 1561460, ratioHi := 2514283, casimirHi := 1333334, sineLo := 1414213, sineHi := 1414214, bindAkLo := 2666666, bindSkHi := 800000 },
  { name := "d4_su5_k2_b1e-14", d := 4, N := 5, k := 2, sig1Lo := 30116264, sig1Hi := 36148215, sigKLo := 60232528, sigKHi := 72073286, ratioLo := 1666265, ratioHi := 2393169, casimirHi := 1500000, sineLo := 1618033, sineHi := 1618034, bindAkLo := 1250000, bindSkHi := 833334 },
  { name := "d4_su6_k2_b1e-20", d := 4, N := 6, k := 2, sig1Lo := 44113949, sig1Hi := 50328368, sigKLo := 88227899, sigKHi := 100474415, ratioLo := 1753045, ratioHi := 2277611, casimirHi := 1600000, sineLo := 1732050, sineHi := 1732051, bindAkLo := 1200000, bindSkHi := 857143 },
  { name := "d4_su6_k3_b1e-10", d := 4, N := 6, k := 3, sig1Lo := 21088099, sig1Hi := 27302518, sigKLo := 63264297, sigKHi := 80626618, ratioLo := 2317159, ratioHi := 3823324, casimirHi := 1800000, sineLo := 1999999, sineHi := 2000001, bindAkLo := 3599999, bindSkHi := 642858 },
  { name := "d4_su8_k2_b1e-36", d := 4, N := 8, k := 2, sig1Lo := 81242992, sig1Hi := 87745094, sigKLo := 162485984, sigKHi := 175356656, ratioLo := 1851795, ratioHi := 2158422, casimirHi := 1714286, sineLo := 1847759, sineHi := 1847760, bindAkLo := 1142857, bindSkHi := 888889 },
  { name := "d4_su8_k3_b1e-16", d := 4, N := 8, k := 3, sig1Lo := 35191290, sig1Hi := 41693392, sigKLo := 105573870, sigKHi := 124658962, ratioLo := 2532148, ratioHi := 3542325, casimirHi := 2142858, sineLo := 2414213, sineHi := 2414214, bindAkLo := 1523809, bindSkHi := 711112 },
  { name := "d4_su8_k4_b1e-10", d := 4, N := 8, k := 4, sig1Lo := 21375779, sig1Hi := 27877882, sigKLo := 85503118, sigKHi := 109927161, ratioLo := 3067059, ratioHi := 5142604, casimirHi := 2285715, sineLo := 2613125, sineHi := 2613126, bindAkLo := 4876190, bindSkHi := 517172 },
  { name := "d5_su4_k2_b1e-10", d := 5, N := 4, k := 2, sig1Lo := 20236092, sig1Hi := 26491587, sigKLo := 40472184, sigKHi := 52002345, ratioLo := 1527737, ratioHi := 2569783, casimirHi := 1333334, sineLo := 1414213, sineHi := 1414214, bindAkLo := 2666666, bindSkHi := 800000 },
  { name := "d5_su5_k2_b1e-16", d := 5, N := 5, k := 2, sig1Lo := 34274746, sig1Hi := 40753385, sigKLo := 68549492, sigKHi := 81283626, ratioLo := 1682056, ratioHi := 2371532, casimirHi := 1500000, sineLo := 1618033, sineHi := 1618034, bindAkLo := 1250000, bindSkHi := 833334 },
  { name := "d5_su6_k2_b1e-20", d := 5, N := 6, k := 2, sig1Lo := 43667329, sig1Hi := 50328368, sigKLo := 87334659, sigKHi := 100474415, ratioLo := 1735296, ratioHi := 2300906, casimirHi := 1600000, sineLo := 1732050, sineHi := 1732051, bindAkLo := 1200000, bindSkHi := 857143 },
  { name := "d5_su6_k3_b1e-10", d := 5, N := 6, k := 3, sig1Lo := 20641478, sig1Hi := 27302518, sigKLo := 61924435, sigKHi := 80626618, ratioLo := 2268085, ratioHi := 3906049, casimirHi := 1800000, sineLo := 1999999, sineHi := 2000001, bindAkLo := 3599999, bindSkHi := 642858 },
  { name := "d5_su8_k3_b1e-16", d := 5, N := 8, k := 3, sig1Lo := 34744670, sig1Hi := 41693392, sigKLo := 104234011, sigKHi := 124658962, ratioLo := 2500012, ratioHi := 3587859, casimirHi := 2142858, sineLo := 2414213, sineHi := 2414214, bindAkLo := 1523809, bindSkHi := 711112 },
  { name := "d5_su8_k4_b1e-10", d := 5, N := 8, k := 4, sig1Lo := 20929160, sig1Hi := 27877882, sigKLo := 83716640, sigKHi := 109927161, ratioLo := 3002977, ratioHi := 5252345, casimirHi := 2285715, sineLo := 2613125, sineHi := 2613126, bindAkLo := 4876190, bindSkHi := 517172 }
]

theorem all_20_certs_count : allCerts.length = 20 := rfl

theorem all_20_certs_valid : allCerts.all certValid = true := by
  decide

end YMKStringTensions

#print axioms YMKStringTensions.homological_area_floor
#print axioms YMKStringTensions.five_subset_charge_floor
#print axioms YMKStringTensions.graded_remainder_four_power_margin
#print axioms YMKStringTensions.binding_ak_factor_gt_one
#print axioms YMKStringTensions.antibinding_sk_factor_lt_one
#print axioms YMKStringTensions.dobrushin_audit_four_power
#print axioms YMKStringTensions.dobrushin_strong_lt_audit
#print axioms YMKStringTensions.kp_rho_lt_two_thirds
#print axioms YMKStringTensions.shen_b_star_denom
#print axioms YMKStringTensions.B_k_supermult_step
#print axioms YMKStringTensions.all_20_certs_count
#print axioms YMKStringTensions.all_20_certs_valid

