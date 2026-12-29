/-
  PolyakovRigidity.lean - Init-only Lean 4.36.0 arithmetic checks.

  Every theorem below is a statement about natural numbers or finite lists of
  natural numbers. Comments that mention representations, cumulants, exponents
  or phase transitions say where the paper uses the arithmetic. None of those
  objects is defined here, and no analytic theorem of the paper is formalized.

  No external dependencies and no proof placeholders. The reported axioms are
  within {propext, Quot.sound}.
-/

namespace PolyakovRigidity

-- ============================================================================
-- Section 1: Arithmetic under tensor multiplicity hypotheses
-- ============================================================================

/-- Sum of squares of a list of natural numbers (representing irrep multiplicities). -/
def sumSq : List Nat -> Nat
  | [] => 0
  | m :: ms => m * m + sumSq ms

theorem sumSq_append (xs ys : List Nat) : sumSq (xs ++ ys) = sumSq xs + sumSq ys := by
  induction xs with
  | nil => simp [sumSq]
  | cons x xs ih =>
    simp [sumSq, ih, Nat.add_assoc]

/-- Arithmetic input to the complex tensor-square bound.
    In the application V x V* contains trivial (mult 1), adjoint g (mult mAdj >= 1), and a residual
    non-empty representation W (either contributing an extra irrep of mult >= 1,
    or increasing mAdj >= 2). The theorem itself bounds a sum of squares by 3. -/
theorem multiplicity_sumSq_ge_three
    (mAdj : Nat) (hAdj : mAdj >= 1) (rest : List Nat)
    (hNonEmpty : mAdj >= 2 \/ (exists m, m ∈ rest /\ m >= 1)) :
    1 * 1 + mAdj * mAdj + sumSq rest >= 3 := by
  rcases hNonEmpty with h2 | ⟨m, hmem, hm1⟩
  · have hsq : mAdj * mAdj >= 4 := Nat.mul_le_mul h2 h2
    omega
  · have hrest : sumSq rest >= 1 := by
      induction rest with
      | nil => cases hmem
      | cons x xs ih =>
        simp [sumSq]
        rcases List.mem_cons.mp hmem with rfl | htail
        · have hx : m * m >= 1 := Nat.mul_le_mul hm1 hm1
          omega
        · have hxs := ih htail
          omega
    have hsq : mAdj * mAdj >= 1 := Nat.mul_le_mul hAdj hAdj
    omega

/-- Arithmetic input to the complex quartic cumulant bound. In the application
    8 * kappa_4(Re chi_V) = 3 * (||V x V*||_2^2 - 2) + 4 * c31 + c4 >= 3
    whenever ||V x V*||_2^2 >= 3 and c31, c4 >= 0. -/
theorem nat_quartic_combination_ge_three (normSq c31 c4 : Nat) (h : normSq >= 3) :
    3 * (normSq - 2) + 4 * c31 + c4 >= 3 := by
  omega

/-- Arithmetic input to the self-dual tensor-square bound (distinct summands).
    Let V x V = Sym^2(V) + Lambda^2(V).
    In both the real case (1 in Sym^2, non-zero Sym^2_0, g in Lambda^2, non-zero U in Lambda^2)
    and the pseudoreal case (d = 2n >= 4, 1 in Lambda^2, non-zero Lambda^2_0, g in Sym^2,
    non-zero U in Sym^2), the total multiplicity list of V x V is formed by merging
    four non-trivial irreducible contributions (1 with mult 1, g with mult >= 1,
    some W1 != 1 in the first summand, and some W2 in the second summand).
    Regardless of whether W1, W2, g coincide or are distinct, ||V x V||_2^2 >= 4. -/
theorem four_positive_squares_ge_four
    (m1 m2 m3 m4 : Nat) (h1 : m1 >= 1) (h2 : m2 >= 1) (h3 : m3 >= 1) (h4 : m4 >= 1) :
    m1 * m1 + m2 * m2 + m3 * m3 + m4 * m4 >= 4 := by
  have s1 : m1 * m1 >= 1 := Nat.mul_le_mul h1 h1
  have s2 : m2 * m2 >= 1 := Nat.mul_le_mul h2 h2
  have s3 : m3 * m3 >= 1 := Nat.mul_le_mul h3 h3
  have s4 : m4 * m4 >= 1 := Nat.mul_le_mul h4 h4
  omega

theorem two_positive_squares_ge_five
    (m1 mOverlap : Nat) (h1 : m1 >= 1) (hOv : mOverlap >= 2) :
    m1 * m1 + mOverlap * mOverlap >= 5 := by
  have s1 : m1 * m1 >= 1 := Nat.mul_le_mul h1 h1
  have s2 : mOverlap * mOverlap >= 4 := Nat.mul_le_mul hOv hOv
  omega

/-- A sum of squares of natural numbers is at least their sum. Application:
    if a multiset of multiplicities has total sum >= 4 (i.e. at least 4
    irreducible summands counted with multiplicity), then its sum of squares is >= 4. -/
theorem sumSq_ge_sum (ms : List Nat) : sumSq ms >= ms.foldr (· + ·) 0 := by
  induction ms with
  | nil => simp [sumSq]
  | cons m rest ih =>
    simp [sumSq]
    have hm : m * m >= m := by
      cases m with
      | zero => omega
      | succ k =>
        have h1 : (k + 1) * (k + 1) >= (k + 1) * 1 := Nat.mul_le_mul_left (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
        omega
    omega

theorem sumSq_ge_four_of_sum (ms : List Nat) (hCount : ms.foldr (· + ·) 0 >= 4) :
    sumSq ms >= 4 /\ sumSq ms - 3 >= 1 := by
  have hsq : sumSq ms >= 4 := Nat.le_trans hCount (sumSq_ge_sum ms)
  exact ⟨hsq, Nat.sub_le_sub_right hsq 3⟩

/-- Dimension arithmetic for d >= 3, used for dim Sym^2_0(V) = d*(d+1)/2 - 1 >= 5 > 0. -/
theorem sym2_dim_gt_one (d : Nat) (hd : d >= 3) : d * (d + 1) / 2 > 1 := by
  have h1 : 3 * 4 <= d * (d + 1) := Nat.mul_le_mul hd (by omega)
  omega

/-- Dimension arithmetic for n >= 2, used for
    dim Lambda^2_0(V) = n*(2*n - 1) - 1 >= 5 > 0. -/
theorem alt2_dim_gt_one (n : Nat) (hn : n >= 2) : n * (2 * n - 1) > 1 := by
  have h1 : 2 * 3 <= n * (2 * n - 1) := Nat.mul_le_mul hn (by omega)
  omega

/-- Dimension arithmetic for D >= 4, used with D = dim g for dim Lambda^2(g) = D*(D-1)/2 > D. -/
theorem alt2_dim_gt_self (D : Nat) (hD : D >= 4) : D * (D - 1) / 2 > D := by
  have hmul : D * (D - 1) >= D * 3 := Nat.mul_le_mul_left D (by omega)
  omega

-- ============================================================================
-- Section 2: Selected dimension comparisons
-- ============================================================================

theorem codim_G2_7    : 14 < 7 * 6 / 2 := by decide
theorem codim_F4_26   : 52 < 26 * 25 / 2 := by decide
theorem codim_E6_27   : 78 < 27 * 27 - 1 := by decide
theorem codim_E7_56   : 133 < 56 * 57 / 2 := by decide
theorem codim_E8_248  : 248 < 248 * 247 / 2 := by decide
theorem codim_Spin7_8 : 21 < 8 * 7 / 2 := by decide
theorem codim_Spin9_16 : 36 < 16 * 15 / 2 := by decide
theorem codim_Spin10_16 : 45 < 16 * 16 - 1 := by decide
theorem codim_SU2_spin3half : 3 < 4 * 5 / 2 := by decide
/-- Codimension for the real Sp(3) primitive exterior square.
    This dimension check alone gives no information about cubic invariants. -/
theorem codim_Sp3_14 : 21 < 14 * 13 / 2 := by decide

-- ============================================================================
-- Section 3: Cleared rational Taylor comparisons
-- ============================================================================
-- For 0 <= p/q <= 1 and N = 10:
--   exp(p/q) < sum_{k=0}^{9} (p/q)^k / k! + 2 * (p/q)^10 / 10!
-- Cross-multiplying by q^10 * 10! yields an exact Nat inequality.

def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Scaled numerator of the certified Taylor upper bound for exp(p/q) at order N:
    expUpperNum p q N / (q^N * fact N) >= exp(p/q) for 0 <= p <= q, q > 0 and N >= 1. -/
def expUpperNum (p q N : Nat) : Nat :=
  let rec go (k : Nat) (acc : Nat) : Nat :=
    match k with
    | 0 => acc + q ^ N * fact N
    | m + 1 =>
      let coeff := (fact N / fact (m + 1)) * (p ^ (m + 1)) * (q ^ (N - (m + 1)))
      go m (acc + coeff)
  go (N - 1) (2 * p ^ N)

/-- Cleared natural-number form of a rational comparison used for 5/3 > exp(1021/2000).
    The remainder bound for exp and the consequence R(G,V) > 1.021
    (Tier II real/pseudoreal) are analytic. -/
theorem taylor_comparison_5_3 :
    5 * (2000 ^ 10 * fact 10) > 3 * expUpperNum 1021 2000 10 := by
  decide

/-- Cleared natural-number form of a rational comparison used for 83/64 > exp(1039/4000).
    The remainder bound for exp and the consequence R(G,V) > 1.039
    (Tier II complex) are analytic. -/
theorem taylor_comparison_83_64 :
    83 * (4000 ^ 10 * fact 10) > 64 * expUpperNum 1039 4000 10 := by
  decide

/-- Cleared natural-number form of a rational comparison used for 43/24 > exp(1166/2000).
    The remainder bound for exp and the consequence R(G,V) > 1.166
    (Tier I real/pseudoreal) are analytic. -/
theorem taylor_comparison_43_24 :
    43 * (2000 ^ 10 * fact 10) > 24 * expUpperNum 1166 2000 10 := by
  decide

/-- Cleared natural-number form of a rational comparison used for 127/96 > exp(1119/4000).
    The remainder bound for exp and the consequence R(G,V) > 1.119
    (Tier I complex) are analytic. -/
theorem taylor_comparison_127_96 :
    127 * (4000 ^ 10 * fact 10) > 96 * expUpperNum 1119 4000 10 := by
  decide

/-- Cleared natural-number form of a rational comparison used for
    1415/720 > exp(1351/2000). The consequence for G2(7) is analytic. -/
theorem taylor_comparison_1415_720 :
    1415 * (2000 ^ 10 * fact 10) > 720 * expUpperNum 1351 2000 10 := by
  decide

/-- Arithmetic of two leading coefficients in the odd orthogonal L=2 trace: 2^3 / 3! = 4/3 and 2^5 / 5! = 4/15. -/
theorem so_odd_L2_coefficient_arithmetic :
    2 ^ 3 * 3 = 4 * fact 3 /\ 2 ^ 5 * 15 = 4 * fact 5 := by
  decide

-- ============================================================================
-- Section 4: Cleared cumulant identities and weighted finite sums
-- ============================================================================

/-- Cleared identity used for kappa_{N+2}(SO(N)) = -(N+1):
    2 * C(N+1, 2) + 2 * (N + 1) = (N + 2) * (N + 1),
    i.e. N*(N+1)/(2*(N+2)!) - 1/(2*N!) = -(N+1)/((N+2)!). -/
theorem so_next_cumulant_cleared_identity (N : Nat) :
    N * (N + 1) + 2 * (N + 1) = (N + 2) * (N + 1) := by
  have h : (N + 2) * (N + 1) = N * (N + 1) + 2 * (N + 1) := Nat.add_mul N 2 (N + 1)
  exact h.symm

/-- Cleared identity used for kappa_{N+2}(SU(N)) = -(N+2)/2^{N+1}:
    clearing denominators in [N/(4*(N+1)) - 1/4] * 2*(N+2)*(N+1) = -(N+2)/2. -/
theorem su_next_cumulant_cleared_identity (N : Nat) :
    N * (N + 2) + (N + 2) = (N + 1) * (N + 2) := by
  have h : (N + 1) * (N + 2) = N * (N + 2) + 1 * (N + 2) := Nat.add_mul N 1 (N + 2)
  omega

/-- Weighted finite sums (no partitions or RSK are formalized):
    If every coefficient satisfies g k = r k + d k with d k >= 0 and some d k0 > 0,
    then for any strictly positive weights w k > 0, the finite partial sum satisfies
    sum r k * w k < sum g k * w k. -/
def wsum (f w : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => wsum f w n + f n * w n

theorem wsum_le_of_split (g r d w : Nat -> Nat)
    (hsplit : forall k, g k = r k + d k) (M : Nat) :
    wsum r w M <= wsum g w M := by
  induction M with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    simp only [wsum, hsplit j, Nat.add_mul, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right ih (r j * w j)) (Nat.le_add_right _ (d j * w j))

theorem wsum_lt_of_split (g r d w : Nat -> Nat)
    (hsplit : forall k, g k = r k + d k)
    (hw : forall k, w k > 0)
    (M k0 : Nat) (hk0 : k0 < M) (hd0 : d k0 > 0) :
    wsum r w M < wsum g w M := by
  induction M with
  | zero => exact False.elim (Nat.not_lt_zero k0 hk0)
  | succ m ih =>
    simp only [wsum, hsplit m, Nat.add_mul, ← Nat.add_assoc]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk0) with
    | inl hlt =>
      have hprev : wsum r w m < wsum g w m := ih hlt
      have h1 : wsum r w m + r m * w m < wsum g w m + r m * w m :=
        Nat.add_lt_add_right hprev (r m * w m)
      exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ (d m * w m))
    | inr heq =>
      subst heq
      have hpos : 0 < d k0 * w k0 := Nat.mul_pos hd0 (hw k0)
      have hle : wsum r w k0 <= wsum g w k0 := wsum_le_of_split g r d w hsplit k0
      have h1 : wsum r w k0 + r k0 * w k0 <= wsum g w k0 + r k0 * w k0 :=
        Nat.add_le_add_right hle (r k0 * w k0)
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_add_of_pos_right hpos)

-- ============================================================================
-- Section 5: Cleared exponent identities
-- ============================================================================

/-- Cleared form of alpha_+ + 2*beta + gamma = 2 for ALL r >= 1,
    where alpha_+ = (r-1)/r, beta = 1/(2r), gamma = 1.
    Cleared denominator 2*r: 2*(r-1) + 2*1 + 2*r = 4*r. -/
theorem rushbrooke_cleared_identity (r : Nat) (hr : r >= 1) :
    2 * (r - 1) + 2 + 2 * r = 4 * r := by
  omega

/-- Cleared form of beta * (delta - 1) = gamma = 1 for ALL r >= 1,
    where beta = 1/(2r), delta = 2r + 1. -/
theorem widom_cleared_identity (r : Nat) :
    (2 * r + 1) - 1 = 2 * r := by
  omega

-- ============================================================================
-- Section 6: Natural-number analogues of two real inequalities
-- ============================================================================

/-- Given the two numerical hypotheses in Nat, doubling the first bound
    and applying the second proves the strict inequality in Nat. -/
theorem nat_threshold_chain (kappa fPrime fMF D_theta : Nat)
    (hconv : kappa * fPrime >= fMF)
    (hthresh : 2 * fMF > D_theta) :
    2 * (kappa * fPrime) > D_theta := by
  omega

/-- Natural-number witnesses for a cross-multiplied strict inequality.
    The proof takes p = L + var_half and q = 2 * L. -/
theorem nat_cross_product_witness (L var_half : Nat) (hvar : var_half > 0) (hR : L > var_half) :
    exists p q : Nat, p < q /\ q > 0 /\ p * L > q * var_half := by
  refine ⟨L + var_half, 2 * L, ?_, ?_, ?_⟩
  · omega
  · omega
  · have hdiff : L >= var_half + 1 := hR
    have hmul : (L + var_half) * L = L * L + var_half * L := Nat.add_mul L var_half L
    have hmul2 : (2 * L) * var_half = L * var_half + L * var_half := by
      rw [Nat.two_mul, Nat.add_mul]
    have hcomm : var_half * L = L * var_half := Nat.mul_comm var_half L
    have hgt : L * L > L * var_half := Nat.mul_lt_mul_of_pos_left hR (by omega)
    omega

-- Degree ten truncated moments at h=2 are supplied by C18.
-- These inequalities only compare rational numbers. The exponential
-- remainder and the character interpretation are analytic inputs.
def gapAtTwo (a b p q : Nat) : Bool :=
  decide (a * (q ^ 10 * fact 10) ^ 8 > b * (expUpperNum p q 10) ^ 8)

theorem tenth_G2_7 : gapAtTwo 330767 14175 1574 4000 = true := by decide
theorem tenth_G2_14 : gapAtTwo 1659499 14175 2381 4000 = true := by decide
theorem tenth_F4_26 : gapAtTwo 207367 2835 2146 4000 = true := by decide
theorem tenth_E6_27 : gapAtTwo 10997923 1814400 1801 8000 = true := by decide
theorem tenth_E7_56 : gapAtTwo 75811 4725 1387 4000 = true := by decide
theorem tenth_E8_248 : gapAtTwo 1672243 14175 2385 4000 = true := by decide

-- At the edge h=N/2, 2 N^2 / h^2 = 8.
theorem edge_factor (h : Nat) : 2 * ((2*h)*(2*h)) = 8 * (h*h) := by
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

-- Cleared sufficient 3D thresholds using theta < 661336/10^6 and
-- the C18 log lower bounds 1.801 (D=2) and 2.774 (D=1).
theorem exceptional_threshold_comparison :
    878 * (3602000 - 2*661336) > 1000 * 2000000 ∧
    819 * (5548000 - 661336) > 1000 * 4000000 := by decide

end PolyakovRigidity
