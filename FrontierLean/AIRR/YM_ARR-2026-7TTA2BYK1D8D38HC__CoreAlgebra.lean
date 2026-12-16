/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7TTA2BYK1D8D38HC/
  Paper: Sharp Spectral Pairing for the Detectability Lemma and Finite-Layer Quantum Union Bounds: Exact K_g Constants, Bipartite Jordan-Bisector Contraction, and Coarse-Graining Gap Amplification
  Source: papers/2026/12/7T/ARR-2026-7TTA2BYK1D8D38HC/src/lean/DetectabilityDuality/CoreAlgebra.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Layer 3: Pure-Init Lean 4.36.0 Formalization of Discrete Algebraic,
  Cleared-Denominator, Telescoping, and Strict-Dominance Identities
  for the Detectability Lemma and Finite-Layer Quantum Union Bounds.

  Scope: Certifies finite-dimensional discrete algebraic identities,
  cleared-denominator integer/rational shadows, telescoping sum bounds,
  and strict-dominance inequalities (Theorems 1.1--1.5). Hilbert-space
  operator theory, spectral projections, and transcendental trigonometry
  are proved analytically in the manuscript and cross-checked in Layers 1--2.
  Axioms strictly within {propext, Quot.sound}; complete constructive proofs.
-/

namespace DetectabilityDuality

/-! ### 1. Basic Constructive Algebraic Helpers -/

private theorem mul_swap_mid (a b c : Int) : a * b * c = a * c * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

private theorem sq_mul (a b : Int) : (a * b) * (a * b) = (a * a) * (b * b) := by
  calc (a * b) * (a * b)
    _ = a * (b * (a * b)) := Int.mul_assoc a b (a * b)
    _ = a * ((b * a) * b) := by rw [Int.mul_assoc b a b]
    _ = a * ((a * b) * b) := by rw [Int.mul_comm b a]
    _ = a * (a * (b * b)) := by rw [Int.mul_assoc a b b]
    _ = (a * a) * (b * b) := (Int.mul_assoc a a (b * b)).symm

private theorem sq_add (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

private theorem sq_sub (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

theorem am_gm_int (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h : 0 ≤ (a - b) * (a - b) := sq_nonneg_int (a - b)
  rw [sq_sub] at h
  omega

theorem weighted_am_gm_int (t a b : Int) :
    2 * (t * (a * b)) ≤ (t * t) * (a * a) + b * b := by
  have h := am_gm_int (t * a) b
  rw [Int.mul_assoc t a b, sq_mul t a] at h
  exact h

/-! ### 2. Cleared-Denominator Jordan-Bisector Identities (Theorem 1.3) -/

/-- The Jordan-Bisector discriminant (D1*D2 + g*(D1+D2))^2 - 4*g^2*D1*D2
    equals the explicit sum of nonnegative terms
    (D1*D2)^2 + 2*g*D1*D2*(D1+D2) + g^2*(D1-D2)^2. -/
theorem jb_discriminant_sos (D1 D2 g : Int) :
    (D1 * D2 + g * (D1 + D2)) * (D1 * D2 + g * (D1 + D2)) - 4 * (g * g) * (D1 * D2) =
    (D1 * D2) * (D1 * D2) + 2 * (g * (D1 * D2) * (D1 + D2)) + (g * g) * ((D1 - D2) * (D1 - D2)) := by
  rw [sq_add (D1 * D2) (g * (D1 + D2)), sq_mul g (D1 + D2)]
  have hmid : (D1 * D2) * (g * (D1 + D2)) = g * (D1 * D2) * (D1 + D2) := by
    rw [← Int.mul_assoc (D1 * D2) g (D1 + D2), Int.mul_comm (D1 * D2) g]
  have hdiff : (D1 + D2) * (D1 + D2) - 4 * (D1 * D2) = (D1 - D2) * (D1 - D2) := by
    rw [sq_add, sq_sub]
    omega
  have h4 : 4 * (g * g) * (D1 * D2) = (g * g) * (4 * (D1 * D2)) := by
    rw [Int.mul_comm 4 (g * g), Int.mul_assoc (g * g) 4 (D1 * D2)]
  have htail : (g * g) * ((D1 + D2) * (D1 + D2)) - (g * g) * (4 * (D1 * D2)) =
      (g * g) * ((D1 - D2) * (D1 - D2)) := by
    rw [← Int.mul_sub, hdiff]
  rw [hmid, h4]
  omega

/-- Strict positivity of the Jordan-Bisector discriminant for all positive D1, D2, g. -/
theorem jb_discriminant_pos (D1 D2 g : Int) (h1 : 0 < D1) (h2 : 0 < D2) (hg : 0 < g) :
    0 < (D1 * D2 + g * (D1 + D2)) * (D1 * D2 + g * (D1 + D2)) - 4 * (g * g) * (D1 * D2) := by
  rw [jb_discriminant_sos]
  have hD : 0 < D1 * D2 := Int.mul_pos h1 h2
  have hD2 : 0 < (D1 * D2) * (D1 * D2) := Int.mul_pos hD hD
  have hgD : 0 < g * (D1 * D2) := Int.mul_pos hg hD
  have hmid : 0 < g * (D1 * D2) * (D1 + D2) := Int.mul_pos hgD (by omega)
  have htail : 0 ≤ (g * g) * ((D1 - D2) * (D1 - D2)) :=
    Int.mul_nonneg (sq_nonneg_int g) (sq_nonneg_int (D1 - D2))
  omega

/-- Exact difference-of-squares identity proving strict global dominance of the
    Jordan-Bisector bound s_*(gamma; D1, D2) over the one-sided Pythagorean bound
    1/(1 + gamma/D2):
      disc - (D1*D2 + g*(D1 - D2))^2 = 4 * (g * D1 * (D2 * D2)). -/
theorem jb_strict_dominance_diff_sq (D1 D2 g : Int) :
    ((D1 * D2 + g * (D1 + D2)) * (D1 * D2 + g * (D1 + D2)) - 4 * (g * g) * (D1 * D2)) -
    (D1 * D2 + g * (D1 - D2)) * (D1 * D2 + g * (D1 - D2)) =
    4 * (g * D1 * (D2 * D2)) := by
  rw [jb_discriminant_sos, sq_add (D1 * D2) (g * (D1 - D2)), sq_mul g (D1 - D2)]
  have hmid : (D1 * D2) * (g * (D1 - D2)) = g * (D1 * D2) * (D1 - D2) := by
    rw [← Int.mul_assoc (D1 * D2) g (D1 - D2), Int.mul_comm (D1 * D2) g]
  have hsub : g * (D1 * D2) * (D1 + D2) - g * (D1 * D2) * (D1 - D2) =
      2 * (g * D1 * (D2 * D2)) := by
    rw [← Int.mul_sub]
    have h2 : (D1 + D2) - (D1 - D2) = 2 * D2 := by omega
    rw [h2, Int.mul_comm 2 D2, ← Int.mul_assoc (g * (D1 * D2)) D2 2, Int.mul_comm _ 2]
    have hassoc : g * (D1 * D2) * D2 = g * D1 * (D2 * D2) := by
      rw [← Int.mul_assoc g D1 D2, Int.mul_assoc (g * D1) D2 D2]
    rw [hassoc]
  rw [hmid]
  omega

/-- Positivity of the strict dominance gap 4 * (g * D1 * D2^2) for all positive g, D1, D2. -/
theorem jb_strict_dominance_pos (D1 D2 g : Int) (h1 : 0 < D1) (h2 : 0 < D2) (hg : 0 < g) :
    0 < 4 * (g * D1 * (D2 * D2)) := by
  have hgD1 : 0 < g * D1 := Int.mul_pos hg h1
  have hD2sq : 0 < D2 * D2 := Int.mul_pos h2 h2
  have hp : 0 < g * D1 * (D2 * D2) := Int.mul_pos hgD1 hD2sq
  omega

/-- Symmetric specialization (D1 = D2 = D): cleared-denominator integer shadow
    showing (1 + sqrt(1+4x))^2 / 4 > 1 + x for any r > 1 with r^2 = 1 + 4*x. -/
theorem jb_sym_strict_dominance_shadow (x r : Int) (hr : 1 < r) (hsq : r * r = 1 + 4 * x) :
    4 * (1 + x) < (1 + r) * (1 + r) := by
  rw [sq_add 1 r]
  omega

/-- Cleared-denominator Jordan-Bisector vs AAV small-gap slope gain:
    for symmetric bipartite degree D >= 1, the JB slope 2/D beats AAV slope 1/D^2
    by the exact factor 2*D. -/
theorem jb_slope_gain_vs_aav (D : Nat) (hD : 1 ≤ D) :
    1 < 2 * D ∧ 2 * (D * D) = (2 * D) * D := by
  constructor
  · omega
  · rw [Nat.mul_assoc]

/-- Asymmetric bipartite harmonic slope gain over AAV:
    for D1 >= 1, D2 >= 1, cleared by D2: D2 < D1 * D2 + D1 * D1. -/
theorem jb_asym_slope_dominates_aav (D1 D2 : Nat) (h1 : 1 ≤ D1) (_h2 : 1 ≤ D2) :
    D2 < D1 * D2 + D1 * D1 := by
  have h12 : D2 ≤ D1 * D2 := Nat.le_mul_of_pos_left D2 h1
  have h11 : 1 ≤ D1 * D1 := Nat.mul_pos h1 h1
  omega

/-! ### 3. Rotated-GHZ K_{D1,D2} Characteristic Polynomial & Gap Identity (Theorem 1.3) -/

/-- Exact determinant of the 2x2 rotated-GHZ Hamiltonian block
    [[D1*s2, -D1*sc], [-D1*sc, D2 + D1*c2]] given sc^2 = s2*c2. -/
theorem ghz_block_det (D1 D2 c2 s2 sc : Int) (hsc : sc * sc = s2 * c2) :
    (D1 * s2) * (D2 + D1 * c2) - (D1 * sc) * (D1 * sc) = D1 * D2 * s2 := by
  rw [Int.mul_add, sq_mul D1 sc, hsc]
  have h1 : (D1 * s2) * D2 = D1 * D2 * s2 := mul_swap_mid D1 s2 D2
  have h2 : (D1 * s2) * (D1 * c2) = (D1 * D1) * (s2 * c2) := by
    calc (D1 * s2) * (D1 * c2)
      _ = D1 * (s2 * (D1 * c2)) := Int.mul_assoc D1 s2 (D1 * c2)
      _ = D1 * ((s2 * D1) * c2) := by rw [Int.mul_assoc s2 D1 c2]
      _ = D1 * ((D1 * s2) * c2) := by rw [Int.mul_comm s2 D1]
      _ = D1 * (D1 * (s2 * c2)) := by rw [Int.mul_assoc D1 s2 c2]
      _ = (D1 * D1) * (s2 * c2) := (Int.mul_assoc D1 D1 (s2 * c2)).symm
  rw [h1, h2]
  omega

/-- Exact trace of the 2x2 rotated-GHZ block equals D1 + D2 whenever c2 + s2 = 1. -/
theorem ghz_block_trace (D1 D2 c2 s2 : Int) (hpyth : c2 + s2 = 1) :
    D1 * s2 + (D2 + D1 * c2) = D1 + D2 := by
  have h : D1 * s2 + D1 * c2 = D1 * (s2 + c2) := (Int.mul_add D1 s2 c2).symm
  have hs : s2 + c2 = 1 := by omega
  rw [hs, Int.mul_one] at h
  omega

/-! ### 4. Exact 2-Layer Jordan Converse vs Gao Converse (Theorem 1.3 & 1.4) -/

/-- Exact algebraic excess of the 2-layer Jordan converse (1 - g)^2 over Gao's
    1 - 4*g: (1 - g)^2 - (1 - 4*g) = g * (2 + g). -/
theorem jordan_converse_excess_gao (g : Int) :
    (1 - g) * (1 - g) - (1 - 4 * g) = g * (2 + g) := by
  rw [sq_sub 1 g, Int.mul_add, Int.mul_comm g 2]
  omega

/-- Strict dominance of the 2-layer Jordan converse over Gao's converse for all g > 0. -/
theorem jordan_converse_beats_gao (g : Int) (hg : 0 < g) :
    1 - 4 * g < (1 - g) * (1 - g) := by
  have h := jordan_converse_excess_gao g
  have hpos : 0 < g * (2 + g) := Int.mul_pos hg (by omega)
  omega

/-! ### 5. Finite-L Quantum Union Bound Algebraic & Telescoping Identities (Theorem 1.4) -/

/-- Core Lyapunov algebraic identity: w^2/(w-1) - w = w/(w-1), cleared by (w - 1). -/
theorem qub_lyapunov_cleared (w : Int) :
    w * w - w * (w - 1) = w := by
  rw [Int.mul_sub, Int.mul_one]
  omega

/-- Golden-ratio fixed-point identity for L = 2 (cleared by phi - 1):
    for any phi satisfying phi^2 = phi + 1, we have (1 + phi) * (phi - 1) = phi. -/
theorem golden_qub_l2_identity (phi : Int) (hphi : phi * phi = phi + 1) :
    (1 + phi) * (phi - 1) = phi := by
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
  omega

/-- Exact finite sum helper over {0, ..., n-1}. -/
def finSum : (n : Nat) → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_telescope (n : Nat) (f : Nat → Int) :
    finSum n (fun k => f (k + 1) - f k) = f n - f 0 := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp [finSum, ih]
    omega

theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun k => f k + g k) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp [finSum, ih]
    omega

theorem finSum_mono (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k ≤ g k) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [finSum]
    exact Int.add_le_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

theorem finSum_const_mul (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun k => c * f k) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp [finSum, ih, Int.mul_add]

/-- Discrete Hardy-difference inverse identity:
    applying the backward difference to the prefix sum recovers a identically. -/
theorem hardy_difference_inverse (a : Nat → Int) (k : Nat) :
    finSum (k + 1) a - finSum k a = a k := by
  simp [finSum]
  omega

/-- Exact weighted telescoping identity matching Theorem 1.4. -/
theorem weighted_telescope_identity (n : Nat) (w x : Nat → Int) :
    finSum n (fun k => w k * (x (k + 1) - x k)) =
    w n * x n - w 0 * x 0 + finSum n (fun k => (w k - w (k + 1)) * x (k + 1)) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp [finSum, ih]
    rw [Int.mul_sub, Int.sub_mul]
    omega

/-- Monotonicity of the weighted telescoping lower bound (Theorem 1.4):
    whenever w is nonincreasing (w (k+1) <= w k), w n >= 0, and x k >= e k for all k,
    the weighted boundary plus telescoping sum is monotone in x >= e. -/
theorem weighted_telescope_floor (n : Nat) (w x e : Nat → Int)
    (hw : ∀ k, k < n → w (k + 1) ≤ w k)
    (hwn : 0 ≤ w n)
    (hxe : ∀ k, k ≤ n → e k ≤ x k) :
    w n * e n + finSum n (fun k => (w k - w (k + 1)) * e (k + 1)) ≤
    w n * x n + finSum n (fun k => (w k - w (k + 1)) * x (k + 1)) := by
  have h1 : w n * e n ≤ w n * x n :=
    Int.mul_le_mul_of_nonneg_left (hxe n (Nat.le_refl n)) hwn
  have h2 : finSum n (fun k => (w k - w (k + 1)) * e (k + 1)) ≤
      finSum n (fun k => (w k - w (k + 1)) * x (k + 1)) := by
    apply finSum_mono
    intro k hk
    have hdw : 0 ≤ w k - w (k + 1) := by
      have := hw k hk
      omega
    exact Int.mul_le_mul_of_nonneg_left (hxe (k + 1) (Nat.succ_le_of_lt hk)) hdw
  exact Int.add_le_add h1 h2

/-! ### 6. Discrete Layer-Pythagorean & AAV Uniform Sum Identities (Theorem 1.1 & 1.2) -/

/-- Exact AAV uniform-angle sum identity (cleared by 6):
    6 * sum_{k=0}^{n-1} k^2 = (n - 1) * n * (2 * n - 1). -/
theorem sum_sq_formula (n : Nat) :
    6 * finSum n (fun k => (k : Int) * (k : Int)) =
    ((n : Int) - 1) * (n : Int) * (2 * (n : Int) - 1) := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp [finSum]
    rw [Int.mul_add, ih]
    let x : Int := (m : Int)
    have hcast : ((m + 1 : Nat) : Int) = x + 1 := by omega
    have hsub : x + 1 - 1 = x := by omega
    have h2 : 2 * (x + 1) - 1 = 2 * x + 1 := by omega
    have hL : (x - 1) * x * (2 * x - 1) = 2 * (x * (x * x)) - 3 * (x * x) + x := by
      rw [Int.sub_mul, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]
      have ha : x * x * (2 * x) = 2 * (x * (x * x)) := by
        rw [Int.mul_comm (x * x) (2 * x), Int.mul_assoc 2 x (x * x)]
      have hb : x * (2 * x) = 2 * (x * x) := by
        rw [Int.mul_comm x (2 * x), Int.mul_assoc 2 x x]
      rw [ha, hb]
      omega
    have hR : x * (x + 1) * (2 * x + 1) = 2 * (x * (x * x)) + 3 * (x * x) + x := by
      have hx1 : x * (x + 1) = x * x + x := by rw [Int.mul_add, Int.mul_one]
      rw [hx1, Int.mul_add, Int.mul_one, Int.add_mul]
      have ha : x * x * (2 * x) = 2 * (x * (x * x)) := by
        rw [Int.mul_comm (x * x) (2 * x), Int.mul_assoc 2 x (x * x)]
      have hb : x * (2 * x) = 2 * (x * x) := by
        rw [Int.mul_comm x (2 * x), Int.mul_assoc 2 x x]
      rw [ha, hb]
      omega
    change (x - 1) * x * (2 * x - 1) + 6 * (x * x) = x * (x + 1) * (2 * (x + 1) - 1)
    rw [h2, hL, hR]
    omega

/-- Exact 2-layer bipartite degree-sum inequality:
    if every vertex k in L2 has at most D2 neighbors in L1 (deg_k <= D2) and d_k >= 0,
    then sum_k deg_k * d_k <= D2 * sum_k d_k. -/
theorem bipartite_degree_sum_bound (n : Nat) (D2 : Int) (deg d : Nat → Int)
    (hdeg : ∀ k, k < n → deg k ≤ D2) (hd : ∀ k, k < n → 0 ≤ d k) :
    finSum n (fun k => deg k * d k) ≤ D2 * finSum n d := by
  rw [← finSum_const_mul]
  exact finSum_mono n (fun k => deg k * d k) (fun k => D2 * d k) (fun k hk =>
    Int.mul_le_mul_of_nonneg_right (hdeg k hk) (hd k hk))

/-! ### 7. Coarse-Graining Chebyshev Argument & r=4 Amplification (Theorem 1.5) -/

/-- Exact cleared-denominator Chebyshev argument identity for 1D chains (D = 2):
    if r^2 = 1 + 2*g, then (1 + r)^2 = 2*(1 + g + r), i.e., 2/s_* - 1 = g + r. -/
theorem chebyshev_arg_1d_identity (g r : Int) (hr : r * r = 1 + 2 * g) :
    (1 + r) * (1 + r) = 2 * (1 + g + r) := by
  rw [sq_add 1 r]
  omega

/-- Cleared-denominator polynomial identity certifying strict r = 4 (q = 1)
    spectral gap amplification 1 - 1/(g + sqrt(1 + 2g)) > g:
      (q - p)^2 * (q + 2p) * q - (q^2 - p*q + p^2)^2
      = p * (2*q^3 - 6*p*q^2 + 4*p^2*q - p^3). -/
theorem gap_amp_r4_poly_identity (p q : Int) :
    (q - p) * (q - p) * (q + 2 * p) * q - (q * q - p * q + p * p) * (q * q - p * q + p * p) =
    p * (2 * (q * (q * q)) - 6 * (p * (q * q)) + 4 * (p * (p * q)) - p * (p * p)) := by
  -- Use canonical monomials: q4 = q^4, pq3 = p*q^3, p2q2 = p^2*q^2, p3q = p^3*q, p4 = p^4
  let q2 := q * q
  let p2 := p * p
  let pq := p * q
  have hL : (q - p) * (q - p) * (q + 2 * p) * q =
      q2 * q2 - 3 * (p2 * q2) + 2 * (p * (p2 * q)) := by
    rw [sq_sub q p]
    have h1 : (q2 - 2 * (q * p) + p2) * (q + 2 * p) =
        q * q2 - 3 * (p2 * q) + 2 * (p * p2) := by
      have hqp : q * p = pq := Int.mul_comm q p
      rw [hqp, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add]
      have ha : q2 * q = q * q2 := Int.mul_comm q2 q
      have hb : q2 * (2 * p) = 2 * (p * q2) := by
        rw [Int.mul_comm q2 (2 * p), Int.mul_assoc 2 p q2]
      have hc : 2 * pq * q = 2 * (p * q2) := by
        rw [Int.mul_assoc 2 pq q, Int.mul_assoc p q q]
      have hd : 2 * pq * (2 * p) = 4 * (p2 * q) := by
        calc 2 * (p * q) * (2 * p)
          _ = 2 * ((p * q) * (2 * p)) := Int.mul_assoc 2 (p * q) (2 * p)
          _ = 2 * ((2 * p) * (p * q)) := by rw [Int.mul_comm (p * q) (2 * p)]
          _ = 2 * (2 * (p * (p * q))) := by rw [Int.mul_assoc 2 p (p * q)]
          _ = (2 * 2) * (p * (p * q)) := (Int.mul_assoc 2 2 (p * (p * q))).symm
          _ = 4 * (p * (p * q)) := rfl
          _ = 4 * (p2 * q) := by rw [← Int.mul_assoc p p q]
      have he : p2 * (2 * p) = 2 * (p * p2) := by
        rw [Int.mul_comm p2 (2 * p), Int.mul_assoc 2 p p2]
      rw [ha, hb, hc, hd, he]
      omega
    rw [h1, Int.add_mul, Int.sub_mul]
    have ha : q * q2 * q = q2 * q2 := by
      rw [Int.mul_assoc q q2 q, Int.mul_comm q2 q, ← Int.mul_assoc q q q2]
    have hb : 3 * (p2 * q) * q = 3 * (p2 * q2) := by
      rw [Int.mul_assoc 3 (p2 * q) q, Int.mul_assoc p2 q q]
    have hc : 2 * (p * p2) * q = 2 * (p * (p2 * q)) := by
      rw [Int.mul_assoc 2 (p * p2) q, Int.mul_assoc p p2 q]
    rw [ha, hb, hc]
  have hR : (q2 - pq + p2) * (q2 - pq + p2) =
      q2 * q2 - 2 * (p * (q * q2)) + 3 * (p2 * q2) - 2 * (p * (p2 * q)) + p2 * p2 := by
    rw [sq_add (q2 - pq) p2, sq_sub q2 pq]
    have ha : q2 * pq = p * (q * q2) := by
      rw [Int.mul_comm q2 (p * q), Int.mul_assoc p q q2]
    have hb : pq * pq = p2 * q2 := sq_mul p q
    have hc : (q2 - pq) * p2 = p2 * q2 - p * (p2 * q) := by
      rw [Int.sub_mul, Int.mul_comm q2 p2]
      have : pq * p2 = p * (p2 * q) := by
        rw [Int.mul_assoc p q p2, Int.mul_comm q p2]
      rw [this]
    rw [ha, hb, hc]
    omega
  have hRHS : p * (2 * (q * q2) - 6 * (p * q2) + 4 * (p * pq) - p * p2) =
      2 * (p * (q * q2)) - 6 * (p2 * q2) + 4 * (p * (p2 * q)) - p2 * p2 := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
    have ha : p * (2 * (q * q2)) = 2 * (p * (q * q2)) := by
      rw [← Int.mul_assoc p 2 _, Int.mul_comm p 2, Int.mul_assoc 2 p _]
    have hb : p * (6 * (p * q2)) = 6 * (p2 * q2) := by
      rw [← Int.mul_assoc p 6 _, Int.mul_comm p 6, Int.mul_assoc 6 p _, ← Int.mul_assoc p p q2]
    have hc : p * (4 * (p * pq)) = 4 * (p * (p2 * q)) := by
      rw [← Int.mul_assoc p 4 _, Int.mul_comm p 4, Int.mul_assoc 4 p _]
      have : p * pq = p2 * q := (Int.mul_assoc p p q).symm
      rw [this]
    have hd : p * (p * p2) = p2 * p2 := (Int.mul_assoc p p p2).symm
    rw [ha, hb, hc, hd]
  rw [hL, hR, hRHS]
  omega

/-- Strict positivity of the r = 4 gap-amplification polynomial for every rational
    gap g = p / q in (0, 1/3] (0 < p and 3*p <= q). -/
theorem gap_amp_r4_poly_pos (p q : Int) (hp : 0 < p) (h3 : 3 * p ≤ q) :
    0 < p * (2 * (q * (q * q)) - 6 * (p * (q * q)) + 4 * (p * (p * q)) - p * (p * p)) := by
  have hq : 0 < q := by omega
  have hqq : 0 < q * q := Int.mul_pos hq hq
  have h1 : 0 ≤ 2 * (q * q) * (q - 3 * p) := Int.mul_nonneg (by omega) (by omega)
  have hpp : 0 < p * p := Int.mul_pos hp hp
  have h2 : 0 < (p * p) * (4 * q - p) := Int.mul_pos hpp (by omega)
  have hsplit :
      2 * (q * (q * q)) - 6 * (p * (q * q)) + 4 * (p * (p * q)) - p * (p * p) =
      2 * (q * q) * (q - 3 * p) + (p * p) * (4 * q - p) := by
    rw [Int.mul_sub, Int.mul_sub]
    have ha : 2 * (q * q) * q = 2 * (q * (q * q)) := by
      rw [Int.mul_assoc 2 (q * q) q, Int.mul_comm (q * q) q]
    have hb : 2 * (q * q) * (3 * p) = 6 * (p * (q * q)) := by
      calc 2 * (q * q) * (3 * p)
        _ = 2 * ((3 * p) * (q * q)) := by
          rw [Int.mul_assoc 2 (q * q) (3 * p), Int.mul_comm (q * q) (3 * p)]
        _ = 2 * (3 * (p * (q * q))) := by rw [Int.mul_assoc 3 p (q * q)]
        _ = (2 * 3) * (p * (q * q)) := (Int.mul_assoc 2 3 (p * (q * q))).symm
        _ = 6 * (p * (q * q)) := rfl
    have hc : (p * p) * (4 * q) = 4 * (p * (p * q)) := by
      rw [Int.mul_comm (p * p) (4 * q), Int.mul_assoc 4 q (p * p),
          Int.mul_comm q (p * p), Int.mul_assoc p p q]
    have hd : (p * p) * p = p * (p * p) := Int.mul_assoc p p p
    rw [ha, hb, hc, hd]
    omega
  rw [hsplit]
  exact Int.mul_pos hp (by omega)

end DetectabilityDuality
