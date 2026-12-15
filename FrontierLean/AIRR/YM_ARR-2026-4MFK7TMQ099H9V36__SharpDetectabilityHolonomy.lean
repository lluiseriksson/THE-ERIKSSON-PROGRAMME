/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-4MFK7TMQ099H9V36/
  Paper: Exact Spectral Radius, Sharp Detectability Lemma Constants, and Pancharatnam-Berry Holonomy Phase Transitions for Products of Orthogonal Projections
  Source: papers/2026/12/4M/ARR-2026-4MFK7TMQ099H9V36/src/lean/SharpDetectabilityHolonomy.lean (2026-12-15)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  SharpDetectabilityHolonomy.lean
  Pure-Init Lean 4.36.0 formalization (zero Mathlib, zero Classical.choice, zero sorry,
  zero native_decide, axioms strictly within [propext, Quot.sound]) of the core universal
  algebraic, spectral, Gram-matrix, and circulant-polytope theorems for:
    "Exact Spectral Radius, Sharp Detectability Lemma Constants, and
     Pancharatnam-Berry Holonomy Phase Transitions for Products of Orthogonal Projections"
-/

namespace SharpDetectabilityHolonomy

/-! ## Elementary constructive helpers over Int (zero Classical.choice) -/

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : (-a) * (-a) = a * a := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← h3]
    exact Int.mul_nonneg h2 h2

/-- Pull a specific scalar `k` past a specific variable `v` (cannot loop with other constants). -/
private theorem pullV (v k y : Int) : v * (k * y) = k * (v * y) := by
  rw [← Int.mul_assoc, Int.mul_comm v k, Int.mul_assoc]

/-! ## Section 1: Universal 1 : 4 : 16 Laplacian Hierarchy & Weighted Cycle C_3^(m) -/

/-- Exact g=2 Neumann path Poincaré identity: 2 * sum (2 x_k - s)^2 = 4 (x_2 - x_1)^2. -/
theorem neumann_path_poincare_g2 (a b : Int) :
    let s := a + b
    2 * ((2 * a - s) * (2 * a - s) + (2 * b - s) * (2 * b - s)) =
    4 * ((b - a) * (b - a)) := by
  dsimp only
  have h1 : 2 * a - (a + b) = a - b := by omega
  have h2 : 2 * b - (a + b) = b - a := by omega
  rw [h1, h2]
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_comm b a]
  omega

/-- Universal g=3 Neumann path Poincaré inequality (exact constant 4 sin^2(pi/6) = 1).
    Scaled by 9: sum_{k=1}^3 (3 x_k - s)^2 <= 9 ((x_2 - x_1)^2 + (x_3 - x_2)^2),
    with exact SOS remainder 3 (x_1 - 2 x_2 + x_3)^2 >= 0. -/
theorem neumann_path_poincare_g3 (a b c : Int) :
    let s := a + b + c
    (3 * a - s) * (3 * a - s) + (3 * b - s) * (3 * b - s) + (3 * c - s) * (3 * c - s)
      ≤ 9 * ((b - a) * (b - a) + (c - b) * (c - b)) := by
  dsimp only
  have h1 : 3 * a - (a + b + c) = 2 * a - b - c := by omega
  have h2 : 3 * b - (a + b + c) = 2 * b - a - c := by omega
  have h3 : 3 * c - (a + b + c) = 2 * c - a - b := by omega
  rw [h1, h2, h3]
  have hrem : 0 ≤ 3 * ((a - 2 * b + c) * (a - 2 * b + c)) :=
    Int.mul_nonneg (by omega) (sq_nonneg _)
  have hid :
      9 * ((b - a) * (b - a) + (c - b) * (c - b)) -
      ((2 * a - b - c) * (2 * a - b - c) +
       (2 * b - a - c) * (2 * b - a - c) +
       (2 * c - a - b) * (2 * c - a - b)) =
      3 * ((a - 2 * b + c) * (a - 2 * b + c)) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
      Int.mul_assoc, pullV a 2, pullV b 2, pullV c 2,
      Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm c b]
    omega
  omega

/-- Universal g=3 periodic cycle Poincaré identity (exact constant 4 sin^2(pi/3) = 3). -/
theorem cycle_poincare_g3 (a b c : Int) :
    let s := a + b + c
    3 * ((3 * a - s) * (3 * a - s) + (3 * b - s) * (3 * b - s) + (3 * c - s) * (3 * c - s)) =
    9 * ((b - a) * (b - a) + (c - b) * (c - b) + (a - c) * (a - c)) := by
  dsimp only
  have h1 : 3 * a - (a + b + c) = 2 * a - b - c := by omega
  have h2 : 3 * b - (a + b + c) = 2 * b - a - c := by omega
  have h3 : 3 * c - (a + b + c) = 2 * c - a - b := by omega
  rw [h1, h2, h3]
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, pullV a 2, pullV b 2, pullV c 2,
    Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm c b]
  omega

/-- Universal g=4 periodic cycle Poincaré inequality (exact constant 4 sin^2(pi/4) = 2),
    with exact SOS remainder 8 (x_1 - x_2 + x_3 - x_4)^2 >= 0. -/
theorem cycle_poincare_g4 (a b c d : Int) :
    let s := a + b + c + d
    2 * ((4 * a - s) * (4 * a - s) + (4 * b - s) * (4 * b - s) +
         (4 * c - s) * (4 * c - s) + (4 * d - s) * (4 * d - s))
      ≤ 16 * ((b - a) * (b - a) + (c - b) * (c - b) +
              (d - c) * (d - c) + (a - d) * (a - d)) := by
  dsimp only
  have h1 : 4 * a - (a + b + c + d) = 3 * a - b - c - d := by omega
  have h2 : 4 * b - (a + b + c + d) = 3 * b - a - c - d := by omega
  have h3 : 4 * c - (a + b + c + d) = 3 * c - a - b - d := by omega
  have h4 : 4 * d - (a + b + c + d) = 3 * d - a - b - c := by omega
  rw [h1, h2, h3, h4]
  have hrem : 0 ≤ 8 * ((a - b + c - d) * (a - b + c - d)) :=
    Int.mul_nonneg (by omega) (sq_nonneg _)
  have hid :
      16 * ((b - a) * (b - a) + (c - b) * (c - b) +
            (d - c) * (d - c) + (a - d) * (a - d)) -
      2 * ((3 * a - b - c - d) * (3 * a - b - c - d) +
           (3 * b - a - c - d) * (3 * b - a - c - d) +
           (3 * c - a - b - d) * (3 * c - a - b - d) +
           (3 * d - a - b - c) * (3 * d - a - b - c)) =
      8 * ((a - b + c - d) * (a - b + c - d)) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
      Int.mul_assoc, pullV a 3, pullV b 3, pullV c 3, pullV d 3,
      Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm d a,
      Int.mul_comm c b, Int.mul_comm d b, Int.mul_comm d c]
    omega
  omega

/-- Universal g=6 periodic cycle Poincaré inequality (exact constant 4 sin^2(pi/6) = 1),
    via explicit Fourier-mode SOS decomposition of L_{C_6} - (I - J/6). -/
theorem cycle_poincare_g6 (a b c d e f : Int) :
    let s := a + b + c + d + e + f
    ((6 * a - s) * (6 * a - s) + (6 * b - s) * (6 * b - s) +
     (6 * c - s) * (6 * c - s) + (6 * d - s) * (6 * d - s) +
     (6 * e - s) * (6 * e - s) + (6 * f - s) * (6 * f - s))
      ≤ 36 * ((b - a) * (b - a) + (c - b) * (c - b) +
              (d - c) * (d - c) + (e - d) * (e - d) +
              (f - e) * (f - e) + (a - f) * (a - f)) := by
  dsimp only
  have e1 : 6 * a - (a + b + c + d + e + f) = 5 * a - b - c - d - e - f := by omega
  have e2 : 6 * b - (a + b + c + d + e + f) = 5 * b - a - c - d - e - f := by omega
  have e3 : 6 * c - (a + b + c + d + e + f) = 5 * c - a - b - d - e - f := by omega
  have e4 : 6 * d - (a + b + c + d + e + f) = 5 * d - a - b - c - e - f := by omega
  have e5 : 6 * e - (a + b + c + d + e + f) = 5 * e - a - b - c - d - f := by omega
  have e6 : 6 * f - (a + b + c + d + e + f) = 5 * f - a - b - c - d - e := by omega
  rw [e1, e2, e3, e4, e5, e6]
  have h1 : 0 ≤ 18 * ((a - b + c - d + e - f) * (a - b + c - d + e - f)) :=
    Int.mul_nonneg (by omega) (sq_nonneg _)
  have h2 : 0 ≤ 6 * ((2 * a - b - c + 2 * d - e - f) * (2 * a - b - c + 2 * d - e - f)) :=
    Int.mul_nonneg (by omega) (sq_nonneg _)
  have h3 : 0 ≤ 18 * ((b - c + e - f) * (b - c + e - f)) :=
    Int.mul_nonneg (by omega) (sq_nonneg _)
  have hid :
      36 * ((b - a) * (b - a) + (c - b) * (c - b) +
            (d - c) * (d - c) + (e - d) * (e - d) +
            (f - e) * (f - e) + (a - f) * (a - f)) -
      ((5 * a - b - c - d - e - f) * (5 * a - b - c - d - e - f) +
       (5 * b - a - c - d - e - f) * (5 * b - a - c - d - e - f) +
       (5 * c - a - b - d - e - f) * (5 * c - a - b - d - e - f) +
       (5 * d - a - b - c - e - f) * (5 * d - a - b - c - e - f) +
       (5 * e - a - b - c - d - f) * (5 * e - a - b - c - d - f) +
       (5 * f - a - b - c - d - e) * (5 * f - a - b - c - d - e)) =
      18 * ((a - b + c - d + e - f) * (a - b + c - d + e - f)) +
      6 * ((2 * a - b - c + 2 * d - e - f) * (2 * a - b - c + 2 * d - e - f)) +
      18 * ((b - c + e - f) * (b - c + e - f)) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      pullV a 2, pullV b 2, pullV c 2, pullV d 2, pullV e 2, pullV f 2,
      pullV a 5, pullV b 5, pullV c 5, pullV d 5, pullV e 5, pullV f 5,
      Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm d a,
      Int.mul_comm e a, Int.mul_comm f a, Int.mul_comm c b, Int.mul_comm d b, Int.mul_comm e b,
      Int.mul_comm f b, Int.mul_comm d c, Int.mul_comm e c, Int.mul_comm f c, Int.mul_comm e d,
      Int.mul_comm f d, Int.mul_comm f e]
    omega
  omega

/-- Universal Kayalar-Weinert multi-sweep weighted cycle C_3^(m) inequality (all m >= 1):
    (3m - 2) * sum (3 x_k - s)^2 <= 9 * (m((x2-x1)^2+(x3-x2)^2) + (m-1)(x3-x1)^2),
    with exact SOS remainder 3 (x1 - 2 x2 + x3)^2 >= 0 independent of m. -/
theorem weighted_cycle_C3m_poincare (m a b c : Int) :
    let s := a + b + c
    (3 * m - 2) * ((3 * a - s) * (3 * a - s) + (3 * b - s) * (3 * b - s) + (3 * c - s) * (3 * c - s))
      ≤ 9 * (m * ((b - a) * (b - a) + (c - b) * (c - b)) + (m - 1) * ((c - a) * (c - a))) := by
  dsimp only
  have hcyc := cycle_poincare_g3 a b c
  have hneu := neumann_path_poincare_g3 a b c
  dsimp only at hcyc hneu
  let V := (3 * a - (a + b + c)) * (3 * a - (a + b + c)) +
           (3 * b - (a + b + c)) * (3 * b - (a + b + c)) +
           (3 * c - (a + b + c)) * (3 * c - (a + b + c))
  let E_path := (b - a) * (b - a) + (c - b) * (c - b)
  let E_close := (c - a) * (c - a)
  have hclose_sym : (a - c) * (a - c) = E_close := by
    dsimp only [E_close]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_comm c a]
    omega
  have hcyc' : 3 * V = 9 * (E_path + E_close) := by
    rw [← hclose_sym]
    dsimp only [V, E_path]
    omega
  have hm_mul : (m - 1) * (3 * V) = (m - 1) * (9 * (E_path + E_close)) :=
    congrArg ((m - 1) * ·) hcyc'
  have hlhs : (3 * m - 2) * V = (m - 1) * (3 * V) + V := by
    simp only [Int.sub_mul, Int.mul_assoc, pullV m 3]
    omega
  have hrhs : 9 * (m * E_path + (m - 1) * E_close) = (m - 1) * (9 * (E_path + E_close)) + 9 * E_path := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, pullV m 9]
    omega
  change (3 * m - 2) * V ≤ 9 * (m * E_path + (m - 1) * E_close)
  rw [hlhs, hrhs, hm_mul]
  have hneu' : V ≤ 9 * E_path := hneu
  omega

/-- Exact g=2 Dirichlet-Neumann path Poincaré identity (constant 4 sin^2(pi/6) = 1). -/
theorem dirichlet_neumann_g2_exact (y1 : Int) :
    1 * (y1 * y1) = (0 - y1) * (0 - y1) := by
  simp only [Int.zero_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.one_mul]

/-- Universal g=3 Dirichlet-Neumann path sharp rational envelope (tight to 6 digits to (3-sqrt(5))/2). -/
theorem dirichlet_neumann_g3_sharp_envelope (y1 y2 : Int) :
    381966 * (y1 * y1 + y2 * y2) ≤ 1000000 * ((y2 - y1) * (y2 - y1) + y2 * y2) := by
  have h1 : 0 ≤ (618034 * y1 - 1000000 * y2) * (618034 * y1 - 1000000 * y2) := sq_nonneg _
  have h2 : 0 ≤ 25156 * (y2 * y2) := Int.mul_nonneg (by omega) (sq_nonneg _)
  have hid :
      618034 * (1000000 * ((y2 - y1) * (y2 - y1) + y2 * y2) - 381966 * (y1 * y1 + y2 * y2)) =
      (618034 * y1 - 1000000 * y2) * (618034 * y1 - 1000000 * y2) + 25156 * (y2 * y2) := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      pullV y1 618034, pullV y1 1000000, pullV y2 618034, pullV y2 1000000,
      Int.mul_comm y2 y1]
    omega
  omega

/-- Exact irrational g=3 Dirichlet-Neumann Poincaré theorem (zero decimal truncation):
    Let N = y1^2 + y2^2 and Q = (y2 - y1)^2 + y2^2. The exact golden-ratio inequality
    Q >= ((3 - sqrt(5))/2) * N is equivalent to (3*N - 2*Q) <= sqrt(5)*N, whose exact
    cleared-square form (3*N - 2*Q)^2 <= 5*N^2 holds universally via the SOS identity
    5*N^2 - (3*N - 2*Q)^2 = 4*(y1^2 - y1*y2 - y2^2)^2 >= 0, vanishing iff y1/y2 = (1+sqrt(5))/2. -/
theorem dirichlet_neumann_g3_exact_golden (y1 y2 : Int) :
    let N := y1 * y1 + y2 * y2
    let Q := (y2 - y1) * (y2 - y1) + y2 * y2
    (3 * N - 2 * Q) * (3 * N - 2 * Q) ≤ 5 * (N * N) := by
  intro N Q
  have h1 : 0 ≤ (y1 * y1 - y1 * y2 - y2 * y2) * (y1 * y1 - y1 * y2 - y2 * y2) := sq_nonneg _
  have h4 : 0 ≤ 4 * ((y1 * y1 - y1 * y2 - y2 * y2) * (y1 * y1 - y1 * y2 - y2 * y2)) :=
    Int.mul_nonneg (by omega) h1
  have hid :
      5 * (N * N) - (3 * N - 2 * Q) * (3 * N - 2 * Q) =
      4 * ((y1 * y1 - y1 * y2 - y2 * y2) * (y1 * y1 - y1 * y2 - y2 * y2)) := by
    dsimp only [N, Q]
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      pullV y1 2, pullV y1 3, pullV y2 2, pullV y2 3, pullV y2 y1,
      Int.mul_comm y2 y1]
    omega
  omega

/-! ## Section 2: Exact Two-Phase Formula for M_3(gamma) via Gram-Matrix Collapse -/

/-- Exact AM-GM symmetrization for g=3 Gram matrix: 4 c2 c3 <= (c2 + c3)^2. -/
theorem gram3_am_gm_symmetrization (c2 c3 : Int) :
    4 * (c2 * c3) ≤ (c2 + c3) * (c2 + c3) := by
  have h : 0 ≤ (c2 - c3) * (c2 - c3) := sq_nonneg _
  have hid : (c2 + c3) * (c2 + c3) - 4 * (c2 * c3) = (c2 - c3) * (c2 - c3) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm c3 c2]
    omega
  omega

/-- Universal Phase I upper bound for M_3(gamma): for ALL S > 0, 0 <= gam <= 2S,
    and any symmetric Gram matrix satisfying G >= 0 (2 c^2 <= S(S+x)) and
    (3S - gam)I - G >= 0 (2 c^2 <= (2S - gam)(2S - gam - x)), we have
    2 c^2 <= S (2S - gam), i.e., c^2 / S^2 <= 1 - gam / (2S). -/
theorem gram3_phase1_upper_bound (S c x gam : Int)
    (hS : 0 < S) (hgam_lo : 0 ≤ gam) (hgam_hi : gam ≤ 2 * S)
    (hpsd : 2 * (c * c) ≤ S * (S + x))
    (hcap : 2 * (c * c) ≤ (2 * S - gam) * (2 * S - gam - x)) :
    2 * (c * c) ≤ S * (2 * S - gam) := by
  have h1 : 0 ≤ (2 * S - gam) * (S * (S + x) - 2 * (c * c)) :=
    Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ S * ((2 * S - gam) * (2 * S - gam - x) - 2 * (c * c)) :=
    Int.mul_nonneg (by omega) (by omega)
  have hid :
      (2 * S - gam) * (S * (S + x) - 2 * (c * c)) +
      S * ((2 * S - gam) * (2 * S - gam - x) - 2 * (c * c)) =
      (3 * S - gam) * (S * (2 * S - gam) - 2 * (c * c)) := by
    let cc := c * c
    change (2 * S - gam) * (S * (S + x) - 2 * cc) +
           S * ((2 * S - gam) * (2 * S - gam - x) - 2 * cc) =
           (3 * S - gam) * (S * (2 * S - gam) - 2 * cc)
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      pullV S 2, pullV gam 2, Int.mul_comm gam S, Int.mul_comm gam x]
    have hcomm1 : S * (x * gam) = gam * (S * x) := by ac_rfl
    have hcomm2 : S * (S * gam) = gam * (S * S) := by ac_rfl
    have hcomm3 : gam * (S * gam) = S * (gam * gam) := by ac_rfl
    omega
  have h3 : 0 ≤ (3 * S - gam) * (S * (2 * S - gam) - 2 * (c * c)) := by omega
  have hpos : 0 < 3 * S - gam := by omega
  by_cases hle : 2 * (c * c) ≤ S * (2 * S - gam)
  · exact hle
  · have hneg : S * (2 * S - gam) - 2 * (c * c) < 0 := by omega
    have hmul : (3 * S - gam) * (S * (2 * S - gam) - 2 * (c * c)) < 0 :=
      Int.mul_neg_of_pos_of_neg hpos hneg
    omega

/-- Universal Phase II upper bound for M_3(gamma): for ALL S > 0, gam <= 2S,
    if antisymmetric eigenvalue obeys S - x <= 3S - gam (i.e. x >= gam - 2S) and
    2 c^2 <= (2S - gam)(2S - gam - x), then c^2 <= (2S - gam)^2. -/
theorem gram3_phase2_upper_bound (S c x gam : Int)
    (hgam_hi : gam ≤ 2 * S)
    (hanti : gam - 2 * S ≤ x)
    (hcap : 2 * (c * c) ≤ (2 * S - gam) * (2 * S - gam - x)) :
    c * c ≤ (2 * S - gam) * (2 * S - gam) := by
  have h1 : 0 ≤ (2 * S - gam) * (x - (gam - 2 * S)) :=
    Int.mul_nonneg (by omega) (by omega)
  have hid :
      2 * ((2 * S - gam) * (2 * S - gam)) - (2 * S - gam) * (2 * S - gam - x) =
      (2 * S - gam) * (x - (gam - 2 * S)) := by
    have hlin : 2 * (2 * S - gam) - (2 * S - gam - x) = x - (gam - 2 * S) := by omega
    rw [← Int.mul_assoc, Int.mul_comm 2 (2 * S - gam), Int.mul_assoc, ← Int.mul_sub, hlin]
  omega

/-- Exact Phase I attainment certificate (0 <= 2 gam <= 3S): x = S - gam, 2 c^2 = S(2S - gam)
    satisfies ALL Sylvester positivity conditions for G >= 0 and (3S - gam)I - G >= 0. -/
theorem gram3_phase1_attainment (S c gam : Int)
    (hgam_lo : 0 ≤ gam) (hgam_hi : 2 * gam ≤ 3 * S)
    (hc : 2 * (c * c) = S * (2 * S - gam)) :
    let x := S - gam
    0 ≤ S - x ∧
    0 ≤ S * (S + x) - 2 * (c * c) ∧
    0 ≤ (3 * S - gam) - (S - x) ∧
    0 ≤ (2 * S - gam) * (2 * S - gam - x) - 2 * (c * c) := by
  dsimp only
  refine ⟨by omega, ?_, by omega, ?_⟩
  · have h : S + (S - gam) = 2 * S - gam := by omega
    rw [h, hc]; omega
  · have h : 2 * S - gam - (S - gam) = S := by omega
    rw [h, Int.mul_comm (2 * S - gam) S, hc]; omega

/-- Exact Phase II attainment certificate (3S <= 2 gam <= 4S): c = 2S - gam, x = gam - 2S
    satisfies ALL Sylvester conditions for G >= 0 (strictly rank 3 for 2 gam > 3S) and (3S - gam)I - G >= 0. -/
theorem gram3_phase2_attainment (S gam : Int)
    (_hS : 0 < S) (_hgam_lo : 3 * S ≤ 2 * gam) (_hgam_hi : gam ≤ 2 * S) :
    let c := 2 * S - gam
    let x := gam - 2 * S
    0 ≤ S - x ∧
    0 ≤ S * (S + x) - 2 * (c * c) ∧
    (3 * S - gam) - (S - x) = 0 ∧
    (2 * S - gam) * (2 * S - gam - x) - 2 * (c * c) = 0 := by
  dsimp only
  refine ⟨by omega, ?_, by omega, ?_⟩
  · have hprod : 0 ≤ (2 * gam - 3 * S) * (3 * S - gam) := Int.mul_nonneg (by omega) (by omega)
    have hid :
        S * (S + (gam - 2 * S)) - 2 * ((2 * S - gam) * (2 * S - gam)) =
        (2 * gam - 3 * S) * (3 * S - gam) := by
      simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
        pullV S 2, pullV gam 2, pullV S 3, pullV gam 3, Int.mul_comm gam S]
      omega
    omega
  · have h : 2 * S - gam - (gam - 2 * S) = 2 * (2 * S - gam) := by omega
    rw [h, pullV (2 * S - gam) 2]; omega

/-- Exact cutoff M_3(gamma) = 0 at gamma = 2S: the cap 2 c^2 <= 0 forces c = 0. -/
theorem gram3_cutoff_zero (S c x gam : Int)
    (hgam : 2 * S ≤ gam) (hdiag : gam ≤ 2 * S)
    (hcap : 2 * (c * c) ≤ (2 * S - gam) * (2 * S - gam - x)) :
    c = 0 := by
  have heq : 2 * S - gam = 0 := by omega
  rw [heq] at hcap
  have hnn : 0 ≤ c * c := sq_nonneg c
  have hzero : c * c = 0 := by omega
  by_cases hc : c = 0
  · exact hc
  · have hpos : 0 < c * c := by
      by_cases h : 0 < c
      · exact Int.mul_pos h h
      · have hneg : 0 < -c := by omega
        have : (-c) * (-c) = c * c := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        rw [← this]
        exact Int.mul_pos hneg hneg
    omega

/-! ## Section 3: Exact Universal Circulant Polytope Maxima for g = 3 and g = 4 (All Phases) -/

/-- Exact universal Phase I (0 <= gam <= 3S/2) upper bound for g=3 circulant spectral radius:
    for ALL l0, l1, l2 in [0, 3S - gam] with l0 + l1 + l2 = 3S,
    |l0 + l1 w + l2 w^2|^2 = l0^2 + l1^2 + l2^2 - l0 l1 - l1 l2 - l2 l0 <= 9 S^2 - 9 S gam + 3 gam^2. -/
theorem circulant_g3_phase1_upper_bound (S gam l0 l1 l2 : Int)
    (_hgam_lo : 0 ≤ gam) (_hgam_hi : 2 * gam ≤ 3 * S)
    (h0_lo : 0 ≤ l0) (h1_lo : 0 ≤ l1) (h2_lo : 0 ≤ l2)
    (h0_hi : l0 ≤ 3 * S - gam) (h1_hi : l1 ≤ 3 * S - gam) (h2_hi : l2 ≤ 3 * S - gam)
    (hsum : l0 + l1 + l2 = 3 * S) :
    l0 * l0 + l1 * l1 + l2 * l2 - l0 * l1 - l1 * l2 - l2 * l0 ≤
    9 * S * S - 9 * S * gam + 3 * gam * gam := by
  suffices hsq : l0 * l0 + l1 * l1 + l2 * l2 ≤ (3 * S - gam) * (3 * S - gam) + gam * gam by
    have hsumsq : (l0 + l1 + l2) * (l0 + l1 + l2) = (3 * S) * (3 * S) := by rw [hsum]
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, pullV S 3,
      Int.mul_comm l1 l0, Int.mul_comm l2 l0, Int.mul_comm l2 l1] at hsumsq
    have hrhs : (3 * S - gam) * (3 * S - gam) + gam * gam = 9 * (S * S) - 6 * (S * gam) + 2 * (gam * gam) := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, pullV S 3, pullV gam 3, Int.mul_comm gam S]
      omega
    have hlhs_s : 9 * S * S = 9 * (S * S) := Int.mul_assoc 9 S S
    have hlhs_g : 9 * S * gam = 9 * (S * gam) := Int.mul_assoc 9 S gam
    have hlhs_g2 : 3 * gam * gam = 3 * (gam * gam) := Int.mul_assoc 3 gam gam
    rw [hlhs_s, hlhs_g, hlhs_g2, Int.mul_comm l2 l0]
    rw [hrhs] at hsq
    omega
  by_cases h0 : gam ≤ l0
  · have ha : 0 ≤ (3 * S - gam - l0) * (l0 - gam) := Int.mul_nonneg (by omega) (by omega)
    have hb : 0 ≤ l1 * l2 := Int.mul_nonneg h1_lo h2_lo
    have h12 : l1 + l2 = 3 * S - l0 := by omega
    have h12sq : (l1 + l2) * (l1 + l2) = (3 * S - l0) * (3 * S - l0) := by rw [h12]
    simp only [Int.mul_add, Int.add_mul, Int.mul_comm l2 l1] at h12sq
    have hid :
        (3 * S - gam) * (3 * S - gam) + gam * gam - (l0 * l0 + (3 * S - l0) * (3 * S - l0)) =
        2 * ((3 * S - gam - l0) * (l0 - gam)) := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, pullV S 3, pullV gam 3, pullV l0 3,
        Int.mul_comm gam S, Int.mul_comm l0 S, Int.mul_comm l0 gam]
      omega
    omega
  · by_cases h1 : gam ≤ l1
    · have ha : 0 ≤ (3 * S - gam - l1) * (l1 - gam) := Int.mul_nonneg (by omega) (by omega)
      have hb : 0 ≤ l0 * l2 := Int.mul_nonneg h0_lo h2_lo
      have h02 : l0 + l2 = 3 * S - l1 := by omega
      have h02sq : (l0 + l2) * (l0 + l2) = (3 * S - l1) * (3 * S - l1) := by rw [h02]
      simp only [Int.mul_add, Int.add_mul, Int.mul_comm l2 l0] at h02sq
      have hid :
          (3 * S - gam) * (3 * S - gam) + gam * gam - (l1 * l1 + (3 * S - l1) * (3 * S - l1)) =
          2 * ((3 * S - gam - l1) * (l1 - gam)) := by
        simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, pullV S 3, pullV gam 3, pullV l1 3,
          Int.mul_comm gam S, Int.mul_comm l1 S, Int.mul_comm l1 gam]
        omega
      omega
    · by_cases h2 : gam ≤ l2
      · have ha : 0 ≤ (3 * S - gam - l2) * (l2 - gam) := Int.mul_nonneg (by omega) (by omega)
        have hb : 0 ≤ l0 * l1 := Int.mul_nonneg h0_lo h1_lo
        have h01 : l0 + l1 = 3 * S - l2 := by omega
        have h01sq : (l0 + l1) * (l0 + l1) = (3 * S - l2) * (3 * S - l2) := by rw [h01]
        simp only [Int.mul_add, Int.add_mul, Int.mul_comm l1 l0] at h01sq
        have hid :
            (3 * S - gam) * (3 * S - gam) + gam * gam - (l2 * l2 + (3 * S - l2) * (3 * S - l2)) =
            2 * ((3 * S - gam - l2) * (l2 - gam)) := by
          simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, pullV S 3, pullV gam 3, pullV l2 3,
            Int.mul_comm gam S, Int.mul_comm l2 S, Int.mul_comm l2 gam]
          omega
        omega
      · have hp0 : 0 ≤ l0 * (gam - l0) := Int.mul_nonneg h0_lo (by omega)
        have hp1 : 0 ≤ l1 * (gam - l1) := Int.mul_nonneg h1_lo (by omega)
        have hp2 : 0 ≤ l2 * (gam - l2) := Int.mul_nonneg h2_lo (by omega)
        have hgap : 0 ≤ (3 * S - gam) * (3 * S - 2 * gam) := Int.mul_nonneg (by omega) (by omega)
        have hgl : (l0 + l1 + l2) * gam = (3 * S) * gam := by rw [hsum]
        simp only [Int.add_mul] at hgl
        simp only [Int.mul_sub] at hp0 hp1 hp2
        have hid :
            (3 * S - gam) * (3 * S - gam) + gam * gam - (3 * S) * gam =
            (3 * S - gam) * (3 * S - 2 * gam) := by
          simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc,
            pullV S 2, pullV gam 2, pullV S 3, pullV gam 3, Int.mul_comm gam S]
          omega
        omega

/-- Exact universal Phase II (3S/2 <= gam <= 2S) upper bound for g=3 circulant spectral radius:
    for ALL l0, l1, l2 in [0, 3S - gam] with l0 + l1 + l2 = 3S,
    |l0 + l1 w + l2 w^2|^2 <= 9 (2S - gam)^2. -/
theorem circulant_g3_phase2_upper_bound (S gam l0 l1 l2 : Int)
    (h0_hi : l0 ≤ 3 * S - gam) (h1_hi : l1 ≤ 3 * S - gam) (h2_hi : l2 ≤ 3 * S - gam)
    (hsum : l0 + l1 + l2 = 3 * S) :
    l0 * l0 + l1 * l1 + l2 * l2 - l0 * l1 - l1 * l2 - l2 * l0 ≤
    9 * ((2 * S - gam) * (2 * S - gam)) := by
  let M := 3 * S - gam
  let y0 := M - l0
  let y1 := M - l1
  let y2 := M - l2
  have hy0 : 0 ≤ y0 := by omega
  have hy1 : 0 ≤ y1 := by omega
  have hy2 : 0 ≤ y2 := by omega
  have hysum : y0 + y1 + y2 = 3 * (2 * S - gam) := by dsimp only [y0, y1, y2, M]; omega
  have hysq : (y0 + y1 + y2) * (y0 + y1 + y2) = (3 * (2 * S - gam)) * (3 * (2 * S - gam)) := by
    rw [hysum]
  have hshift :
      l0 * l0 + l1 * l1 + l2 * l2 - l0 * l1 - l1 * l2 - l2 * l0 =
      y0 * y0 + y1 * y1 + y2 * y2 - y0 * y1 - y1 * y2 - y0 * y2 := by
    dsimp only [y0, y1, y2]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_comm l0 M, Int.mul_comm l1 M, Int.mul_comm l2 M,
      Int.mul_comm l2 l0]
    omega
  have h01 : 0 ≤ y0 * y1 := Int.mul_nonneg hy0 hy1
  have h12 : 0 ≤ y1 * y2 := Int.mul_nonneg hy1 hy2
  have h20 : 0 ≤ y0 * y2 := Int.mul_nonneg hy0 hy2
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, pullV (2 * S - gam) 3,
    Int.mul_comm y1 y0, Int.mul_comm y2 y0, Int.mul_comm y2 y1] at hysq
  rw [hshift]
  omega

/-- Universal g=3 real-eigenvalue (theta=0) upper bound: when l1 = l2,
    2(l0 - l1) <= 3(2S - gam). -/
theorem circulant_g3_real_ev_theta0_upper (S gam l0 l1 : Int)
    (h0_hi : l0 ≤ 3 * S - gam) (hsum : l0 + 2 * l1 = 3 * S) :
    2 * (l0 - l1) ≤ 3 * (2 * S - gam) := by
  omega

/-- Universal g=3 real-eigenvalue (theta=pi) upper bound: when l0 = l1,
    2(l0 - l2) <= 3S and l0 - l2 <= 3(2S - gam). -/
theorem circulant_g3_real_ev_thetapi_upper (S gam l0 l2 : Int)
    (h0_hi : l0 ≤ 3 * S - gam) (h2_lo : 0 ≤ l2) (hsum : 2 * l0 + l2 = 3 * S) :
    2 * (l0 - l2) ≤ 3 * S ∧ l0 - l2 ≤ 3 * (2 * S - gam) :=
  ⟨by omega, by omega⟩

/-- Helper lemma for g=4 circulant polytope: (u - v)^2 <= min((u+v)^2, (2M - (u+v))^2). -/
private theorem abs_diff_sq_le_sum_and_comp (M u v : Int)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (huM : u ≤ M) (hvM : v ≤ M) :
    (u - v) * (u - v) ≤ (u + v) * (u + v) ∧
    (u - v) * (u - v) ≤ (2 * M - (u + v)) * (2 * M - (u + v)) := by
  constructor
  · have h : 0 ≤ 4 * (u * v) := Int.mul_nonneg (by omega) (Int.mul_nonneg hu0 hv0)
    have hid : (u + v) * (u + v) - (u - v) * (u - v) = 4 * (u * v) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm v u]
      omega
    omega
  · have h : 0 ≤ 4 * ((M - u) * (M - v)) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    have hid : (2 * M - (u + v)) * (2 * M - (u + v)) - (u - v) * (u - v) =
               4 * ((M - u) * (M - v)) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
        pullV M 2, pullV u 2, pullV v 2, Int.mul_comm u M, Int.mul_comm v M, Int.mul_comm v u]
      omega
    omega

/-- Exact universal Phase I (0 <= gam <= 2S) upper bound for g=4 circulant spectral radius:
    (l0 - l2)^2 + (l1 - l3)^2 <= (4S - gam)^2 + gam^2. -/
theorem circulant_g4_phase1_upper_bound (S gam l0 l1 l2 l3 : Int)
    (_hgam_lo : 0 ≤ gam) (_hgam_hi : gam ≤ 2 * S)
    (h0_lo : 0 ≤ l0) (h1_lo : 0 ≤ l1) (h2_lo : 0 ≤ l2) (h3_lo : 0 ≤ l3)
    (h0_hi : l0 ≤ 4 * S - gam) (h1_hi : l1 ≤ 4 * S - gam)
    (h2_hi : l2 ≤ 4 * S - gam) (h3_hi : l3 ≤ 4 * S - gam)
    (hsum : l0 + l1 + l2 + l3 = 4 * S) :
    (l0 - l2) * (l0 - l2) + (l1 - l3) * (l1 - l3) ≤
    (4 * S - gam) * (4 * S - gam) + gam * gam := by
  let M := 4 * S - gam
  change (l0 - l2) * (l0 - l2) + (l1 - l3) * (l1 - l3) ≤ M * M + gam * gam
  have ha := abs_diff_sq_le_sum_and_comp M l0 l2 h0_lo h2_lo h0_hi h2_hi
  have hb := abs_diff_sq_le_sum_and_comp M l1 l3 h1_lo h3_lo h1_hi h3_hi
  have hsum_ab : l1 + l3 = M + gam - (l0 + l2) := by dsimp only [M]; omega
  let a := l0 + l2
  have ha1 : (l0 - l2) * (l0 - l2) ≤ a * a := ha.1
  have ha2 : (l0 - l2) * (l0 - l2) ≤ (2 * M - a) * (2 * M - a) := ha.2
  have hb1 : (l1 - l3) * (l1 - l3) ≤ (M + gam - a) * (M + gam - a) := by
    rw [← hsum_ab]; exact hb.1
  have hb2 : (l1 - l3) * (l1 - l3) ≤ (M - gam + a) * (M - gam + a) := by
    have heq : 2 * M - (l1 + l3) = M - gam + a := by dsimp only [a]; omega
    rw [← heq]; exact hb.2
  by_cases haM : a ≤ M
  · by_cases hbM : M + gam - a ≤ M
    · have hp : 0 ≤ (M - a) * (a - gam) := Int.mul_nonneg (by omega) (by omega)
      have hid : M * M + gam * gam - (a * a + (M + gam - a) * (M + gam - a)) =
                 2 * ((M - a) * (a - gam)) := by
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
          Int.mul_comm gam M, Int.mul_comm a M, Int.mul_comm a gam]
        omega
      omega
    · have hp : 0 ≤ (gam - a) * (M + a) := Int.mul_nonneg (by omega) (by omega)
      have hid : M * M + gam * gam - (a * a + (M - gam + a) * (M - gam + a)) =
                 2 * ((gam - a) * (M + a)) := by
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
          Int.mul_comm gam M, Int.mul_comm a M, Int.mul_comm a gam]
        omega
      omega
  · have hp : 0 ≤ (a - M) * (2 * M + gam - a) := Int.mul_nonneg (by omega) (by omega)
    have hid : M * M + gam * gam - ((2 * M - a) * (2 * M - a) + (M + gam - a) * (M + gam - a)) =
               2 * ((a - M) * (2 * M + gam - a)) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
        pullV M 2, pullV a 2, Int.mul_comm gam M, Int.mul_comm a M, Int.mul_comm a gam]
      omega
    omega

/-- Exact universal Phase II (2S <= gam <= 8S/3) upper bound for g=4 circulant spectral radius:
    (l0 - l2)^2 + (l1 - l3)^2 <= (8S - 3 gam)^2 + (4S - gam)^2. -/
theorem circulant_g4_phase2_upper_bound (S gam l0 l1 l2 l3 : Int)
    (_hgam_lo : 2 * S ≤ gam) (_hgam_hi : 3 * gam ≤ 8 * S)
    (h0_lo : 0 ≤ l0) (h1_lo : 0 ≤ l1) (h2_lo : 0 ≤ l2) (h3_lo : 0 ≤ l3)
    (h0_hi : l0 ≤ 4 * S - gam) (h1_hi : l1 ≤ 4 * S - gam)
    (h2_hi : l2 ≤ 4 * S - gam) (h3_hi : l3 ≤ 4 * S - gam)
    (hsum : l0 + l1 + l2 + l3 = 4 * S) :
    (l0 - l2) * (l0 - l2) + (l1 - l3) * (l1 - l3) ≤
    (8 * S - 3 * gam) * (8 * S - 3 * gam) + (4 * S - gam) * (4 * S - gam) := by
  let M := 4 * S - gam
  have htarget : 8 * S - 3 * gam = 2 * M - gam := by dsimp only [M]; omega
  rw [htarget]
  change (l0 - l2) * (l0 - l2) + (l1 - l3) * (l1 - l3) ≤ (2 * M - gam) * (2 * M - gam) + M * M
  have ha := abs_diff_sq_le_sum_and_comp M l0 l2 h0_lo h2_lo h0_hi h2_hi
  have hb := abs_diff_sq_le_sum_and_comp M l1 l3 h1_lo h3_lo h1_hi h3_hi
  have hsum_ab : l1 + l3 = M + gam - (l0 + l2) := by dsimp only [M]; omega
  let a := l0 + l2
  have ha1 : (l0 - l2) * (l0 - l2) ≤ a * a := ha.1
  have ha2 : (l0 - l2) * (l0 - l2) ≤ (2 * M - a) * (2 * M - a) := ha.2
  have hb1 : (l1 - l3) * (l1 - l3) ≤ (M + gam - a) * (M + gam - a) := by
    rw [← hsum_ab]; exact hb.1
  have hb2 : (l1 - l3) * (l1 - l3) ≤ (M - gam + a) * (M - gam + a) := by
    have heq : 2 * M - (l1 + l3) = M - gam + a := by dsimp only [a]; omega
    rw [← heq]; exact hb.2
  by_cases haM : a ≤ M
  · have h1 : 0 ≤ (M - a) * (2 * M - gam + a) := Int.mul_nonneg (by omega) (by omega)
    have hid : (2 * M - gam) * (2 * M - gam) + M * M - (a * a + (M - gam + a) * (M - gam + a)) =
               2 * ((M - a) * (2 * M - gam + a)) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
        pullV M 2, pullV gam 2, pullV a 2, Int.mul_comm gam M, Int.mul_comm a M, Int.mul_comm a gam]
      omega
    omega
  · by_cases hbM : M + gam - a ≤ M
    · have h1 : 0 ≤ (a - gam) * (3 * M - a) := Int.mul_nonneg (by omega) (by omega)
      have hid : (2 * M - gam) * (2 * M - gam) + M * M -
                 ((2 * M - a) * (2 * M - a) + (M + gam - a) * (M + gam - a)) =
                 2 * ((a - gam) * (3 * M - a)) := by
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
          pullV M 2, pullV gam 2, pullV a 2, pullV gam 3, pullV a 3,
          Int.mul_comm gam M, Int.mul_comm a M, Int.mul_comm a gam]
        omega
      omega
    · have h1 : 0 ≤ (a - M) * (gam - a) := Int.mul_nonneg (by omega) (by omega)
      have hid : (2 * M - gam) * (2 * M - gam) + M * M -
                 ((2 * M - a) * (2 * M - a) + (M - gam + a) * (M - gam + a)) =
                 2 * ((a - M) * (gam - a)) := by
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
          pullV M 2, pullV gam 2, pullV a 2, Int.mul_comm gam M, Int.mul_comm a M, Int.mul_comm a gam]
        omega
      omega

/-- Exact universal Phase III (8S/3 <= gam <= 3S) upper bound for g=4 circulant spectral radius:
    (l0 - l2)^2 + (l1 - l3)^2 <= 16 (3S - gam)^2. -/
theorem circulant_g4_phase3_upper_bound (S gam l0 l1 l2 l3 : Int)
    (h0_lo : 0 ≤ l0) (h1_lo : 0 ≤ l1) (h2_lo : 0 ≤ l2) (h3_lo : 0 ≤ l3)
    (h0_hi : l0 ≤ 4 * S - gam) (h1_hi : l1 ≤ 4 * S - gam)
    (h2_hi : l2 ≤ 4 * S - gam) (h3_hi : l3 ≤ 4 * S - gam)
    (hsum : l0 + l1 + l2 + l3 = 4 * S) :
    (l0 - l2) * (l0 - l2) + (l1 - l3) * (l1 - l3) ≤
    16 * ((3 * S - gam) * (3 * S - gam)) := by
  let M := 4 * S - gam
  have ha := abs_diff_sq_le_sum_and_comp M l0 l2 h0_lo h2_lo h0_hi h2_hi
  have hb := abs_diff_sq_le_sum_and_comp M l1 l3 h1_lo h3_lo h1_hi h3_hi
  let u := 2 * M - (l0 + l2)
  let v := 2 * M - (l1 + l3)
  have hu : 0 ≤ u := by dsimp only [u, M]; omega
  have hv : 0 ≤ v := by dsimp only [v, M]; omega
  have huv : u + v = 4 * (3 * S - gam) := by dsimp only [u, v, M]; omega
  have hsq : (u + v) * (u + v) = (4 * (3 * S - gam)) * (4 * (3 * S - gam)) := by rw [huv]
  have h1 : 0 ≤ u * v := Int.mul_nonneg hu hv
  have h16 : (4 * (3 * S - gam)) * (4 * (3 * S - gam)) = 16 * ((3 * S - gam) * (3 * S - gam)) := by
    simp only [Int.mul_assoc, pullV (3 * S - gam) 4]
    omega
  simp only [Int.mul_add, Int.add_mul, Int.mul_comm v u] at hsq
  have ha2 : (l0 - l2) * (l0 - l2) ≤ u * u := ha.2
  have hb2 : (l1 - l3) * (l1 - l3) ≤ v * v := hb.2
  omega

/-! ## Section 4: Holonomy Separation, Skew-Toeplitz Berry Bounds, and Trace Identities -/

/-- Exact g=3 Phase-1 Pancharatnam-Berry holonomy separation identity:
    (1 - gam + gam^2/3) - (1 - gam/2)^2 = gam^2 / 12 (scaled by 12 S^2). -/
theorem holonomy_separation_g3_phase1 (S gam : Int) :
    4 * (3 * S * S - 3 * S * gam + gam * gam) - 3 * ((2 * S - gam) * (2 * S - gam)) =
    gam * gam := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    pullV S 2, pullV gam 2, Int.mul_comm gam S]
  omega

/-- Exact g=3 Plateau-region holonomy separation identity:
    (1 - gam + gam^2/3) - 1/4 = (3/2 - gam)^2 / 3 (scaled by 12 S^2). -/
theorem holonomy_separation_g3_plateau (S gam : Int) :
    4 * (3 * S * S - 3 * S * gam + gam * gam) - 3 * (S * S) =
    (3 * S - 2 * gam) * (3 * S - 2 * gam) := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    pullV S 2, pullV gam 2, pullV S 3, pullV gam 3, Int.mul_comm gam S]
  omega

/-- Exact g=3 peak holonomy enhancement at gam = S: rho_3(1)^2 / rho_3^{real-ev}(1)^2 = 64/27 > 2. -/
theorem holonomy_peak_g3_ratio : 64 > 2 * 27 := by omega

/-- Exact g=4 Phase-1 holonomy separation identity:
    (1 - gam(4-gam)/8) - (1 - gam/4)^2 = gam^2 / 16 (scaled by 16 S^2). -/
theorem holonomy_separation_g4_phase1 (S gam : Int) :
    (16 * S * S - 8 * S * gam + 2 * gam * gam) - (4 * S - gam) * (4 * S - gam) =
    gam * gam := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, pullV S 4, pullV gam 4, Int.mul_comm gam S]
  omega

/-- Exact g=6 Phase-1 holonomy separation identity:
    (1 - gam(6-gam)/36) - (1 - gam/12)^2 = gam^2 / 48 (scaled by 144 S^2). -/
theorem holonomy_separation_g6_phase1 (S gam : Int) :
    4 * (36 * S * S - 6 * S * gam + gam * gam) - (12 * S - gam) * (12 * S - gam) =
    3 * (gam * gam) := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    pullV S 12, pullV gam 12, Int.mul_comm gam S]
  omega

/-- Universal g=3 (n=2) skew-Toeplitz Pancharatnam-Berry area inequality (exact cot(pi/4) = 1):
    2 |Im <u1, u2>| <= ||u1||^2 + ||u2||^2 for all complex coordinates u_k = a_k + i b_k. -/
theorem skew_toeplitz_berry_g3 (a1 b1 a2 b2 : Int) :
    2 * (a1 * b2 - b1 * a2) ≤ (a1 * a1 + b1 * b1) + (a2 * a2 + b2 * b2) ∧
    -(2 * (a1 * b2 - b1 * a2)) ≤ (a1 * a1 + b1 * b1) + (a2 * a2 + b2 * b2) := by
  constructor
  · have h1 : 0 ≤ (a1 - b2) * (a1 - b2) := sq_nonneg _
    have h2 : 0 ≤ (b1 + a2) * (b1 + a2) := sq_nonneg _
    have hid : (a1 * a1 + b1 * b1) + (a2 * a2 + b2 * b2) - 2 * (a1 * b2 - b1 * a2) =
               (a1 - b2) * (a1 - b2) + (b1 + a2) * (b1 + a2) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
        Int.mul_comm b2 a1, Int.mul_comm a2 b1]
      omega
    omega
  · have h1 : 0 ≤ (a1 + b2) * (a1 + b2) := sq_nonneg _
    have h2 : 0 ≤ (b1 - a2) * (b1 - a2) := sq_nonneg _
    have hid : (a1 * a1 + b1 * b1) + (a2 * a2 + b2 * b2) + 2 * (a1 * b2 - b1 * a2) =
               (a1 + b2) * (a1 + b2) + (b1 - a2) * (b1 - a2) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
        Int.mul_comm b2 a1, Int.mul_comm a2 b1]
      omega
    omega

/-- Constructive 3-dimensional Cauchy-Schwarz inequality over Int (zero Classical.choice). -/
private theorem cs3 (p1 p2 p3 q1 q2 q3 : Int) :
    (p1 * q1 + p2 * q2 + p3 * q3) * (p1 * q1 + p2 * q2 + p3 * q3) ≤
    (p1 * p1 + p2 * p2 + p3 * p3) * (q1 * q1 + q2 * q2 + q3 * q3) := by
  have h1 : 0 ≤ (p1 * q2 - p2 * q1) * (p1 * q2 - p2 * q1) := sq_nonneg _
  have h2 : 0 ≤ (p1 * q3 - p3 * q1) * (p1 * q3 - p3 * q1) := sq_nonneg _
  have h3 : 0 ≤ (p2 * q3 - p3 * q2) * (p2 * q3 - p3 * q2) := sq_nonneg _
  have hid :
      (p1 * p1 + p2 * p2 + p3 * p3) * (q1 * q1 + q2 * q2 + q3 * q3) -
      (p1 * q1 + p2 * q2 + p3 * q3) * (p1 * q1 + p2 * q2 + p3 * q3) =
      (p1 * q2 - p2 * q1) * (p1 * q2 - p2 * q1) +
      (p1 * q3 - p3 * q1) * (p1 * q3 - p3 * q1) +
      (p2 * q3 - p3 * q2) * (p2 * q3 - p3 * q2) := by
    have t1 : (p1 * q1) * (p2 * q2) = (p1 * q2) * (p2 * q1) := by ac_rfl
    have t2 : (p1 * q1) * (p3 * q3) = (p1 * q3) * (p3 * q1) := by ac_rfl
    have t3 : (p2 * q2) * (p3 * q3) = (p2 * q3) * (p3 * q2) := by ac_rfl
    have s11 : (p1 * p1) * (q1 * q1) = (p1 * q1) * (p1 * q1) := by ac_rfl
    have s12 : (p1 * p1) * (q2 * q2) = (p1 * q2) * (p1 * q2) := by ac_rfl
    have s13 : (p1 * p1) * (q3 * q3) = (p1 * q3) * (p1 * q3) := by ac_rfl
    have s21 : (p2 * p2) * (q1 * q1) = (p2 * q1) * (p2 * q1) := by ac_rfl
    have s22 : (p2 * p2) * (q2 * q2) = (p2 * q2) * (p2 * q2) := by ac_rfl
    have s23 : (p2 * p2) * (q3 * q3) = (p2 * q3) * (p2 * q3) := by ac_rfl
    have s31 : (p3 * p3) * (q1 * q1) = (p3 * q1) * (p3 * q1) := by ac_rfl
    have s32 : (p3 * p3) * (q2 * q2) = (p3 * q2) * (p3 * q2) := by ac_rfl
    have s33 : (p3 * p3) * (q3 * q3) = (p3 * q3) * (p3 * q3) := by ac_rfl
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
      Int.mul_comm (p2 * q2) (p1 * q1), Int.mul_comm (p3 * q3) (p1 * q1),
      Int.mul_comm (p3 * q3) (p2 * q2), Int.mul_comm (p2 * q1) (p1 * q2),
      Int.mul_comm (p3 * q1) (p1 * q3), Int.mul_comm (p3 * q2) (p2 * q3),
      t1, t2, t3, s11, s12, s13, s21, s22, s23, s31, s32, s33]
    omega
  omega

/-- Constructive 6-dimensional Cauchy-Schwarz inequality over Int (zero Classical.choice). -/
private theorem cauchy_schwarz_6 (u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6 : Int) :
    (u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4 + u5 * v5 + u6 * v6) *
    (u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4 + u5 * v5 + u6 * v6) ≤
    (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6) *
    (v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4 + v5 * v5 + v6 * v6) := by
  let sA := u1 * u1 + u2 * u2 + u3 * u3
  let sB := u4 * u4 + u5 * u5 + u6 * u6
  let sC := v1 * v1 + v2 * v2 + v3 * v3
  let sD := v4 * v4 + v5 * v5 + v6 * v6
  let d1 := u1 * v1 + u2 * v2 + u3 * v3
  let d2 := u4 * v4 + u5 * v5 + u6 * v6
  have h1 : d1 * d1 ≤ sA * sC := cs3 u1 u2 u3 v1 v2 v3
  have h2 : d2 * d2 ≤ sB * sD := cs3 u4 u5 u6 v4 v5 v6
  have hsA : 0 ≤ sA := Int.add_nonneg (Int.add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hsB : 0 ≤ sB := Int.add_nonneg (Int.add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hsC : 0 ≤ sC := Int.add_nonneg (Int.add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hsD : 0 ≤ sD := Int.add_nonneg (Int.add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hcross : 2 * (d1 * d2) ≤ sA * sD + sB * sC := by
    have hrhs_nn : 0 ≤ sA * sD + sB * sC :=
      Int.add_nonneg (Int.mul_nonneg hsA hsD) (Int.mul_nonneg hsB hsC)
    by_cases hle : 2 * (d1 * d2) ≤ sA * sD + sB * sC
    · exact hle
    · have ha : 0 < 2 * (d1 * d2) - (sA * sD + sB * sC) := by omega
      have hb : 0 < 2 * (d1 * d2) + (sA * sD + sB * sC) := by omega
      have hmul := Int.mul_pos ha hb
      have hdiff_sq :
          (2 * (d1 * d2) - (sA * sD + sB * sC)) * (2 * (d1 * d2) + (sA * sD + sB * sC)) =
          (2 * (d1 * d2)) * (2 * (d1 * d2)) - (sA * sD + sB * sC) * (sA * sD + sB * sC) := by
        simp only [Int.mul_add, Int.sub_mul, Int.mul_comm (sA * sD + sB * sC) (2 * (d1 * d2))]
        omega
      have hsq_gt : (sA * sD + sB * sC) * (sA * sD + sB * sC) < (2 * (d1 * d2)) * (2 * (d1 * d2)) := by
        omega
      have hd2 : 0 ≤ d2 * d2 := sq_nonneg _
      have hsAC : 0 ≤ sA * sC := Int.mul_nonneg hsA hsC
      have hstep1 : (d1 * d1) * (d2 * d2) ≤ (sA * sC) * (d2 * d2) := by
        have hp := Int.mul_nonneg (show 0 ≤ sA * sC - d1 * d1 by omega) hd2
        rw [Int.sub_mul] at hp; omega
      have hstep2 : (sA * sC) * (d2 * d2) ≤ (sA * sC) * (sB * sD) := by
        have hp := Int.mul_nonneg hsAC (show 0 ≤ sB * sD - d2 * d2 by omega)
        rw [Int.mul_sub] at hp; omega
      have hamgm : 4 * ((sA * sC) * (sB * sD)) ≤ (sA * sD + sB * sC) * (sA * sD + sB * sC) := by
        have hsq : 0 ≤ (sA * sD - sB * sC) * (sA * sD - sB * sC) := sq_nonneg _
        have hperm : (sA * sD) * (sB * sC) = (sA * sC) * (sB * sD) := by ac_rfl
        have hid : (sA * sD + sB * sC) * (sA * sD + sB * sC) - 4 * ((sA * sC) * (sB * sD)) =
                   (sA * sD - sB * sC) * (sA * sD - sB * sC) := by
          simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
            Int.mul_comm (sB * sC) (sA * sD), hperm]
          omega
        omega
      have heq4 : (2 * (d1 * d2)) * (2 * (d1 * d2)) = 4 * ((d1 * d1) * (d2 * d2)) := by
        have : (2 * (d1 * d2)) * (2 * (d1 * d2)) = (2 * 2) * ((d1 * d1) * (d2 * d2)) := by ac_rfl
        exact this
      omega
  have hid_tot :
      (sA + sB) * (sC + sD) - (d1 + d2) * (d1 + d2) =
      (sA * sC - d1 * d1) + (sB * sD - d2 * d2) + (sA * sD + sB * sC - 2 * (d1 * d2)) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_comm d2 d1]
    omega
  have hsum_eq : u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4 + u5 * v5 + u6 * v6 = d1 + d2 := by
    dsimp only [d1, d2]; omega
  have hu_eq : u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 = sA + sB := by
    dsimp only [sA, sB]; omega
  have hv_eq : v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4 + v5 * v5 + v6 * v6 = sC + sD := by
    dsimp only [sC, sD]; omega
  rw [hsum_eq, hu_eq, hv_eq]
  omega

/-- Universal g=4 (n=3) skew-Toeplitz Pancharatnam-Berry area inequality (exact cot^2(pi/6) = 3):
    4 (Im(<u1,u2> + <u1,u3> + <u2,u3>))^2 <= 3 (||u1||^2 + ||u2||^2 + ||u3||^2)^2. -/
theorem skew_toeplitz_berry_g4 (a1 b1 a2 b2 a3 b3 : Int) :
    let area := (a1 * b2 - b1 * a2) + (a1 * b3 - b1 * a3) + (a2 * b3 - b2 * a3)
    let normsq := (a1 * a1 + b1 * b1) + (a2 * a2 + b2 * b2) + (a3 * a3 + b3 * b3)
    4 * (area * area) ≤ 3 * (normsq * normsq) := by
  intro area normsq
  let wa1 := -b2 - b3; let wb1 := a2 + a3
  let wa2 := b1 - b3;  let wb2 := -a1 + a3
  let wa3 := b1 + b2;  let wb3 := -a1 - a2
  let wnormsq := wa1 * wa1 + wb1 * wb1 + wa2 * wa2 + wb2 * wb2 + wa3 * wa3 + wb3 * wb3
  have h1 : 0 ≤ (a1 - a2 + a3) * (a1 - a2 + a3) + (b1 - b2 + b3) * (b1 - b2 + b3) :=
    Int.add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hid1 : 3 * normsq - wnormsq =
      (a1 - a2 + a3) * (a1 - a2 + a3) + (b1 - b2 + b3) * (b1 - b2 + b3) := by
    dsimp only [normsq, wnormsq, wa1, wb1, wa2, wb2, wa3, wb3]
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_neg,
      Int.mul_comm a2 a1, Int.mul_comm a3 a1, Int.mul_comm a3 a2,
      Int.mul_comm b2 b1, Int.mul_comm b3 b1, Int.mul_comm b3 b2]
    omega
  have hwnorm : wnormsq ≤ 3 * normsq := by omega
  have hdot : -(2 * area) = a1 * wa1 + b1 * wb1 + a2 * wa2 + b2 * wb2 + a3 * wa3 + b3 * wb3 := by
    dsimp only [area, wa1, wb1, wa2, wb2, wa3, wb3]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg,
      Int.mul_comm b2 a1, Int.mul_comm b3 a1, Int.mul_comm b3 a2,
      Int.mul_comm a2 b1, Int.mul_comm a3 b1, Int.mul_comm a3 b2]
    omega
  have hcs_raw := cauchy_schwarz_6 a1 b1 a2 b2 a3 b3 wa1 wb1 wa2 wb2 wa3 wb3
  have hnorm_eq : a1 * a1 + b1 * b1 + a2 * a2 + b2 * b2 + a3 * a3 + b3 * b3 = normsq := by
    dsimp only [normsq]; omega
  rw [← hdot, hnorm_eq] at hcs_raw
  have h4sq : (-(2 * area)) * (-(2 * area)) = 4 * (area * area) := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have : (2 * area) * (2 * area) = (2 * 2) * (area * area) := by ac_rfl
    exact this
  have hcs : 4 * (area * area) ≤ normsq * wnormsq := by
    rw [← h4sq]; exact hcs_raw
  have hnorm_nn : 0 ≤ normsq := by
    dsimp only [normsq]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (sq_nonneg _) (sq_nonneg _))
      (Int.add_nonneg (sq_nonneg _) (sq_nonneg _))) (Int.add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hstep : normsq * wnormsq ≤ 3 * (normsq * normsq) := by
    have hmul_nn : 0 ≤ normsq * (3 * normsq - wnormsq) := Int.mul_nonneg hnorm_nn (by omega)
    rw [Int.mul_sub, pullV normsq 3] at hmul_nn
    omega
  exact Int.le_trans hcs hstep

/-- Exact trace cancellation identity powering the universal 1-sweep and spectral-radius SDP duals:
    (2(g - 1) - g * lam) + lam * (g - gam) = 2(g - 1) - lam * gam. -/
theorem path_sdp_trace_cancellation (g lam gam : Int) :
    (2 * (g - 1) - g * lam) + lam * (g - gam) = 2 * (g - 1) - lam * gam := by
  simp only [Int.mul_sub, Int.mul_comm lam g]
  omega

/-- Exact Grassmannian m-sweep algebraic block-cancellation identity for g = 3 (all m >= 1):
    m (2 a1^2 + 2 a2^2 + 2 a3^2 - 2 a1 a2 - 2 a2 a3) - 2 (m - 1) a1 a3 - a3^2 - a1^2
    = m ((a2 - a1)^2 + (a3 - a2)^2) + (m - 1) (a1 - a3)^2. -/
theorem grassmannian_msweep_coeff_identity (m a1 a2 a3 : Int) :
    m * (2 * a1 * a1 + 2 * a2 * a2 + 2 * a3 * a3 - 2 * a1 * a2 - 2 * a2 * a3)
      - 2 * (m - 1) * a1 * a3 - a3 * a3 - a1 * a1 =
    m * ((a2 - a1) * (a2 - a1) + (a3 - a2) * (a3 - a2)) +
    (m - 1) * ((a1 - a3) * (a1 - a3)) := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    pullV m 2, Int.mul_comm a2 a1, Int.mul_comm a3 a1, Int.mul_comm a3 a2]
  have c1 : m * (a1 * a3) = a1 * (a3 * m) := by ac_rfl
  have c2 : 2 * (m * (a1 * a3)) = 2 * (a1 * (a3 * m)) := congrArg (2 * ·) c1
  omega

end SharpDetectabilityHolonomy
