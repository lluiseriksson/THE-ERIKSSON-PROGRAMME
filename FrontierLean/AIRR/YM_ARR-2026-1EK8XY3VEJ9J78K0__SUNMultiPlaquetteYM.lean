/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1EK8XY3VEJ9J78K0/
  Paper: Volume-Uniform Exponential Mixing Collapse, Non-Abelian Bianchi Dimensional Jump, and Weak-Coupling Large-N Decay for Multi-Plaquette d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory
  Source: papers/2026/12/1E/ARR-2026-1EK8XY3VEJ9J78K0/src/lean/SUNMultiPlaquetteYM.lean (2026-12-13)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  SUNMultiPlaquetteYM.lean
  Standalone constructive pure-Init Lean 4.36.0 verification of the discrete
  integer, combinatorial, angle-range, and rational polynomial inequalities
  accompanying Cycle #43:

    "Volume-Uniform Exponential Mixing Collapse, Non-Abelian Bianchi
     Dimensional Jump, and Weak-Coupling Large-N Decay for Multi-Plaquette
     d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory"

  Scope: Pure-Init Lean 4.36.0 (zero Mathlib, zero sorryAx, zero
  Classical.choice, zero Lean.ofReduceBool). Certifies the discrete
  arithmetic, combinatorial, and rational-polynomial steps cited in
  Sections 2-6; continuous analysis, Lie theory, reflection positivity,
  and large-deviation steps are proved in the manuscript.

  Author: Lluis Eriksson
  License: MIT
-/

namespace SUNMultiPlaquetteYM

-- ============================================================================
-- 1. Multi-Plaquette Combinatorics & Center-Vortex Rank Threshold
-- ============================================================================

def starPlaqCount (d : Nat) : Nat := 2 * (d - 1)
def starLinkCount (d : Nat) : Nat := 1 + 3 * starPlaqCount d
def bianchiCubeCount (d : Nat) : Nat := 2 * (d - 2)
def disjointUnfrustratedFaces (d : Nat) : Nat := 4 * bianchiCubeCount d

theorem star_link_count_exact (d : Nat) (hd : 2 ≤ d) :
    starLinkCount d = 6 * d - 5 := by
  unfold starLinkCount starPlaqCount
  omega

theorem bianchi_cube_and_face_counts (d : Nat) (_hd : 2 ≤ d) :
    bianchiCubeCount 2 = 0 ∧
    bianchiCubeCount 3 = 2 ∧
    bianchiCubeCount 4 = 4 ∧
    disjointUnfrustratedFaces d = 8 * (d - 2) := by
  simp only [disjointUnfrustratedFaces, bianchiCubeCount]
  refine ⟨trivial, trivial, trivial, ?_⟩
  rw [← Nat.mul_assoc]

/-- Elementary center-vortex stability rank condition 4*1 < N iff N >= 5. -/
theorem center_vortex_hessian_threshold (N : Nat) :
    (4 * 1 < N ↔ 5 ≤ N) ∧ (4 * 1 = N ↔ N = 4) ∧ (2 ≤ N ∧ N < 4 ↔ N = 2 ∨ N = 3) := by
  refine ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩, ?_⟩
  constructor
  · intro ⟨h2, h4⟩
    match N with
    | 2 => exact Or.inl rfl
    | 3 => exact Or.inr rfl
    | 0 | 1 | _ + 4 => omega
  · intro h
    cases h with
    | inl h2 => subst h2; decide
    | inr h3 => subst h3; decide

/-- Exact combinatorial Foster 2-form rank identity on T_L^d (V = L^d >= 2, d >= 2):
    d * ((d - 1) * V - d + 1) + d * (d - 1) = d * ((d - 1) * V). -/
theorem foster_two_form_trace_identity (d V : Nat) (hd : 2 ≤ d) (hV : 2 ≤ V) :
    d * ((d - 1) * V - d + 1) + d * (d - 1) = d * ((d - 1) * V) := by
  have h1 : d ≤ (d - 1) * V := by
    have hV2 : (d - 1) * 2 ≤ (d - 1) * V := Nat.mul_le_mul_left (d - 1) hV
    omega
  have h2 : ((d - 1) * V - d + 1) + (d - 1) = (d - 1) * V := by omega
  calc
    d * ((d - 1) * V - d + 1) + d * (d - 1)
        = d * (((d - 1) * V - d + 1) + (d - 1)) := (Nat.mul_add d _ _).symm
    _   = d * ((d - 1) * V) := by rw [h2]

-- ============================================================================
-- 2. Eigenangle Shell B_{r*} KKT Inequalities & m_1(N) > 0 Algebra (All N >= 5)
-- ============================================================================

/-- Feasibility elimination for m = 1 interior coordinate in Proposition 3.1:
    With r* = (N - 3)/(N - 2) * pi, 2*pi - (N - 1)*r* <= -r* for all N >= 5
    (strictly < -r* for N >= 6, equality at N = 5). -/
theorem kkt_m1_infeasibility_all_N_ge_5 (N : Nat) (hN : 5 ≤ N) :
    (N = 5 → (N - 1) * (N - 3) = 2 * (N - 2) + (N - 3)) ∧
    (6 ≤ N → 2 * (N - 2) + (N - 3) < (N - 1) * (N - 3)) := by
  constructor
  · intro h5; subst h5; decide
  · intro h6
    have hk : ∃ k, N = k + 6 := ⟨N - 6, by omega⟩
    rcases hk with ⟨k, rfl⟩
    have hm1 : k + 6 - 1 = k + 5 := by omega
    have hm2 : k + 6 - 3 = k + 3 := by omega
    have hmul1 : (k + 6 - 1) * (k + 6 - 3) = (k + 5) * (k + 3) := by rw [hm1, hm2]
    have hmul2 : (k + 5) * (k + 3) = k * k + 8 * k + 15 := by
      have : (k + 5) * (k + 3) = k * (k + 3) + 5 * (k + 3) := Nat.add_mul k 5 (k + 3)
      rw [this, Nat.mul_add, Nat.mul_add]
      omega
    omega

/-- Exact bi-invariant eigenangle separation on dB_{r*}:
    r* - 2*pi/N = pi * ((N - 1)*(N - 4)) / (N*(N - 2)) > 0 for all N >= 5. -/
theorem shell_separation_positivity_all_N_ge_5 (N : Nat) (hN : 5 ≤ N) :
    N * (N - 3) = 2 * (N - 2) + (N - 1) * (N - 4) ∧ 0 < (N - 1) * (N - 4) := by
  have hk : ∃ k, N = k + 5 := ⟨N - 5, by omega⟩
  rcases hk with ⟨k, rfl⟩
  have hm1 : k + 5 - 3 = k + 2 := by omega
  have hm2 : k + 5 - 1 = k + 4 := by omega
  have hm3 : k + 5 - 4 = k + 1 := by omega
  have hL : (k + 5) * (k + 5 - 3) = (k + 5) * (k + 2) := by rw [hm1]
  have hR : (k + 5 - 1) * (k + 5 - 4) = (k + 4) * (k + 1) := by rw [hm2, hm3]
  have hExp1 : (k + 5) * (k + 2) = k * k + 7 * k + 10 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have hExp2 : (k + 4) * (k + 1) = k * k + 5 * k + 4 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  constructor
  · omega
  · omega

/-- Margin ensuring T_{e0}(A_eps) subset B_in for ALL N >= 5 when A_eps = {alpha(U_p) <= pi/N}:
    r*(N) - 3*pi/N >= pi/15 > 0 for all N >= 5 (cleared: 15*(N*(N-3) - 3*(N-2)) >= N*(N-2)). -/
theorem center_shift_winding_margin_all_N_ge_5 (N : Nat) (hN : 5 ≤ N) :
    3 * (N - 2) < N * (N - 3) ∧
    N * (N - 2) ≤ 15 * (N * (N - 3) - 3 * (N - 2)) := by
  have hk : ∃ k, N = k + 5 := ⟨N - 5, by omega⟩
  rcases hk with ⟨k, rfl⟩
  have hm1 : k + 5 - 3 = k + 2 := by omega
  have hm2 : k + 5 - 2 = k + 3 := by omega
  rw [hm1, hm2]
  have h1 : (k + 5) * (k + 2) = k * k + 7 * k + 10 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have h2 : (k + 5) * (k + 3) = k * k + 8 * k + 15 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  rw [h1, h2]
  have hkk : 0 ≤ k * k := Nat.zero_le _
  constructor
  · omega
  · omega

/-- Universal quadratic domination proving pi^2/(2*(N-2)^2) < 2/N for ALL N >= 8
    using pi < 355/113 (355^2 = 126025, 113^2 = 12769). -/
theorem kkt_p_ge_2_universal_quadratic (N : Nat) (hN : 8 ≤ N) :
    126025 * N < 4 * 12769 * ((N - 2) * (N - 2)) := by
  have hk : ∃ k, N = k + 8 := ⟨N - 8, by omega⟩
  rcases hk with ⟨k, rfl⟩
  have hsq : (k + 8 - 2) * (k + 8 - 2) = k * k + 12 * k + 36 := by
    have : k + 8 - 2 = k + 6 := by omega
    rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  rw [hsq]
  have hlin : 126025 * (k + 8) < 51076 * (12 * k + 36) := by omega
  have hmono : 51076 * (12 * k + 36) ≤ 51076 * (k * k + 12 * k + 36) :=
    Nat.mul_le_mul_left 51076 (by omega)
  omega

/-- Exact rational KKT and triple-angle polynomial checks for N = 5, 6, 7:
    1. N = 5, p = q = 1 infeasibility: 3 * (2/3) = 2 (sum of 3 strict interior angles < 2*pi).
    2. N = 5, c = cos(2*pi/9) satisfies P(c) = 8*c^3 - 6*c + 1 = 0 with P'(c) = 24*c^2 - 6 > 0
       on (1/2, 1]: P(1/2) < 0 < P(77/100) proves cos(2*pi/9) < 77/100 algebraically,
       and 3*(77/100) - 1 < 3/2 gives g(2) < g(1); also g(3) = 1/2 < 3/2 = g(1).
    3. N = 6: (2/3)^2 < 1/2 = cos^2(pi/4).
    4. N = 7: (5/7)^2 < (6 + 2*sqrt(5))/16 = cos^2(pi/5). -/
theorem kkt_N5_N6_N7_exact_rational_domination :
    (8 * (77 * 77 * 77) + 1000000 > 6 * 77 * 10000) ∧
    (8 * (1 * 1 * 1) + 8 < 6 * 1 * 4) ∧
    (3 * 77 < 100 + 150) ∧
    (1 * 2 < 3 * 2) ∧
    (2 * 2 * 2 < 3 * 3) ∧
    ((16 * 25 - 49 * 6) * (16 * 25 - 49 * 6) < 4 * (49 * 49) * 5) := by
  decide

/-- Elementary self-contained algebraic positivity of m_1(N) > 0:
    - N = 5: 5*(sqrt(5)-1)/4 > 3/2  iff  5*sqrt(5) > 11  iff  125 > 121.
    - N = 6: 3 > 2*sqrt(2)          iff  9 > 8.
    - N = 8: 4*sqrt(2) > 3*sqrt(3)  iff  32 > 27.
    - All N >= 10: 2 - 2*pi^2/N > 0 using pi < 355/113 (126025 < 12769 * N). -/
theorem m1_positivity_algebra :
    ((11 * 11 < 5 * 5 * 5) ∧
     (2 * 2 * 2 < 3 * 3) ∧
     (3 * 3 * 3 < 4 * 4 * 2)) ∧
    (∀ N : Nat, 10 ≤ N → 126025 < 12769 * N) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  intro N hN
  omega

/-- Angle-range inequalities guaranteeing psi'(theta_1) > 0 on [-r*, 4*pi/N - r*] for ALL N >= 5. -/
theorem shell_negative_shift_derivative_sign (N : Nat) (hN : 5 ≤ N) :
    (2 * (N - 2) + N * (N - 3) < 2 * (N - 1) * (N - 2)) ∧
    (N - 5 < N - 1) ∧
    (2 * N + 4 * (N - 2) < N * (N - 3) + N * (N - 1)) := by
  have hk : ∃ k, N = k + 5 := ⟨N - 5, by omega⟩
  rcases hk with ⟨k, rfl⟩
  have h1 : (k + 5) * (k + 5 - 3) = k * k + 7 * k + 10 := by
    have : k + 5 - 3 = k + 2 := by omega
    rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have h2 : 2 * (k + 5 - 1) * (k + 5 - 2) = 2 * (k * k + 7 * k + 12) := by
    have : k + 5 - 1 = k + 4 := by omega
    have h3 : k + 5 - 2 = k + 3 := by omega
    rw [this, h3]
    have h4 : (k + 4) * (k + 3) = k * k + 7 * k + 12 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [Nat.mul_assoc, h4]
  have h5 : (k + 5) * (k + 5 - 1) = k * k + 9 * k + 20 := by
    have : k + 5 - 1 = k + 4 := by omega
    rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · omega

-- ============================================================================
-- 3. Bianchi 4-Face Dyadic Averaging, Golden-Ratio Limit, and Variance Algebra
-- ============================================================================

/-- Two-step dyadic averaging inequality for 4 faces. -/
theorem bianchi_four_face_jensen_algebra
    (c1 c2 c3 c4 c12 c34 cAvg : Int)
    (h12 : c1 + c2 ≤ 2 * c12)
    (h34 : c3 + c4 ≤ 2 * c34)
    (hAvg : c12 + c34 ≤ 2 * cAvg) :
    4 * (1 - cAvg) ≤ (1 - c1) + (1 - c2) + (1 - c3) + (1 - c4) := by
  omega

/-- Exact rational enclosure 954915/10^6 < 5*(3 - sqrt(5))/4 < 954916/10^6
    for the large-N 3-cube Bianchi limit Delta_cube(infty). -/
theorem bianchi_asymptotic_limit_enclosure :
    let lo : Nat := 954915
    let hi : Nat := 954916
    let sc : Nat := 1000000
    (4 * hi < 15 * sc) ∧
    (125 * sc * sc < (15 * sc - 4 * lo) * (15 * sc - 4 * lo)) ∧
    ((15 * sc - 4 * hi) * (15 * sc - 4 * hi) < 125 * sc * sc) := by
  decide

/-- Exact volume-independence of the 4^d pure site-reflection cell tiling on T_L^d (L = 8*k). -/
theorem chessboard_cell_volume_independence (d k : Nat) :
    let L := 8 * k
    let M := (2 * k) ^ d
    L ^ d = (4 ^ d) * M := by
  dsimp only
  have h8 : 8 * k = 4 * (2 * k) := by omega
  rw [h8, Nat.mul_pow]

/-- Exact cleared-denominator polynomial identity proving
    (u^2 - u^{-2})/2 - (u - u^{-1}) = (u - u^{-1})*(u - 1)^2 / (2*u) > 0
    for every rational u = p/q > 1 (used with log(u) < (u - u^{-1})/2 to prove S_GWW(lam) > 0). -/
theorem gww_instanton_positivity_algebra (p q : Nat) (_hq : 0 < q) (hpq : q < p) :
    let lhs := p * p * p * p - q * q * q * q
    let rhs := 2 * p * q * (p * p - q * q)
    rhs < lhs ∧ lhs - rhs = (p * p - q * q) * ((p - q) * (p - q)) := by
  dsimp only
  have hp : ∃ d, p = q + d ∧ 0 < d := ⟨p - q, by omega, by omega⟩
  rcases hp with ⟨d, rfl, hd⟩
  have hSub : q + d - q = d := by omega
  rw [hSub]
  have hq2lt : q * q < (q + d) * (q + d) := by
    have : (q + d) * (q + d) = q * q + 2 * (q * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hc : d * q = q * d := Nat.mul_comm d q
      omega
    have hdd : 0 < d * d := Nat.mul_pos hd hd
    omega
  have hpos_prod : 0 < ((q + d) * (q + d) - q * q) * (d * d) :=
    Nat.mul_pos (by omega) (Nat.mul_pos hd hd)
  have hKey :
      (q + d) * (q + d) * (q + d) * (q + d) =
      q * q * q * q +
      2 * (q + d) * q * ((q + d) * (q + d) - q * q) +
      ((q + d) * (q + d) - q * q) * (d * d) := by
    let a := q + d
    let x := a * a - q * q
    change a * a * a * a = q * q * q * q + 2 * a * q * x + x * (d * d)
    have ha2 : a * a = q * q + x := (Nat.add_sub_of_le (Nat.le_of_lt hq2lt)).symm
    have h1 : a * a * (a * a) = q * q * (q * q) + x * (a * a + q * q) := by
      have hL : a * a * (a * a) = (q * q + x) * (q * q + x) := by rw [ha2]
      rw [hL, Nat.add_mul (q * q) x, Nat.mul_add (q * q), Nat.mul_add x, ha2]
      have hc : q * q * x = x * (q * q) := Nat.mul_comm _ _
      rw [hc, Nat.mul_add x (q * q + x), Nat.mul_add x (q * q)]
      omega
    have h2 : a * a + q * q = 2 * (a * q) + d * d := by
      have hsq : a * a = q * q + 2 * (q * d) + d * d := by
        show (q + d) * (q + d) = q * q + 2 * (q * d) + d * d
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hc : d * q = q * d := Nat.mul_comm d q
        omega
      have haq : a * q = q * q + q * d := by
        show (q + d) * q = q * q + q * d
        rw [Nat.add_mul, Nat.mul_comm d q]
      omega
    rw [h2, Nat.mul_add x] at h1
    have hcomm : x * (2 * (a * q)) = 2 * a * q * x := by
      rw [Nat.mul_comm x (2 * (a * q)), ← Nat.mul_assoc 2 a q]
    have hassocA : a * a * a * a = a * a * (a * a) := by rw [Nat.mul_assoc]
    have hassocQ : q * q * q * q = q * q * (q * q) := by rw [Nat.mul_assoc]
    rw [hassocA, hassocQ, h1, hcomm]
    omega
  constructor
  · omega
  · omega

/-- Conjugation-symmetry variance lower bound from Cauchy-Schwarz:
    Given 2*pOut <= S, pIn <= ePsi2, and Cauchy-Schwarz ePsi^2 <= ePsi2 * pOut,
    proves S*pIn <= 2*(S*ePsi2 - ePsi^2). -/
theorem conjugation_symmetry_variance_lower_bound
    (S pIn pOut ePsi ePsi2 : Int)
    (hS : 0 < S)
    (hConj : 2 * pOut ≤ S)
    (hIn : 0 ≤ pIn)
    (hLe1 : pIn ≤ ePsi2)
    (hCS : ePsi * ePsi ≤ ePsi2 * pOut) :
    S * pIn ≤ 2 * (S * ePsi2 - ePsi * ePsi) := by
  have h2 : 2 * (ePsi * ePsi) ≤ 2 * (ePsi2 * pOut) := by omega
  have h3 : 2 * (ePsi2 * pOut) ≤ ePsi2 * S := by
    have : ePsi2 * (2 * pOut) ≤ ePsi2 * S := Int.mul_le_mul_of_nonneg_left hConj (by omega)
    have hcomm : 2 * (ePsi2 * pOut) = ePsi2 * (2 * pOut) := by
      rw [← Int.mul_assoc, Int.mul_comm 2 ePsi2, Int.mul_assoc]
    omega
  have h4 : S * pIn ≤ S * ePsi2 := Int.mul_le_mul_of_nonneg_left hLe1 (by omega)
  have hcomm2 : ePsi2 * S = S * ePsi2 := Int.mul_comm ePsi2 S
  rw [Int.mul_sub]
  omega

end SUNMultiPlaquetteYM
