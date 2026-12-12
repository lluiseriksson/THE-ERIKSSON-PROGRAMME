/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2N1M46ZTAB8CP9D1/
  Paper: Universal Linear-Exponent Log-Sobolev Inequalities on Periodic Two-Dimensional Tori for Every Compact Lie Group and Exact Theta(beta) Wilson Topological-Freezing Laws
  Source: papers/2026/12/2N/ARR-2026-2N1M46ZTAB8CP9D1/src/lean/YM2DTorusLinearLSI.lean (2026-12-12)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM2DTorusLinearLSI.lean
  Standalone pure-Init Lean 4.36.0 formalization of the discrete combinatorial,
  telescoping, Paley-Zygmund, and cleared-denominator arithmetic backbones for:

    "Universal Linear-Exponent Log-Sobolev Inequalities on Periodic Two-Dimensional
     Tori for Every Compact Lie Group and Exact Theta(beta) Wilson Topological-Freezing Laws"
    Lluis Eriksson (Independent Researcher, Östersund, Sweden)

  Zero external imports; compiled with `-DwarningAsError=true`;
  audited via `AuditAxioms.lean` for zero `sorryAx`, zero `Classical.choice`,
  and zero `Lean.ofReduceBool`.

  Scope boundary: Lean certifies only the discrete Nat/algebraic/combinatorial
  identities and cleared-denominator integer inequalities below. Every real-number
  and transcendental inequality (including all bracket hypotheses passed to
  Section 4 theorems) is discharged one-to-one by `scripts/verify_zero_float.py`
  in 50-digit outward-rounded `mpmath.iv` and exact `Fraction` arithmetic.
-/

namespace YM2DTorusLinearLSI

/-! ## Section 1: Power-of-Two Frobenius Partition and Embedded Torus Blocks -/

/-- Exact geometric sum `geom4 M = 1 + 4 + ... + 4^(M-1)` for `M : Nat`. -/
def geom4 : Nat → Nat
  | 0 => 0
  | n + 1 => geom4 n + 4 ^ n

/-- For `L >= 2^K` with `K >= 0`, `R = L / 2^K >= 1`, and balanced block length `L / R >= 2^K`. -/
theorem pow2_frobenius_lo (K L : Nat) (hL : 2 ^ K ≤ L) :
    2 ^ K ≤ L / (L / 2 ^ K) := by
  have hpow : 0 < 2 ^ K := Nat.pow_pos (by decide : 0 < 2)
  have hRpos : 0 < L / 2 ^ K := Nat.div_pos hL hpow
  rw [Nat.le_div_iff_mul_le hRpos]
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self L (2 ^ K)

/-- For `L >= 2^K`, every balanced block length `(L + R - 1) / R <= 2^(K+1) - 1`. -/
theorem pow2_frobenius_hi (K L : Nat) (hL : 2 ^ K ≤ L) :
    (L + (L / 2 ^ K) - 1) / (L / 2 ^ K) ≤ 2 ^ (K + 1) - 1 := by
  have hpow : 0 < 2 ^ K := Nat.pow_pos (by decide : 0 < 2)
  have hRpos : 0 < L / 2 ^ K := Nat.div_pos hL hpow
  let P := 2 ^ K
  let R := L / P
  have hmod : L = P * R + L % P := (Nat.div_add_mod L P).symm
  have hmlt : L % P < P := Nat.mod_lt L hpow
  have hmul : P * R = R * P := Nat.mul_comm P R
  have hpow2 : 2 ^ (K + 1) = 2 * P := by rw [Nat.pow_succ, Nat.mul_comm]
  -- Need: L + R - 1 < R * (2 * P) = 2 * (R * P)
  -- Since L <= R * P + P - 1, L + R - 1 <= R * P + P + R - 2.
  -- Difference: R * P - P - R + 1 = (R - 1) * (P - 1) >= 0, so L + R - 1 < 2 * (R * P)!
  have hprod_ge : R + P ≤ R * P + 1 := by
    have h1 : (R - 1) * (P - 1) ≥ 0 := Nat.zero_le _
    have h2 : (R - 1) * P = (R - 1) * (P - 1) + (R - 1) := by
      have := Nat.mul_sub_left_distrib (R - 1) P 1
      rw [Nat.mul_one] at this
      have hle : R - 1 ≤ (R - 1) * P := Nat.le_mul_of_pos_right (R - 1) hpow
      omega
    have h3 : R * P = (R - 1) * P + P := by
      have := Nat.sub_mul R 1 P
      rw [Nat.one_mul] at this
      have hle : P ≤ R * P := Nat.le_mul_of_pos_left P hRpos
      omega
    omega
  have hlt : L + R - 1 < 2 ^ (K + 1) * R := by
    rw [hpow2]
    have h2rp : 2 * P * R = 2 * (R * P) := by
      rw [Nat.mul_assoc, Nat.mul_comm P R]
    omega
  have hdiv : (L + R - 1) / R < 2 ^ (K + 1) := (Nat.div_lt_iff_lt_mul hRpos).mpr hlt
  exact Nat.le_sub_one_of_lt hdiv

/-- For a periodic torus `T_L^2` with `L >= 2 * m` (`m >= 1`), `R = L / m >= 2` and every block side `< L`. -/
theorem pow2_torus_embedded (m L : Nat) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    2 ≤ L / m ∧ 2 * m - 1 < L := by
  refine ⟨?_, ?_⟩
  · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  · omega

/-- Splitting any side length `s in [2^(k+1), 2^(k+2)]` into `s/2` and `(s+1)/2` lands in `[2^k, 2^(k+1)]`. -/
theorem pow2_refinement_step_lo (k s : Nat) (hs : 2 ^ (k + 1) ≤ s) :
    2 ^ k ≤ s / 2 := by
  have h1 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  rw [h1] at hs
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hs

theorem pow2_refinement_step_hi (k s : Nat) (hs : s ≤ 2 ^ (k + 2)) :
    (s + 1) / 2 ≤ 2 ^ (k + 1) := by
  have h1 : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
  rw [h1] at hs
  omega

/-- At level `k = 0`, side lengths in `[2^0, 2^1 - 1]` or `[1, 2]` have at most 2 edges per side (area <= 4). -/
theorem pow2_level0_max_area (s1 s2 : Nat) (h1 : s1 ≤ 2) (h2 : s2 ≤ 2) :
    s1 * s2 ≤ 4 := by
  exact Nat.mul_le_mul h1 h2

/-- Coarse grid edge interaction degree bound on `{m, ..., 2m-1}^2`: perimeter <= 8m - 4, degree <= 16m - 10. -/
theorem torus_coarse_degree_bound (m s1 s2 : Nat) (hm : 1 ≤ m)
    (h1 : s1 ≤ 2 * m - 1) (h2 : s2 ≤ 2 * m - 1) :
    2 * (s1 + s2) ≤ 8 * m - 4 ∧ 2 * (2 * (s1 + s2) - 1) ≤ 16 * m - 10 := by
  refine ⟨by omega, by omega⟩

/-! ## Section 2: 2x2 Embedded-Torus Dyadic Anchor & Exact Geometric Telescoping -/

/-- For every `L >= 2`, the 2x2 torus partition has both sides `L/2` and `(L+1)/2` strictly less than `L` and `>= 1`. -/
theorem anchor_top_embedded (L : Nat) (hL : 2 ≤ L) :
    1 ≤ L / 2 ∧ (L + 1) / 2 < L := by
  refine ⟨by omega, by omega⟩

/-- Balanced binary splitting preserves consecutive-integer pairs `{a, a+1} -> {a/2, a/2 + 1}`. -/
theorem balanced_split_pair_lo (a s : Nat) (hlo : a ≤ s) :
    a / 2 ≤ s / 2 := by
  exact Nat.div_le_div_right hlo

theorem balanced_split_pair_hi (a s : Nat) (hhi : s ≤ a + 1) :
    (s + 1) / 2 ≤ a / 2 + 1 := by
  omega

/-- For `2^(M+1) <= L < 2^(M+2)`, the top 2x2 anchor sides satisfy `2^M <= L/2` and `(L+1)/2 <= 2^(M+1)`. -/
theorem anchor_top_bounds (M L : Nat) (hlo : 2 ^ (M + 1) ≤ L) (hhi : L < 2 ^ (M + 2)) :
    2 ^ M ≤ L / 2 ∧ (L + 1) / 2 ≤ 2 ^ (M + 1) := by
  have h1 : 2 ^ (M + 1) = 2 ^ M * 2 := Nat.pow_succ 2 M
  have h2 : 2 ^ (M + 2) = 2 ^ (M + 1) * 2 := Nat.pow_succ 2 (M + 1)
  refine ⟨?_, ?_⟩
  · rw [h1] at hlo
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hlo
  · rw [h2] at hhi
    have hle : L + 1 ≤ 2 ^ (M + 1) * 2 := by omega
    exact Nat.div_le_of_le_mul (by omega)

/-- Exact closed form of `geom4 M`: `3 * geom4 M + 1 = 4^M`. -/
theorem geom4_closed_form (M : Nat) : 3 * geom4 M + 1 = 4 ^ M := by
  induction M with
  | zero => decide
  | succ n ih =>
    simp only [geom4, Nat.pow_succ]
    omega

/-- Exact cleared-denominator telescoping identity for the 2x2 embedded-torus anchor:
    `4 / 4^M + sum_{j=0}^{M-1} 4 / 4^j = 16/3 - (4/3)/4^M < 16/3`,
    cleared by multiplying both sides by `3 * 4^M`: `3 * (4 + 16 * geom4 M) + 4 = 16 * 4^M`. -/
theorem anchor_telescoping_exact (M : Nat) :
    3 * (4 + 16 * geom4 M) + 4 = 16 * 4 ^ M := by
  have h := geom4_closed_form M
  omega

/-- Strict inequality: for every depth `M >= 0`, `3 * (4 + 16 * geom4 M) < 16 * 4^M` (i.e. `< 16/3`). -/
theorem anchor_telescoping_lt_16_thirds (M : Nat) :
    3 * (4 + 16 * geom4 M) < 16 * 4 ^ M := by
  have h := anchor_telescoping_exact M
  omega

/-- Strict inequality for the large-torus (`L >= 2 * 2^K`) regime without top anchor oscillation:
    `sum_{j=0}^{K-1} 4 / 4^j = (16 * geom4 K) / 4^K < 16 / 3` (`3 * 16 * geom4 K < 16 * 4^K`). -/
theorem large_torus_telescoping_lt_16_thirds (K : Nat) :
    3 * (16 * geom4 K) < 16 * 4 ^ K := by
  have h := geom4_closed_form K
  omega

/-! ## Section 3: Paley-Zygmund alpha-Quantile Binomial-Mixture Algebra -/

/-- Exact cleared-denominator Paley-Zygmund bound for `M ~ Binomial(n, p_0)` with `p_0 = a / b` (`0 < a <= b`, `n >= 1`):
    `1 + (1 - p_0) / (n * p_0) <= 1 / p_0`, i.e., `n * a + (b - a) <= n * b`. -/
theorem paley_zyg_binomial_cleared (n a b : Nat) (hn : 1 ≤ n) (hab : a ≤ b) :
    n * a + (b - a) ≤ n * b := by
  have h1 : (n - 1) * a ≤ (n - 1) * b := Nat.mul_le_mul_left (n - 1) hab
  have h2 : n * a = (n - 1) * a + a := by
    have := Nat.sub_mul n 1 a
    rw [Nat.one_mul] at this
    have hle : a ≤ n * a := Nat.le_mul_of_pos_left a hn
    omega
  have h3 : n * b = (n - 1) * b + b := by
    have := Nat.sub_mul n 1 b
    rw [Nat.one_mul] at this
    have hle : b ≤ n * b := Nat.le_mul_of_pos_left b hn
    omega
  omega

/-- Exact lower bound `E[M]^2 / E[M^2] = n*a / (n*a + (b - a)) >= a / b` in cleared denominators
    for `M ~ Binomial(n, a/b)` (`1 <= n`, `a <= b`): `a * (n * a + (b - a)) <= b * (n * a)`. -/
theorem paley_zyg_ratio_ge_p0 (n a b : Nat) (hn : 1 ≤ n) (hab : a ≤ b) :
    a * (n * a + (b - a)) ≤ b * (n * a) := by
  have h := paley_zyg_binomial_cleared n a b hn hab
  have hmul : a * (n * a + (b - a)) ≤ a * (n * b) := Nat.mul_le_mul_left a h
  have hcomm : a * (n * b) = b * (n * a) := by
    rw [← Nat.mul_assoc, Nat.mul_comm a n, Nat.mul_assoc, Nat.mul_comm a b, ← Nat.mul_assoc, Nat.mul_comm n b, Nat.mul_assoc]
  rw [hcomm] at hmul
  exact hmul

/-- Universal pure-`Nat` AM-GM inequality `2 * (u * v) <= u * u + v * v`. -/
private theorem am_gm_nat (u v : Nat) : 2 * (u * v) ≤ u * u + v * v := by
  have helper : ∀ a b : Nat, a ≤ b → 2 * (a * b) ≤ a * a + b * b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have h1 : (a + d) * (a + d) = a * a + a * d + (d * a + d * d) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h2 : a * (a + d) = a * a + a * d := Nat.mul_add a a d
    have h3 : d * a = a * d := Nat.mul_comm d a
    omega
  by_cases h : u ≤ v
  · exact helper u v h
  · have h2 := helper v u (by omega)
    rw [Nat.mul_comm u v, Nat.add_comm (u * u) (v * v)]
    exact h2

/-- Exact complete-the-square algebraic bound used in the SU(2)/SO(3) minorization (`phi^2/4 - beta*phi^4/14 <= 7/(32*beta)`):
    `(7 * y)^2 + (4 * x)^2 >= 2 * (7 * y) * (4 * x) = 56 * x * y`. -/
theorem complete_square_minorization_nat (x y : Nat) :
    56 * x * y ≤ 49 * y * y + 16 * x * x := by
  have h := am_gm_nat (7 * y) (4 * x)
  have h1 : 7 * y * (7 * y) = 49 * y * y := by
    calc 7 * y * (7 * y) = 7 * (y * (7 * y)) := Nat.mul_assoc _ _ _
      _ = 7 * (7 * (y * y)) := by rw [← Nat.mul_assoc y 7 y, Nat.mul_comm y 7, Nat.mul_assoc]
      _ = (7 * 7) * (y * y) := (Nat.mul_assoc _ _ _).symm
      _ = 49 * y * y := by rw [← Nat.mul_assoc]
  have h2 : 4 * x * (4 * x) = 16 * x * x := by
    calc 4 * x * (4 * x) = 4 * (x * (4 * x)) := Nat.mul_assoc _ _ _
      _ = 4 * (4 * (x * x)) := by rw [← Nat.mul_assoc x 4 x, Nat.mul_comm x 4, Nat.mul_assoc]
      _ = (4 * 4) * (x * x) := (Nat.mul_assoc _ _ _).symm
      _ = 16 * x * x := by rw [← Nat.mul_assoc]
  have h3 : 2 * (7 * y * (4 * x)) = 56 * x * y := by
    calc 2 * (7 * y * (4 * x)) = 2 * (7 * (y * (4 * x))) := by rw [Nat.mul_assoc 7 y (4 * x)]
      _ = 2 * (7 * (4 * (x * y))) := by rw [← Nat.mul_assoc y 4 x, Nat.mul_comm y 4, Nat.mul_assoc 4 y x, Nat.mul_comm y x]
      _ = (2 * (7 * 4)) * (x * y) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ = 56 * x * y := by rw [← Nat.mul_assoc]
  rw [h1, h2, h3] at h
  exact h

/-! ## Section 4: Cleared-Denominator Leading Linear Exponent Checks (U(1), SU(2), SO(3))
    NOTE: All bracket hypotheses (`A0_hi`, etc.) are free `Nat` parameters discharged
    one-to-one by `scripts/verify_zero_float.py` (50-digit outward-rounded `mpmath.iv`). -/

/-- U(1) (`d = 1`): if `A_0(U(1)) <= A0_hi / 100` with `A0_hi <= 504`, then `8*1 + (16/3)*A_0 <= 35`
    (cleared by `300`: `2400 + 16 * A0_hi <= 10500`). -/
theorem u1_torus_exponent_35 (A0_hi : Nat) (hA : A0_hi ≤ 504) :
    8 * 1 * 300 + 16 * A0_hi ≤ 35 * 300 := by
  omega

/-- SU(2) (`d = 2`): if `A_0(SU(2)) <= A0_hi / 100` with `A0_hi <= 1008`, then `8*2 + (16/3)*A_0 <= 70`
    (cleared by `300`: `4800 + 16 * A0_hi <= 21000`). -/
theorem su2_torus_exponent_70 (A0_hi : Nat) (hA : A0_hi ≤ 1008) :
    8 * 2 * 300 + 16 * A0_hi ≤ 70 * 300 := by
  omega

/-- SO(3) (`d = 3`, ferromagnetic): if `A_0(SO(3)) <= A0_hi / 100` with `A0_hi <= 1008`, then `8*3 + (16/3)*A_0 <= 78`
    (cleared by `300`: `7200 + 16 * A0_hi <= 23400`). -/
theorem so3_torus_exponent_78 (A0_hi : Nat) (hA : A0_hi ≤ 1008) :
    8 * 3 * 300 + 16 * A0_hi ≤ 78 * 300 := by
  omega

/-- Sharp improvement ratios over the prior open-box constants (217 for U(1), 2645 for SU(2)):
    `6 * 35 = 210 < 217` (>6x sharpening) and `37 * 70 = 2590 < 2645` (>37x sharpening). -/
theorem sharpening_ratios_over_c34 :
    6 * 35 < 217 ∧ 37 * 70 < 2645 := by
  refine ⟨by omega, by omega⟩

/-- Exact two-sided exponential bracket ratios on `T_L^2`:
    U(1): `35 / 2 < 18` (`35 < 18 * 2`), SO(3): `78 / 4 < 20` (`78 < 20 * 4`). -/
theorem two_sided_bracket_ratios :
    35 < 18 * 2 ∧ 78 < 20 * 4 := by
  refine ⟨by omega, by omega⟩

/-! ## Section 5: Punctured-Torus Combinatorics, Cutoff Energy, and Pinsker-Young Shadow -/

/-- On `T_L^2`, there are `2*L^2` edges and `L^2` plaquettes; each plaquette has 4 boundary edges and
    each edge belongs to 2 plaquettes (`4 * L^2 = 2 * (2 * L^2)`). -/
theorem torus_edge_plaquette_incidence (L : Nat) :
    4 * (L * L) = 2 * (2 * (L * L)) := by
  omega

/-- Cutoff gradient factor: `(a + b)^2 <= 2*(a^2 + b^2)` per edge, 4 edges per plaquette, and `|psi'| <= 3/delta`
    yields coefficient `2 * 4 * 3^2 = 72`. -/
theorem cutoff_gradient_factor_72 :
    2 * 4 * (3 * 3) = 72 := by
  decide

/-- Elementary 2-term Cauchy-Schwarz / Young bound `(a + b)^2 <= 2*a^2 + 2*b^2` in pure `Nat`. -/
theorem two_term_sq_bound (a b : Nat) :
    (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
  have h := am_gm_nat a b
  have hexp : (a + b) * (a + b) = a * a + a * b + (b * a + b * b) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have hc : b * a = a * b := Nat.mul_comm b a
  omega

/-- Exact topological barrier gap identities:
    U(1): `1 - (-1) = 2`; SO(3): `3 - (-1) = 4`. -/
theorem wilson_topological_barriers :
    (1 : Int) - (-1) = 2 ∧ (3 : Int) - (-1) = 4 := by
  refine ⟨by decide, by decide⟩

/-- Genus-1 Migdal Euler-characteristic exponent `2 - 2*g = 0` for the torus (`g = 1`). -/
theorem torus_euler_zero : (2 : Int) - 2 * 1 = 0 := by
  decide

/-- Nat shadow of Pinsker-Young one-scale LSI recurrence:
    `max(2*Cc, Ccond*(1 + 4*Cc*G2)) <= (2 + (1 + 4*G2)*Ccond) * max(Cc, 1)`. -/
theorem pinsker_young_torus_shadow (Cc Ccond G2 : Nat) :
    2 * Cc ≤ (2 + (1 + 4 * G2) * Ccond) * max Cc 1 ∧
    Ccond * (1 + 4 * Cc * G2) ≤ (2 + (1 + 4 * G2) * Ccond) * max Cc 1 := by
  have h1 : Cc ≤ max Cc 1 := Nat.le_max_left Cc 1
  have h2 : 1 ≤ max Cc 1 := Nat.le_max_right Cc 1
  refine ⟨?_, ?_⟩
  · have ha : 2 * Cc ≤ 2 * max Cc 1 := Nat.mul_le_mul_left 2 h1
    have hb : 2 * max Cc 1 ≤ (2 + (1 + 4 * G2) * Ccond) * max Cc 1 :=
      Nat.mul_le_mul_right (max Cc 1) (Nat.le_add_right 2 _)
    exact Nat.le_trans ha hb
  · have hc : 1 + 4 * Cc * G2 ≤ (1 + 4 * G2) * max Cc 1 := by
      have ha : 1 ≤ 1 * max Cc 1 := by rw [Nat.one_mul]; exact h2
      have hb : 4 * Cc * G2 ≤ 4 * G2 * max Cc 1 := by
        have hcomm : 4 * Cc * G2 = 4 * G2 * Cc := by
          rw [Nat.mul_assoc, Nat.mul_comm Cc G2, ← Nat.mul_assoc]
        rw [hcomm]
        exact Nat.mul_le_mul_left (4 * G2) h1
      rw [Nat.add_mul]
      exact Nat.add_le_add ha hb
    have hd : Ccond * (1 + 4 * Cc * G2) ≤ Ccond * ((1 + 4 * G2) * max Cc 1) :=
      Nat.mul_le_mul_left Ccond hc
    have he : Ccond * ((1 + 4 * G2) * max Cc 1) = (1 + 4 * G2) * Ccond * max Cc 1 := by
      rw [← Nat.mul_assoc, Nat.mul_comm Ccond (1 + 4 * G2)]
    rw [he] at hd
    have hf : (1 + 4 * G2) * Ccond * max Cc 1 ≤ (2 + (1 + 4 * G2) * Ccond) * max Cc 1 :=
      Nat.mul_le_mul_right (max Cc 1) (Nat.le_add_left _ 2)
    exact Nat.le_trans hd hf

/-- Single-plaquette oscillation on `G subset U(d)`: `2*d <= 8*d`, so `L = 1` torus bound is dominated by `8*d`. -/
theorem torus_L1_dominated (d : Nat) : 2 * d ≤ 8 * d := by
  omega

/-- Variance lower bound cleared-denominator check: if `|E[sigma]| <= 1/2` (`2*E <= 1`) and
    cut-shell probability `p_cut <= 1/100` (`100*p <= 1`), then
    `Var(F) >= (1 - p_cut) - (1/2 + 2*p_cut)^2 = 1 - 1/100 - (52/100)^2 = 7196/10000 > 1/2`. -/
theorem variance_floor_half_cleared :
    10000 - 100 - 52 * 52 > 5000 := by
  decide

end YM2DTorusLinearLSI
