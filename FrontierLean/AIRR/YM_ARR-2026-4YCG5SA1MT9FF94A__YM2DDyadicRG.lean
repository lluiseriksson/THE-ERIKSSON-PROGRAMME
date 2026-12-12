/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-4YCG5SA1MT9FF94A/
  Paper: Linear-Exponent All-Coupling Log-Sobolev Inequalities for Two-Dimensional Lattice Yang-Mills Theory via Multiscale Dyadic Renormalization
  Source: papers/2026/12/4Y/ARR-2026-4YCG5SA1MT9FF94A/src/lean/YM2DDyadicRG.lean (2026-12-11)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
  YM2DDyadicRG.lean
  Pure-`Init` Lean 4.36.0 Formalization (0 external imports, 0 sorryAx, 0 Classical.choice,
  0 Lean.ofReduceBool) of the exact `Nat` combinatorial, telescoping, and cleared-denominator
  rational-arithmetic shadows supporting:
    "Linear-Exponent All-Coupling Log-Sobolev Inequalities for Two-Dimensional Lattice
     Yang-Mills Theory via Multiscale Dyadic Renormalization"
  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
  License: MIT

  Scope note: All theorems below are exact `Nat` combinatorial, telescoping, and cleared-denominator
  integer-arithmetic checks over Lean 4's core `Init` library. The numerical bracket parameters in
  Sections 4-5 are free `Nat` hypotheses not discharged in Lean (Lean certifies no real-number
  inequality); all real-number bounds live strictly in the 50-digit outward-rounded `mpmath.iv`
  layer (`verify_zero_float.py`). Analytic steps (Li-Yau parabolic Harnack, Holley-Stroock,
  Otto-Villani T2 / Glauber-sweep Dobrushin-LSI, Pinsker, Poisson summation, Bessel ODE) are proved
  classically in the manuscript.
-/

namespace YM2DDyadicRG

/-! ==========================================================================
    SECTION 1: Balanced Binary Partitions, General p x q Merges, & SO(3) Frobenius
    ========================================================================== -/

/-- Exact halving lower bound: if `2^k <= l` (`k >= 1`), then `2^(k-1) <= l / 2`. -/
theorem half_floor_ge (k l : Nat) (hk : 1 ≤ k) (hl : 2 ^ k ≤ l) :
    2 ^ (k - 1) ≤ l / 2 := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one, Nat.pow_succ]
      omega
  omega

/-- Exact halving upper bound for floor: if `l <= 2^(k+1)`, then `l / 2 <= 2^k`. -/
theorem half_floor_le (k l : Nat) (hl : l ≤ 2 ^ (k + 1)) :
    l / 2 ≤ 2 ^ k := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
    simp only [Nat.pow_succ]
    omega
  omega

/-- Exact halving lower bound for ceiling `(l + 1) / 2`. -/
theorem half_ceil_ge (k l : Nat) (hk : 1 ≤ k) (hl : 2 ^ k ≤ l) :
    2 ^ (k - 1) ≤ (l + 1) / 2 := by
  have h1 := half_floor_ge k l hk hl
  omega

/-- Exact halving upper bound for ceiling `(l + 1) / 2`. -/
theorem half_ceil_le (k l : Nat) (hl : l ≤ 2 ^ (k + 1)) :
    (l + 1) / 2 ≤ 2 ^ k := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
    simp only [Nat.pow_succ]
    omega
  omega

/-- Exact partition sum identity: `l / 2 + (l + 1) / 2 = l`. -/
theorem half_split_sum (l : Nat) : l / 2 + (l + 1) / 2 = l := by
  omega

/-- Full invariance of `[2^k, 2^(k+1)]` under balanced bisection for every `k >= 1`. -/
theorem balanced_bisection_invariant (k l : Nat) (hk : 1 ≤ k)
    (hlo : 2 ^ k ≤ l) (hhi : l ≤ 2 ^ (k + 1)) :
    (2 ^ (k - 1) ≤ l / 2) ∧ (l / 2 ≤ 2 ^ k) ∧
    (2 ^ (k - 1) ≤ (l + 1) / 2) ∧ ((l + 1) / 2 ≤ 2 ^ k) ∧
    (l / 2 + (l + 1) / 2 = l) :=
  ⟨half_floor_ge k l hk hlo,
   half_floor_le k l hhi,
   half_ceil_ge k l hk hlo,
   half_ceil_le k l hhi,
   half_split_sum l⟩

/-- Top-scale coarse partition count `R = L / 2^J >= 1` whenever `L >= 2^J`. -/
theorem top_scale_count_pos (L J : Nat) (hL : 2 ^ J ≤ L) :
    1 ≤ L / 2 ^ J := by
  have hp : 0 < 2 ^ J := Nat.pow_pos (by omega : 0 < 2)
  exact (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.one_mul] using hL)

/-- Top-scale lower length bound: `2^J <= L / R` where `R = L / 2^J`. -/
theorem top_scale_len_lo (L J : Nat) (hL : 2 ^ J ≤ L) :
    2 ^ J ≤ L / (L / 2 ^ J) := by
  have hR : 0 < L / 2 ^ J := top_scale_count_pos L J hL
  have hmul : 2 ^ J * (L / 2 ^ J) ≤ L := Nat.mul_div_le L (2 ^ J)
  exact (Nat.le_div_iff_mul_le hR).mpr (by simpa [Nat.mul_comm] using hmul)

/-- Top-scale upper length bound: `(L + R - 1) / R <= 2^(J+1) - 1` when `R = L / 2^J >= 1`. -/
theorem top_scale_len_hi (L J : Nat) (hL : 2 ^ J ≤ L) :
    (L + (L / 2 ^ J) - 1) / (L / 2 ^ J) ≤ 2 ^ (J + 1) - 1 := by
  have hp : 0 < 2 ^ J := Nat.pow_pos (by omega : 0 < 2)
  have hR : 1 ≤ L / 2 ^ J := top_scale_count_pos L J hL
  have hRpos : 0 < L / 2 ^ J := by omega
  have hdiv : L < (L / 2 ^ J + 1) * 2 ^ J := by
    have h1 := Nat.div_add_mod L (2 ^ J)
    have h2 := Nat.mod_lt L hp
    have h3 : (L / 2 ^ J + 1) * 2 ^ J = 2 ^ J * (L / 2 ^ J) + 2 ^ J := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have h2pow : 2 ^ (J + 1) = 2 * 2 ^ J := by
    simp only [Nat.pow_succ]; omega
  have hbound : L + (L / 2 ^ J) - 1 < (2 ^ (J + 1)) * (L / 2 ^ J) := by
    have htight : (L / 2 ^ J + 1) * 2 ^ J + (L / 2 ^ J) - 1 ≤ (2 ^ (J + 1)) * (L / 2 ^ J) := by
      have hsub : (2 ^ (J + 1)) * (L / 2 ^ J) = (L / 2 ^ J) * 2 ^ J + (L / 2 ^ J) * 2 ^ J := by
        rw [h2pow, Nat.mul_assoc, Nat.mul_comm (2 ^ J) (L / 2 ^ J)]
        omega
      have hexp : (L / 2 ^ J + 1) * 2 ^ J = (L / 2 ^ J) * 2 ^ J + 2 ^ J := by
        rw [Nat.add_mul, Nat.one_mul]
      have hge : 2 ^ J + (L / 2 ^ J) - 1 ≤ (L / 2 ^ J) * 2 ^ J := by
        have hmul_eq : (L / 2 ^ J - 1) * (2 ^ J - 1) + (L / 2 ^ J) + 2 ^ J - 1 = (L / 2 ^ J) * 2 ^ J := by
          cases hRm : L / 2 ^ J with
          | zero => omega
          | succ r =>
            cases hpm : 2 ^ J with
            | zero => omega
            | succ p =>
              simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]
              omega
        omega
      omega
    omega
  have hle : (L + (L / 2 ^ J) - 1) / (L / 2 ^ J) < 2 ^ (J + 1) :=
    (Nat.div_lt_iff_lt_mul hRpos).mpr hbound
  omega

private theorem four_pow_eq_two_pow_sq : ∀ k : Nat, 4 ^ k = 2 ^ k * 2 ^ k
  | 0 => rfl
  | m + 1 => by
    have ih := four_pow_eq_two_pow_sq m
    simp only [Nat.pow_succ]
    rw [ih]
    have h1 : 2 ^ m * 2 * (2 ^ m * 2) = 2 ^ m * (2 * (2 ^ m * 2)) := Nat.mul_assoc _ _ _
    have h2 : 2 * (2 ^ m * 2) = 2 ^ m * 4 := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ m), Nat.mul_assoc]
    rw [h1, h2, ← Nat.mul_assoc]

/-- Scale-`k` block area floor: if `l1, l2 >= 2^k`, then `l1 * l2 >= 4^k`. -/
theorem block_area_ge (k l1 l2 : Nat) (h1 : 2 ^ k ≤ l1) (h2 : 2 ^ k ≤ l2) :
    4 ^ k ≤ l1 * l2 := by
  rw [four_pow_eq_two_pow_sq k]
  exact Nat.mul_le_mul h1 h2

/-- Scale-`k` block perimeter ceiling: if `l1, l2 <= 2^(k+1)`, then `2*(l1 + l2) <= 8 * 2^k`. -/
theorem block_perim_le (k l1 l2 : Nat) (h1 : l1 ≤ 2 ^ (k + 1)) (h2 : l2 ≤ 2 ^ (k + 1)) :
    2 * (l1 + l2) ≤ 8 * 2 ^ k := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
    simp only [Nat.pow_succ]; omega
  omega

/-- Exact perimeter-squared vs area scaling: `(8 * 2^k)^2 = 64 * 4^k`. -/
theorem perim_squared_eq_64_area (k : Nat) :
    (8 * 2 ^ k) * (8 * 2 ^ k) = 64 * 4 ^ k := by
  rw [four_pow_eq_two_pow_sq k]
  rw [Nat.mul_assoc 8 (2 ^ k) (8 * 2 ^ k), ← Nat.mul_assoc (2 ^ k) 8 (2 ^ k),
      Nat.mul_comm (2 ^ k) 8, Nat.mul_assoc 8 (2 ^ k) (2 ^ k), ← Nat.mul_assoc 8 8 (2 ^ k * 2 ^ k)]

/-- Every `n >= 8` is representable as `4*a + 5*b + 6*c` (closed-form mod-4 witness). -/
theorem frobenius_456_ge8 (n : Nat) (hn : 8 ≤ n) :
    ∃ a b c : Nat, 4 * a + 5 * b + 6 * c = n := by
  if h0 : n % 4 = 0 then exact ⟨n / 4, 0, 0, by omega⟩
  else if h1 : n % 4 = 1 then exact ⟨n / 4 - 1, 1, 0, by omega⟩
  else if h2 : n % 4 = 2 then exact ⟨n / 4 - 1, 0, 1, by omega⟩
  else exact ⟨n / 4 - 2, 1, 1, by omega⟩

/-- Full SO(3) antiferromagnetic scale-2 partition existence for EVERY `L >= 4`:
    `L = 3*a + 4*b + 5*c + 6*d`. -/
theorem so3_scale2_partition (L : Nat) (hL : 4 ≤ L) :
    ∃ a b c d : Nat, 3 * a + 4 * b + 5 * c + 6 * d = L := by
  if h4 : L = 4 then exact ⟨0, 1, 0, 0, by omega⟩
  else if h5 : L = 5 then exact ⟨0, 0, 1, 0, by omega⟩
  else if h6 : L = 6 then exact ⟨0, 0, 0, 1, by omega⟩
  else if h7 : L = 7 then exact ⟨1, 1, 0, 0, by omega⟩
  else
    obtain ⟨b, c, d, hbcd⟩ := frobenius_456_ge8 L (by omega)
    exact ⟨0, b, c, d, by omega⟩

/-- Scale-2 SO(3) block geometry: side lengths in `[3, 6]` imply area `>= 9`, perimeter `<= 24`,
    and at most `46` coarse-grid neighboring edges. -/
theorem so3_scale2_geometry (l1 l2 : Nat) (h1lo : 3 ≤ l1) (h1hi : l1 ≤ 6)
    (h2lo : 3 ≤ l2) (h2hi : l2 ≤ 6) :
    (9 ≤ l1 * l2) ∧ (2 * (l1 + l2) ≤ 24) ∧ (2 * (2 * (l1 + l2) - 1) ≤ 46) :=
  ⟨by have := Nat.mul_le_mul h1lo h2lo; omega,
   by omega,
   by omega⟩

/-- Scale-1 SO(3) block area bounds: side lengths in `[2, 3]` imply area in `[4, 9]`. -/
theorem so3_scale1_geometry (l1 l2 : Nat) (h1lo : 2 ≤ l1) (h1hi : l1 ≤ 3)
    (h2lo : 2 ≤ l2) (h2hi : l2 ≤ 3) :
    (4 ≤ l1 * l2) ∧ (l1 * l2 ≤ 9) :=
  ⟨by have := Nat.mul_le_mul h1lo h2lo; omega,
   by have := Nat.mul_le_mul h1hi h2hi; omega⟩

/-- Arbitrary `p x q` rectangular merge segment-counting identity (for all `p, q >= 1`):
    total internal segments `q*(p-1) + p*(q-1)` equals `pq - 1` spanning-tree convolution cuts
    plus `(p-1)*(q-1)` redundant Haar-trivial segments. -/
theorem rect_merge_internal_segments (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    q * (p - 1) + p * (q - 1) = (p * q - 1) + (p - 1) * (q - 1) := by
  cases p with
  | zero => omega
  | succ a =>
    cases q with
    | zero => omega
    | succ b =>
      simp only [Nat.succ_sub_one]
      have h1 : (a + 1) * (b + 1) = a * b + a + b + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have h2 : (b + 1) * a = a * b + a := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm b a]
      have h3 : (a + 1) * b = a * b + b := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [h1, h2, h3]
      omega

/-! ==========================================================================
    SECTION 2: Geometric Series Collapse & Multiscale Recurrence Shadows
    ========================================================================== -/

/-- Exact integer geometric sum `G(M) = sum_{j=0}^{M-1} 4^j`. -/
def geom4 : Nat → Nat
  | 0 => 0
  | m + 1 => geom4 m + 4 ^ m

/-- Exact closed form `3 * geom4 M + 1 = 4^M` for every `M >= 0`. -/
theorem geom4_closed_form (M : Nat) : 3 * geom4 M + 1 = 4 ^ M := by
  induction M with
  | zero => rfl
  | succ m ih =>
    simp only [geom4, Nat.pow_succ]
    omega

/-- Cleared-denominator geometric bound `3 * (4 * geom4 M) < 16 * 4^(M-1)` for all `M >= 1`,
    certifying `sum_{k=1}^M 4 / 4^(k-1) < 16 / 3`. -/
theorem dyadic_exponent_sum_lt (M : Nat) (hM : 1 ≤ M) :
    3 * (4 * geom4 M) < 16 * 4 ^ (M - 1) := by
  have hcl := geom4_closed_form M
  have hpow : 4 ^ M = 4 * 4 ^ (M - 1) := by
    cases M with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one, Nat.pow_succ]
      omega
  omega

/-- Combined cleared-denominator linear exponent identity: `3*(8*d) + 16*A0 + 3*A0 = 24*d + 19*A0`. -/
theorem total_linear_exponent_cleared (d A0 : Nat) :
    3 * (8 * d) + 16 * A0 + 3 * A0 = 24 * d + 19 * A0 := by
  omega

/-- Exact triangular sum `T(M) = sum_{k=0}^M k`. -/
def triSum : Nat → Nat
  | 0 => 0
  | m + 1 => triSum m + (m + 1)

/-- Closed form `2 * triSum M = M * (M + 1)`. -/
theorem triSum_closed (M : Nat) : 2 * triSum M = M * (M + 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    simp only [triSum]
    have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
      have ha : (m + 1) * (m + 2) = (m + 1) * m + (m + 1) * 2 := Nat.mul_add (m + 1) m 2
      rw [ha, Nat.mul_comm (m + 1) m, Nat.mul_comm (m + 1) 2]
    have h2 : 2 * (triSum m + (m + 1)) = 2 * triSum m + 2 * (m + 1) := Nat.mul_add 2 (triSum m) (m + 1)
    rw [h2, ih, ← h1]

/-- Exact `Nat` recurrence shadow for the Pinsker-Young one-scale inequality:
    if `Ck <= Ctilde` and `1 <= Ctilde`, then both `2 * Ck` and `Ccond * (1 + 4 * Ck * M2)`
    are bounded by `(2 + (1 + 4 * M2) * Ccond) * Ctilde`. -/
theorem pinsker_young_step_dominance (Ck Ctilde Ccond M2 : Nat)
    (h1 : Ck ≤ Ctilde) (h2 : 1 ≤ Ctilde) :
    (2 * Ck ≤ (2 + (1 + 4 * M2) * Ccond) * Ctilde) ∧
    (Ccond * (1 + 4 * Ck * M2) ≤ (2 + (1 + 4 * M2) * Ccond) * Ctilde) := by
  have ha : 2 * Ck ≤ (2 + (1 + 4 * M2) * Ccond) * Ctilde := by
    have hstep1 : 2 * Ck ≤ 2 * Ctilde := Nat.mul_le_mul_left 2 h1
    have hstep2 : 2 * Ctilde ≤ (2 + (1 + 4 * M2) * Ccond) * Ctilde :=
      Nat.mul_le_mul_right Ctilde (by omega)
    omega
  have hb : Ccond * (1 + 4 * Ck * M2) ≤ (2 + (1 + 4 * M2) * Ccond) * Ctilde := by
    have hm1 : 4 * Ck * M2 ≤ 4 * Ctilde * M2 := by
      have : 4 * Ck ≤ 4 * Ctilde := Nat.mul_le_mul_left 4 h1
      exact Nat.mul_le_mul_right M2 this
    have hm2 : 1 + 4 * Ck * M2 ≤ (1 + 4 * M2) * Ctilde := by
      have hexp : (1 + 4 * M2) * Ctilde = Ctilde + 4 * Ctilde * M2 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 4 M2 Ctilde, Nat.mul_comm M2 Ctilde,
            ← Nat.mul_assoc 4 Ctilde M2]
      omega
    have hm3 : Ccond * (1 + 4 * Ck * M2) ≤ Ccond * ((1 + 4 * M2) * Ctilde) :=
      Nat.mul_le_mul_left Ccond hm2
    have hm4 : Ccond * ((1 + 4 * M2) * Ctilde) = (1 + 4 * M2) * Ccond * Ctilde := by
      rw [← Nat.mul_assoc, Nat.mul_comm Ccond (1 + 4 * M2)]
    have hm5 : (1 + 4 * M2) * Ccond * Ctilde ≤ (2 + (1 + 4 * M2) * Ccond) * Ctilde :=
      Nat.mul_le_mul_right Ctilde (by omega)
    omega
  exact ⟨ha, hb⟩

/-- Multiplier floor: `2 + (1 + 4 * M2) * Ccond >= 2`. -/
theorem rg_multiplier_ge_two (M2 Ccond : Nat) :
    2 ≤ 2 + (1 + 4 * M2) * Ccond := by
  omega

/-- Macro-block gradient energy monotonicity shadow. -/
theorem macro_grad_energy_bound (perim Pmax d beta2 grad2 : Nat)
    (hp : perim ≤ Pmax) (hg : grad2 ≤ d * beta2) :
    perim * grad2 ≤ Pmax * (d * beta2) :=
  Nat.mul_le_mul hp hg

/-- Coarse-grid single-edge neighborhood degree identity: `2 * (P - 1) + 2 = 2 * P`. -/
theorem coarse_grid_neighbor_degree (P : Nat) (hP : 1 ≤ P) :
    2 * (P - 1) + 2 = 2 * P := by
  omega

/-! ==========================================================================
    SECTION 3: Li-Yau Parameter Positivity & Binomial Paley-Zygmund Shadow
    ========================================================================== -/

/-- Li-Yau parameter lies strictly in `(0, 1)` whenever `diam2, D, t > 0`. -/
theorem li_yau_alpha_in_unit_interval (diam2 D t : Nat)
    (hd : 0 < diam2) (hD : 0 < D) (ht : 0 < t) :
    (0 < 2 * D * t) ∧ (2 * D * t < diam2 + 2 * D * t) := by
  have hpos : 0 < 2 * D * t := Nat.mul_pos (Nat.mul_pos (by omega) hD) ht
  exact ⟨hpos, by omega⟩

/-- Cleared-denominator `Nat` shadow of the Binomial Paley-Zygmund floor:
    for `0 < p <= q` and `k >= 1`, `p * ((p*k)^2 + p*(q-p)*k) <= q * (p*k)^2`,
    corresponding to `(E[R])^2 / E[R^2] >= p / q` for `R ~ Binomial(k, p/q)`. -/
theorem binomial_paley_zygmund_floor (k p q : Nat) (hk : 1 ≤ k) (hpq : p ≤ q) :
    p * (p * k * (p * k) + p * (q - p) * k) ≤ q * (p * k * (p * k)) := by
  have h1 : p * (q - p) * k ≤ p * (q - p) * (k * k) := by
    have hk2 : k ≤ k * k := by
      calc k = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * k := Nat.mul_le_mul_left k hk
    exact Nat.mul_le_mul_left (p * (q - p)) hk2
  have h2 : p * (p * k * (p * k) + p * (q - p) * k)
          ≤ p * (p * k * (p * k) + p * (q - p) * (k * k)) :=
    Nat.mul_le_mul_left p (Nat.add_le_add_left h1 _)
  have ha : p * k * (p * k) = p * p * (k * k) := by
    rw [Nat.mul_assoc p k (p * k), ← Nat.mul_assoc k p k, Nat.mul_comm k p,
        Nat.mul_assoc p k k, ← Nat.mul_assoc p p (k * k)]
  have h3 : p * k * (p * k) + p * (q - p) * (k * k) = p * q * (k * k) := by
    rw [ha, ← Nat.add_mul, ← Nat.mul_add]
    have hsub : p + (q - p) = q := by omega
    rw [hsub]
  have h4 : p * (p * q * (k * k)) = q * (p * k * (p * k)) := by
    rw [ha]
    have hstep1 : p * (p * q * (k * k)) = (p * p * q) * (k * k) := by
      rw [← Nat.mul_assoc p (p * q) (k * k), ← Nat.mul_assoc p p q]
    have hstep2 : q * (p * p * (k * k)) = (p * p * q) * (k * k) := by
      rw [← Nat.mul_assoc q (p * p) (k * k), Nat.mul_comm q (p * p)]
    rw [hstep1, hstep2]
  rw [h3, h4] at h2
  exact h2

/-- Paley-Zygmund factor-of-4 cleared-denominator shadow. -/
theorem paley_zygmund_quarter_floor (k p q : Nat) (hk : 1 ≤ k) (hpq : p ≤ q) :
    4 * (p * (p * k * (p * k) + p * (q - p) * k)) ≤ 4 * (q * (p * k * (p * k))) :=
  Nat.mul_le_mul_left 4 (binomial_paley_zygmund_floor k p q hk hpq)

/-- Odd-`N` SU(N) pair-convolution decomposition: for `k >= 2`, `1 <= k / 2` and `2*(k/2) <= k <= 2*(k/2) + 1`. -/
theorem odd_sun_pair_reduction (k : Nat) (hk : 2 ≤ k) :
    (1 ≤ k / 2) ∧ (2 * (k / 2) ≤ k) ∧ (k ≤ 2 * (k / 2) + 1) :=
  ⟨by omega, by omega, by omega⟩

/-- Odd-`N` SU(N) pair count bound: for EVERY `k >= 2`, `k <= 3 * (k / 2)` (justifying `r >= k / 3`). -/
theorem odd_sun_r_ge_k_div_3 (k : Nat) (hk : 2 ≤ k) :
    k ≤ 3 * (k / 2) := by
  omega

/-! ==========================================================================
    SECTION 4: U(1) and SU(2) Poisson Rational-Arithmetic Surrogates
    ========================================================================== -/

/-- U(1) rational-surrogate check with EXPLICIT bracket hypotheses:
    for any `pi_hi <= 31416` (`pi < pi_hi / 10000`) and `tail_hi <= 2001` (`tail <= tail_hi / 1000`),
    `3 * tail_hi * pi_hi < 10 * 2 * 1000 * 10000`, i.e., `2 / (tail * pi) > 3 / 10`. -/
theorem u1_poisson_p0_gt_three_tenths (pi_hi tail_hi : Nat)
    (hpi : pi_hi ≤ 31416) (htail : tail_hi ≤ 2001) :
    3 * tail_hi * pi_hi < 10 * 2 * 1000 * 10000 := by
  have hmul : tail_hi * pi_hi ≤ 2001 * 31416 := Nat.mul_le_mul htail hpi
  rw [Nat.mul_assoc]
  omega

/-- U(1) rational-surrogate leading exponent check with explicit hypothesis `pi2_hi <= 987` (`pi^2 < pi2_hi/100`):
    `10 * pi2_hi < 3 * 33 * 100` (`10*pi^2/3 < 33`) and `8*1 + (19/3)*33 = 217`. -/
theorem u1_explicit_linear_exponent_cert (pi2_hi : Nat) (hpi2 : pi2_hi ≤ 987) :
    (10 * pi2_hi < 3 * 33 * 100) ∧ (24 * 1 + 19 * 33 = 3 * 217) :=
  ⟨by omega, by omega⟩

/-- SU(2) `3*pi/4` split gap check with explicit hypotheses `31415 <= pi_lo` (`pi > pi_lo/10000`)
    and `sqrt2_hi <= 14143` (`sqrt(2) < sqrt2_hi/10000`): `9*pi^2/16 - (2 + sqrt(2)) > 21/10`. -/
theorem su2_split_gap_gt_21_tenths (pi_lo sqrt2_hi : Nat)
    (hpi : 31415 ≤ pi_lo) (hsq : sqrt2_hi ≤ 14143) :
    16 * (20000 + sqrt2_hi + 21000) * 10000 < 9 * pi_lo * pi_lo := by
  have h1 : 31415 * 31415 ≤ pi_lo * pi_lo := Nat.mul_le_mul hpi hpi
  have h2 : 9 * (31415 * 31415) ≤ 9 * (pi_lo * pi_lo) := Nat.mul_le_mul_left 9 h1
  have h3 : 9 * pi_lo * pi_lo = 9 * (pi_lo * pi_lo) := Nat.mul_assoc 9 pi_lo pi_lo
  rw [h3]
  omega

/-- SU(2) minorization check with explicit bracket hypotheses:
    `f0_hi <= 413` (`/100`), `e14_hi <= 12841` (`/10000`), `pi3_hi <= 31007` (`/1000`)
    imply `8 / (f0 * e^(1/4) * pi^3) > 1 / 21`. -/
theorem su2_poisson_p0_gt_one_over_21 (f0_hi e14_hi pi3_hi : Nat)
    (hf0 : f0_hi ≤ 413) (he : e14_hi ≤ 12841) (hpi3 : pi3_hi ≤ 31007) :
    f0_hi * e14_hi * pi3_hi < 8 * 21 * 100 * 10000 * 1000 := by
  have h1 : f0_hi * e14_hi ≤ 413 * 12841 := Nat.mul_le_mul hf0 he
  have h2 : f0_hi * e14_hi * pi3_hi ≤ 413 * 12841 * 31007 := Nat.mul_le_mul h1 hpi3
  omega

/-- SU(2) leading exponent check with explicit hypothesis `pi2_hi <= 987`:
    `42 * pi^2 < 415` and `8*2 + (19/3)*415 < 2645`. -/
theorem su2_explicit_linear_exponent_cert (pi2_hi : Nat) (hpi2 : pi2_hi ≤ 987) :
    (42 * pi2_hi < 415 * 100) ∧ (24 * 2 + 19 * 415 < 3 * 2645) :=
  ⟨by omega, by omega⟩

/-! ==========================================================================
    SECTION 5: Antiferromagnetic SO(3) Telescoping & SO(2k+1) Binomial Identity
    ========================================================================== -/

/-- Odd-square telescoping identity: `4 * j * (j + 1) + 1 = (2 * j + 1)^2`. -/
theorem odd_square_gt_4_j_succ (j : Nat) :
    4 * j * (j + 1) + 1 = (2 * j + 1) * (2 * j + 1) := by
  have h1 : (2 * j + 1) * (2 * j + 1) = 4 * j * j + 4 * j + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have : 2 * j * (2 * j) = 4 * j * j := by
      rw [Nat.mul_assoc 2 j (2 * j), ← Nat.mul_assoc j 2 j, Nat.mul_comm j 2,
          Nat.mul_assoc 2 j j, ← Nat.mul_assoc 2 2 (j * j), ← Nat.mul_assoc 4 j j]
    omega
  have h2 : 4 * j * (j + 1) = 4 * j * j + 4 * j := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Exact cleared-denominator telescoping induction step proving `sum_{j=1}^N 1/(2j+1)^2 < 1/4`. -/
theorem telescoping_step_cleared (a b j : Nat)
    (hprev : 4 * a * (j + 1) ≤ b * j) :
    4 * (a * ((2 * j + 3) * (2 * j + 3)) + b) * (j + 2) ≤
    b * ((2 * j + 3) * (2 * j + 3)) * (j + 1) := by
  let Q := (2 * j + 3) * (2 * j + 3)
  have hsq : 4 * (j + 1) * (j + 2) + 1 = Q := by
    have h := odd_square_gt_4_j_succ (j + 1)
    have hrew : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
    rw [hrew] at h
    exact h
  have hsq_le : 4 * (j + 1) * (j + 2) ≤ Q := by omega
  have hmul1 : 4 * a * (j + 1) * (Q * (j + 2)) ≤ b * j * (Q * (j + 2)) :=
    Nat.mul_le_mul_right (Q * (j + 2)) hprev
  have hmul2 : 4 * b * (j + 2) * (j + 1) ≤ b * Q := by
    have hrew : 4 * b * (j + 2) * (j + 1) = b * (4 * (j + 1) * (j + 2)) := by
      rw [Nat.mul_comm 4 b, Nat.mul_assoc b 4 (j + 2), Nat.mul_assoc b (4 * (j + 2)) (j + 1),
          Nat.mul_assoc 4 (j + 2) (j + 1), Nat.mul_comm (j + 2) (j + 1), ← Nat.mul_assoc 4 (j + 1) (j + 2)]
    rw [hrew]
    exact Nat.mul_le_mul_left b hsq_le
  have hpos : 0 < j + 1 := by omega
  have hbig : (j + 1) * (4 * (a * Q + b) * (j + 2))
            ≤ (j + 1) * (b * Q * (j + 1)) := by
    have hL : (j + 1) * (4 * (a * Q + b) * (j + 2))
            = 4 * a * (j + 1) * (Q * (j + 2)) + 4 * b * (j + 2) * (j + 1) := by
      have hs1 : 4 * (a * Q + b) * (j + 2) = 4 * (a * Q) * (j + 2) + 4 * b * (j + 2) := by
        rw [Nat.mul_add 4 (a * Q) b, Nat.add_mul]
      rw [hs1, Nat.mul_add (j + 1)]
      have t1 : (j + 1) * (4 * (a * Q) * (j + 2)) = 4 * a * (j + 1) * (Q * (j + 2)) := by
        rw [← Nat.mul_assoc 4 a Q, Nat.mul_assoc (4 * a) Q (j + 2),
            Nat.mul_comm (j + 1) (4 * a * (Q * (j + 2))),
            Nat.mul_assoc (4 * a) (Q * (j + 2)) (j + 1),
            Nat.mul_comm (Q * (j + 2)) (j + 1), ← Nat.mul_assoc (4 * a) (j + 1) (Q * (j + 2))]
      have t2 : (j + 1) * (4 * b * (j + 2)) = 4 * b * (j + 2) * (j + 1) := Nat.mul_comm _ _
      rw [t1, t2]
    have hR : (j + 1) * (b * Q * (j + 1)) = b * j * (Q * (j + 2)) + b * Q := by
      have hsqj : (j + 1) * (j + 1) = j * (j + 2) + 1 := by
        have ha : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        have hb : j * (j + 2) = j * j + 2 * j := by
          rw [Nat.mul_add, Nat.mul_comm j 2]
        omega
      have h1 : (j + 1) * (b * Q * (j + 1)) = b * Q * ((j + 1) * (j + 1)) := by
        rw [Nat.mul_comm (j + 1) (b * Q * (j + 1)), Nat.mul_assoc (b * Q) (j + 1) (j + 1)]
      have h2 : b * j * (Q * (j + 2)) = b * Q * (j * (j + 2)) := by
        rw [Nat.mul_assoc b j (Q * (j + 2)), ← Nat.mul_assoc j Q (j + 2), Nat.mul_comm j Q,
            Nat.mul_assoc Q j (j + 2), ← Nat.mul_assoc b Q (j * (j + 2))]
      rw [h1, hsqj, Nat.mul_add, Nat.mul_one, h2]
    rw [hL, hR]
    exact Nat.add_le_add hmul1 hmul2
  exact Nat.le_of_mul_le_mul_left hbig hpos

/-- Recursive exact rational partial sum `(num, den)` of `sum_{j=1}^N 1/(2j+1)^2`. -/
def oddSqSum : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 =>
    let (a, b) := oddSqSum n
    let Q := (2 * n + 3) * (2 * n + 3)
    (a * Q + b, b * Q)

/-- Closing induction theorem: for EVERY `N : Nat`, the exact partial sum `oddSqSum N = (a, b)`
    satisfies `4 * a * (N + 1) <= b * N` and `0 < b`, proving `sum_{j=1}^N 1/(2j+1)^2 < 1/4` for all `N`! -/
theorem odd_sq_sum_lt_quarter : ∀ N : Nat,
    (4 * (oddSqSum N).1 * (N + 1) ≤ (oddSqSum N).2 * N) ∧ (0 < (oddSqSum N).2) ∧
    (4 * (oddSqSum N).1 < (oddSqSum N).2) := by
  intro N
  induction N with
  | zero => exact ⟨Nat.le_refl 0, Nat.zero_lt_one, Nat.zero_lt_one⟩
  | succ m ih =>
    have hprev := ih.1
    have hbpos := ih.2.1
    have hstep := telescoping_step_cleared (oddSqSum m).1 (oddSqSum m).2 m hprev
    have hQpos : 0 < (2 * m + 3) * (2 * m + 3) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hb' : 0 < (oddSqSum (m + 1)).2 := Nat.mul_pos hbpos hQpos
    have hprev' : 4 * (oddSqSum (m + 1)).1 * (m + 2) ≤ (oddSqSum (m + 1)).2 * (m + 1) := hstep
    have hlt : 4 * (oddSqSum (m + 1)).1 < (oddSqSum (m + 1)).2 := by
      have hmul : 4 * (oddSqSum (m + 1)).1 * (m + 2) < (oddSqSum (m + 1)).2 * (m + 2) := by
        have h1 : (oddSqSum (m + 1)).2 * (m + 1) + (oddSqSum (m + 1)).2 = (oddSqSum (m + 1)).2 * (m + 2) :=
          (Nat.mul_succ (oddSqSum (m + 1)).2 (m + 1)).symm
        have h2 : (oddSqSum (m + 1)).2 * (m + 1) < (oddSqSum (m + 1)).2 * (m + 1) + (oddSqSum (m + 1)).2 :=
          Nat.lt_add_of_pos_right hb'
        rw [h1] at h2
        exact Nat.lt_of_le_of_lt hprev' h2
      exact match Nat.lt_or_ge (4 * (oddSqSum (m + 1)).1) (oddSqSum (m + 1)).2 with
        | Or.inl h => h
        | Or.inr hge => False.elim (Nat.not_lt.mpr (Nat.mul_le_mul_right (m + 2) hge) hmul)
    exact ⟨hprev', hb', hlt⟩

/-- SO(3) `n = 4` Holley-Stroock conditional constant check: `4 * (5/3)^4 = 2500 / 81 < 31` (`2500 < 31 * 81 = 2511`). -/
theorem so3_n4_osc_and_holley_stroock :
    (4 * 5 ^ 4 = 2500) ∧ (3 ^ 4 = 81) ∧ (2500 < 31 * 81) :=
  ⟨rfl, rfl, by omega⟩

/-- SO(3) `n = 9` random-scan Glauber Dobrushin-LSI margin arithmetic check with explicit hypotheses:
    for `rho_lo >= 2495` (`/10000`) and `kappa_hi <= 263` (`/10^6`) (discharged in C05),
    `46 * kappa_hi <= 12098`, `eta <= 49/1000`, and `rho_min * (1 - 2*eta - eta^2) > 1/5` (`C_coarse <= 5`). -/
theorem so3_n9_glauber_margin_cert (rho_lo kappa_hi : Nat)
    (hrho : 2495 ≤ rho_lo) (hkap : kappa_hi ≤ 263) :
    (46 * kappa_hi ≤ 12098) ∧
    (46 * kappa_hi * 1000 ≤ 49 * (rho_lo * 100)) ∧
    (rho_lo * (1000000 - 98000 - 2401) > 2000 * 1000000) := by
  have h1 : 46 * kappa_hi ≤ 12098 := by omega
  have h2 : 46 * kappa_hi * 1000 ≤ 49 * (rho_lo * 100) := by omega
  have h3 : rho_lo * (1000000 - 98000 - 2401) > 2000 * 1000000 := by omega
  exact ⟨h1, h2, h3⟩

/-- SO(3) two-scale prefactor arithmetic check:
    Scale 1->0: `(2 + 31) * 5 = 165 <= 44700` and `288 * 31 * 5 = 44640 <= 44700`;
    Scale 0->-1: `44700 * 576 = 25747200 < 30000000`, and `9 * 4 = 36`. -/
theorem so3_antiferro_prefactor_cert (b : Nat) :
    ((2 + 31) * 5 ≤ 44700) ∧ (288 * 31 * 5 ≤ 44700) ∧
    (44700 * (4 * 144) < 30000000) ∧ (9 * (4 * b) = 36 * b) :=
  ⟨by omega, by omega, by omega, by omega⟩

/-- Exact binomial coefficient. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_zero_right : ∀ n : Nat, binom n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

private theorem binom_one_right : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | m + 1 => by
    have ih := binom_one_right m
    change binom m 0 + binom m 1 = m + 1
    rw [binom_zero_right m, ih]
    omega

private theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | m + 1, r + 1, h => by
    change binom m r + binom m (r + 1) = 0
    rw [binom_eq_zero_of_lt m r (by omega), binom_eq_zero_of_lt m (r + 1) (by omega)]

/-- Pascal absorption identity: `(k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k`. -/
theorem binom_absorb : ∀ n k : Nat, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ m => rfl
  | succ m ih =>
    intro k
    cases k with
    | zero =>
      rw [binom_one_right (m + 2), binom_zero_right (m + 1)]
      omega
    | succ r =>
      change (r + 2) * (binom (m + 1) (r + 1) + binom (m + 1) (r + 2)) = (m + 2) * binom (m + 1) (r + 1)
      rw [Nat.mul_add]
      have hA := ih (r + 1)
      have hB := ih r
      have hC : binom (m + 1) (r + 1) = binom m r + binom m (r + 1) := rfl
      have hstep : (r + 2) * binom (m + 1) (r + 1) = (r + 1) * binom (m + 1) (r + 1) + binom (m + 1) (r + 1) := by
        have : r + 2 = (r + 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      rw [hstep, hB, hA]
      have hsum : (m + 1) * binom m r + (m + 1) * binom m (r + 1) = (m + 1) * binom (m + 1) (r + 1) := by
        rw [← Nat.mul_add, ← hC]
      have hadd : (m + 2) * binom (m + 1) (r + 1) = (m + 1) * binom (m + 1) (r + 1) + binom (m + 1) (r + 1) := by
        have : m + 2 = (m + 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      omega

/-- Two-step binomial identity for all `k >= 1`, `n >= 0`. -/
theorem binom_two_step (k n : Nat) (hk : 1 ≤ k) :
    2 * k * (2 * k - 1) * binom (n + 2 * k) (2 * k) =
    (n + 2 * k) * (n + 2 * k - 1) * binom (n + 2 * k - 2) (2 * k - 2) := by
  cases k with
  | zero => omega
  | succ m =>
    have h2k : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have h2k1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have h2k2 : 2 * (m + 1) - 2 = 2 * m := by omega
    have hn1 : n + 2 * (m + 1) = (n + 2 * m + 1) + 1 := by omega
    have hn2 : n + 2 * (m + 1) - 1 = n + 2 * m + 1 := by omega
    have hn3 : n + 2 * (m + 1) - 2 = n + 2 * m := by omega
    rw [h2k1, h2k2, hn2, hn3]
    have step1 := binom_absorb (n + 2 * m + 1) (2 * m + 1)
    have step2 := binom_absorb (n + 2 * m) (2 * m)
    have hL : 2 * (m + 1) * (2 * m + 1) * binom (n + 2 * (m + 1)) (2 * (m + 1))
            = (2 * m + 1) * ((2 * m + 1 + 1) * binom ((n + 2 * m + 1) + 1) ((2 * m + 1) + 1)) := by
      rw [← h2k, ← hn1, Nat.mul_comm (2 * (m + 1)) (2 * m + 1), Nat.mul_assoc]
    rw [hL, step1]
    have hM : (2 * m + 1) * ((n + 2 * m + 1 + 1) * binom (n + 2 * m + 1) (2 * m + 1))
            = (n + 2 * m + 1 + 1) * ((2 * m + 1) * binom ((n + 2 * m) + 1) ((2 * m) + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 * m + 1) (n + 2 * m + 1 + 1), Nat.mul_assoc]
    rw [hM, step2]
    have hR : (n + 2 * m + 1 + 1) * ((n + 2 * m + 1) * binom (n + 2 * m) (2 * m))
            = (n + 2 * (m + 1)) * (n + 2 * m + 1) * binom (n + 2 * m) (2 * m) := by
      rw [← Nat.mul_assoc, ← hn1]
    exact hR

private theorem binom_horiz : ∀ a b : Nat, (b + 1) * binom a (b + 1) = (a - b) * binom a b := by
  intro a
  induction a with
  | zero =>
    intro b
    have h0 : binom 0 (b + 1) = 0 := rfl
    have hsub : 0 - b = 0 := by omega
    rw [h0, hsub]; omega
  | succ r ihr =>
    intro b
    cases b with
    | zero =>
      rw [binom_one_right (r + 1), binom_zero_right (r + 1)]
      omega
    | succ c =>
      if hrc : r < c + 1 then
        have hz1 := binom_eq_zero_of_lt (r + 1) (c + 2) (by omega)
        have hz2 : (r + 1) - (c + 1) = 0 := by omega
        rw [hz1, hz2]; omega
      else
        have hrec : binom (r + 1) (c + 2) = binom r (c + 1) + binom r (c + 2) := rfl
        have hrec2 : binom (r + 1) (c + 1) = binom r c + binom r (c + 1) := rfl
        have ha := ihr (c + 1)
        have hb := ihr c
        have hsub1 : (r + 1) - (c + 1) = r - c := by omega
        have hsub2 : r - c = (r - (c + 1)) + 1 := by omega
        rw [hrec, hrec2, hsub1, Nat.mul_add, Nat.mul_add]
        have h1' : (c + 2) * binom r (c + 1) = (c + 1) * binom r (c + 1) + binom r (c + 1) := by
          have : c + 2 = (c + 1) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        have h2' : (r - c) * binom r (c + 1) = (r - (c + 1)) * binom r (c + 1) + binom r (c + 1) := by
          rw [hsub2, Nat.add_mul, Nat.one_mul]
        rw [h1', hb, ha, h2']
        omega

/-- Shifted two-step binomial identity for `k >= 1`, `n >= 2`. -/
theorem binom_shift_two (k n : Nat) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    2 * k * (2 * k - 1) * binom (n + 2 * k - 2) (2 * k) =
    n * (n - 1) * binom (n + 2 * k - 2) (2 * k - 2) := by
  cases k with
  | zero => omega
  | succ m =>
    let a := n + 2 * (m + 1) - 2
    have h2k : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have h2k1 : 2 * (m + 1) - 1 = (2 * m) + 1 := by omega
    have h2k2 : 2 * (m + 1) - 2 = 2 * m := by omega
    have ha1 : a - (2 * m + 1) = n - 1 := by omega
    have ha2 : a - (2 * m) = n := by omega
    rw [h2k1, h2k2]
    have s1 := binom_horiz a (2 * m + 1)
    have s2 := binom_horiz a (2 * m)
    rw [ha1] at s1
    rw [ha2] at s2
    have hL : 2 * (m + 1) * (2 * m + 1) * binom a (2 * (m + 1))
            = (2 * m + 1) * ((2 * m + 1 + 1) * binom a ((2 * m + 1) + 1)) := by
      rw [← h2k, Nat.mul_comm (2 * (m + 1)) (2 * m + 1), Nat.mul_assoc]
    change 2 * (m + 1) * (2 * m + 1) * binom a (2 * (m + 1)) = n * (n - 1) * binom a (2 * m)
    rw [hL, s1]
    have hM : (2 * m + 1) * ((n - 1) * binom a (2 * m + 1))
            = (n - 1) * ((2 * m + 1) * binom a (2 * m + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 * m + 1) (n - 1), Nat.mul_assoc]
    rw [hM, s2, ← Nat.mul_assoc, Nat.mul_comm (n - 1) n]

/-- Exact binomial identity underlying the all-rank `SO(2k+1)` symmetric-traceless character ratio
    (for every `k >= 1`, `n >= 2`):
    `(2*k - 1) * (binom(n + 2*k, 2*k) - binom(n + 2*k - 2, 2*k)) = (2*n + 2*k - 1) * binom(n + 2*k - 2, 2*k - 2)`. -/
theorem so_odd_binomial_identity (k n : Nat) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (2 * k - 1) * (binom (n + 2 * k) (2 * k) - binom (n + 2 * k - 2) (2 * k)) =
    (2 * n + 2 * k - 1) * binom (n + 2 * k - 2) (2 * k - 2) := by
  have hA := binom_two_step k n hk
  have hB := binom_shift_two k n hk hn
  have hpos : 0 < 2 * k := by omega
  have hdiff_coef : (n + 2 * k) * (n + 2 * k - 1) - n * (n - 1) = 2 * k * (2 * n + 2 * k - 1) := by
    have h1 : (n + 2 * k) * (n + 2 * k - 1) = n * (n - 1) + 2 * k * (2 * n + 2 * k - 1) := by
      cases n with
      | zero => omega
      | succ r =>
        have hsub1 : r + 1 + 2 * k - 1 = r + 2 * k := by omega
        have hsub2 : r + 1 - 1 = r := by omega
        have hsub3 : 2 * (r + 1) + 2 * k - 1 = 2 * r + 2 * k + 1 := by omega
        rw [hsub1, hsub2, hsub3]
        have hexp1 : (r + 1 + 2 * k) * (r + 2 * k) =
            (r + 1) * r + (r + 1) * (2 * k) + 2 * k * r + 2 * k * (2 * k) := by
          rw [Nat.add_mul (r + 1) (2 * k) (r + 2 * k), Nat.mul_add (r + 1) r (2 * k),
              Nat.mul_add (2 * k) r (2 * k)]
          omega
        have hexp2 : 2 * k * (2 * r + 2 * k + 1) = 2 * k * (2 * r) + 2 * k * (2 * k) + 2 * k := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        have h2r : 2 * k * (2 * r) = 2 * k * r + 2 * k * r := by
          have hrr : 2 * r = r + r := by omega
          rw [hrr, Nat.mul_add]
        have hcomm : (r + 1) * (2 * k) + 2 * k * r = 2 * k * (2 * r) + 2 * k := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm r (2 * k), h2r]
          omega
        omega
    omega
  have hmul : 2 * k * ((2 * k - 1) * (binom (n + 2 * k) (2 * k) - binom (n + 2 * k - 2) (2 * k)))
            = 2 * k * ((2 * n + 2 * k - 1) * binom (n + 2 * k - 2) (2 * k - 2)) := by
    rw [← Nat.mul_assoc, Nat.mul_sub_left_distrib, hA, hB, ← Nat.sub_mul, hdiff_coef, Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

/-- Base cases `n = 0` and `n = 1` of the `SO(2k+1)` binomial identity for all `k >= 1`:
    at `n = 0`, `(2k-1)*1 = (2k-1)*1`; at `n = 1`, `(2k-1)*(2k+1) = (2k+1)*(2k-1)`. -/
theorem so_odd_binomial_n0_n1 (k : Nat) (hk : 1 ≤ k) :
    ((2 * k - 1) * 1 = (2 * 0 + 2 * k - 1) * 1) ∧
    ((2 * k - 1) * (2 * k + 1) = (2 * 1 + 2 * k - 1) * (2 * k - 1)) := by
  have h1 : 2 * 1 + 2 * k - 1 = 2 * k + 1 := by omega
  exact ⟨by omega, by rw [h1, Nat.mul_comm]⟩

/-- Concrete binomial dimension checks for `SO(3)`, `SO(5)`, and `SO(7)` (`n = 1, 2`). -/
theorem so_odd_concrete_checks :
    (binom 3 2 = 3) ∧ (binom 4 2 = 6) ∧
    (binom 5 4 = 5) ∧ (binom 6 4 - binom 4 4 = 14) ∧
    (binom 7 6 = 7) ∧ (binom 8 6 - binom 6 6 = 27) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end YM2DDyadicRG

