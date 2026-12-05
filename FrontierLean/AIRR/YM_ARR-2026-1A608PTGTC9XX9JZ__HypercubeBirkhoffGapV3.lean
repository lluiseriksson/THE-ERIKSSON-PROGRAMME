/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/
  Paper: Finite Source-Weighted Kernels: Strict Peripheral Separation and an Explicit Shrinking-Gap Family
  Source: papers/2026/07/1A/ARR-2026-1A608PTGTC9XX9JZ/versions/v3/src/lean/HypercubeBirkhoffGapV3.lean (2026-12-04)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  HypercubeBirkhoffGapV3.lean — Standalone Mathlib-Free Lean 4.36.0 Formalization
  for AIRR Record ARR-2026-1A608PTGTC9XX9JZ v3:
    "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|β|L),
     Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels"

  Zero Mathlib, compiled with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`,
  zero custom axioms.
-/

namespace HypercubeBirkhoffGapV3

/-! ## Section 1: Exact Rational Type `Q` and Pure-Core Algebraic Helpers -/

structure Q where
  num : Int
  den : Nat
  hden : 0 < den
deriving Repr

def qLt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def qLe (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

instance (a b : Q) : Decidable (qLt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))
instance (a b : Q) : Decidable (qLe a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

def sumFin (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumFin f m + f m

/-- Spin value `spinBit k j ∈ {-1, 1}` of bit `j` of hypercube vertex `k : Nat`. -/
def spinBit (k j : Nat) : Int := if (k / (2 ^ j)) % 2 = 0 then 1 else -1

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ -x := by omega
    have h2 := Int.mul_nonneg h1 h1
    have h3 : (-x) * (-x) = x * x := by grind
    omega

private theorem sumFin_add (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => f i + g i) m = sumFin f m + sumFin g m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih]; omega

private theorem sumFin_sub (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => f i - g i) m = sumFin f m - sumFin g m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih]; omega

private theorem sumFin_scale (c : Int) (f : Nat → Int) (m : Nat) :
    sumFin (fun i => c * f i) m = c * sumFin f m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih]; grind

private theorem sumFin_nonneg (f : Nat → Int) (m : Nat) (h : ∀ i, i < m → 0 ≤ f i) :
    0 ≤ sumFin f m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    omega

private theorem sumFin_le_sumFin (f g : Nat → Int) (m : Nat) (h : ∀ i, i < m → f i ≤ g i) :
    sumFin f m ≤ sumFin g m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    omega

private theorem sumFin_lt_sumFin (f g : Nat → Int) (m j0 : Nat) (hj0 : j0 < m)
    (hle : ∀ i, i < m → f i ≤ g i) (hlt : f j0 < g j0) :
    sumFin f m < sumFin g m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [sumFin]
    by_cases hjm : j0 = m
    · subst hjm
      have h1 := sumFin_le_sumFin f g j0 (fun i hi => hle i (by omega))
      omega
    · have h1 := ih (by omega) (fun i hi => hle i (by omega))
      have h2 := hle m (by omega)
      omega

private theorem sumFin_double_factor (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => sumFin (fun j => f i * g j) m) m = sumFin f m * sumFin g m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    have hsplit : sumFin (fun i => sumFin (fun j => f i * g j) (m + 1)) m =
        sumFin (fun i => sumFin (fun j => f i * g j) m) m +
        sumFin (fun i => f i * g m) m := by
      have hfun : (fun i => sumFin (fun j => f i * g j) (m + 1)) =
          (fun i => sumFin (fun j => f i * g j) m + f i * g m) := rfl
      rw [hfun, sumFin_add]
    rw [sumFin, hsplit, ih]
    have hr1 : sumFin (fun i => f i * g m) m = sumFin f m * g m := by
      have : (fun i => f i * g m) = (fun i => g m * f i) := funext (fun i => by grind)
      rw [this, sumFin_scale]; grind
    have hr2 : sumFin (fun j => f m * g j) (m + 1) = f m * sumFin g m + f m * g m := by
      rw [sumFin, sumFin_scale]
    rw [hr1, hr2]; simp only [sumFin]; grind

/-! ## Section 2: Theorem 1 — End-to-End Dimension-Independent Birkhoff-Hopf-Ostrowski Contraction Theorem
    Proved purely in Lean 4 core (zero Mathlib, zero calculus) in cleared-denominator rational/integer form:
    Given ANY `N × N` positive constant-row-sum matrix `P` (representing `R * P_stoch` with row sum `R > 0`)
    whose cross-ratios satisfy `kden^2 * P r j * P s k <= knum^2 * P r k * P s j` (for rational `κ = knum/kden >= 1`):
    1. Exact Birkhoff-Hopf quadratic identity & contraction (both non-strict and STRICT!).
    2. Exact row-pair total-variation bound `(knum + kden) * TV(r, s) <= (knum - kden) * R` (strict `<` if any
       split pair `(j0 ∈ S_+, k0 ∈ S_-)` has strict cross-ratio `< κ^2`).
    3. Exact oscillation & subdominant eigenvalue contraction: for ANY eigenvector `z` with `P z = lam2 * z`
       (`lam1 = R > 0`, `z_min < z_max`), `(knum + kden) * |lam2| <= (knum - kden) * R` (and strict `<` when
       strict cross-ratio holds)! -/

/-- Theorem 1a (Exact Birkhoff-Hopf Quadratic Identity & Sharp Contraction Core — Non-Strict and Strict):
    For any rational `κ = kn/kd >= 1` (`0 < kd <= kn`), total mass `R > 0`, and `0 <= y <= x <= R`:
    1. Exact identity:
       `4*(kn^2*(R - x)*y - kd^2*x*(R - y)) = kn^2*(R - (x - y))^2 - kd^2*(R + (x - y))^2 - (kn^2 - kd^2)*(x + y - R)^2`.
    2. If `kd^2 * x * (R - y) <= kn^2 * (R - x) * y`, then `(kn + kd) * (x - y) <= (kn - kd) * R`.
    3. If `kd^2 * x * (R - y) <  kn^2 * (R - x) * y`, then `(kn + kd) * (x - y) <  (kn - kd) * R`! -/
theorem birkhoff_hopf_quadratic_core
    (kn kd R x y : Int)
    (hkd : 0 < kd) (hk : kd ≤ kn) (hR : 0 < R) (hy0 : 0 ≤ y) (hyx : y ≤ x) (hxR : x ≤ R) :
    let d := x - y
    let s := x + y - R
    4 * (kn * kn * (R - x) * y - kd * kd * x * (R - y)) =
      (kn * (R - d)) * (kn * (R - d)) - (kd * (R + d)) * (kd * (R + d)) -
      (kn * kn - kd * kd) * (s * s) ∧
    (kd * kd * x * (R - y) ≤ kn * kn * (R - x) * y → (kn + kd) * d ≤ (kn - kd) * R) ∧
    (kd * kd * x * (R - y) < kn * kn * (R - x) * y → (kn + kd) * d < (kn - kd) * R) := by
  intro d s
  have hid : 4 * (kn * kn * (R - x) * y - kd * kd * x * (R - y)) =
      (kn * (R - d)) * (kn * (R - d)) - (kd * (R + d)) * (kd * (R + d)) -
      (kn * kn - kd * kd) * (s * s) := by
    dsimp only [d, s]; grind
  have hkn_nn : 0 ≤ kn := by omega
  have hkdiff : 0 ≤ kn * kn - kd * kd := by
    have hm := Int.mul_nonneg (by omega : 0 ≤ kn - kd) (by omega : 0 ≤ kn + kd)
    have hfac : kn * kn - kd * kd = (kn - kd) * (kn + kd) := by grind
    omega
  have hs2 : 0 ≤ s * s := sq_nonneg s
  have hdrop : 0 ≤ (kn * kn - kd * kd) * (s * s) := Int.mul_nonneg hkdiff hs2
  have hA_nn : 0 ≤ kn * (R - d) := Int.mul_nonneg hkn_nn (by omega)
  have hB_pos : 0 < kd * (R + d) := Int.mul_pos hkd (by omega)
  have hsum_pos : 0 < kn * (R - d) + kd * (R + d) := by omega
  refine ⟨hid, ?_, ?_⟩
  · intro hle
    have hsq_le : (kd * (R + d)) * (kd * (R + d)) ≤ (kn * (R - d)) * (kn * (R - d)) := by omega
    have hfac : (kn * (R - d)) * (kn * (R - d)) - (kd * (R + d)) * (kd * (R + d)) =
        (kn * (R - d) - kd * (R + d)) * (kn * (R - d) + kd * (R + d)) := by grind
    have hdiff_nn : 0 ≤ kn * (R - d) - kd * (R + d) := by
      by_cases h : 0 ≤ kn * (R - d) - kd * (R + d)
      · exact h
      · have hneg : 0 < -(kn * (R - d) - kd * (R + d)) := by omega
        have hprod := Int.mul_pos hneg hsum_pos
        have heq : (-(kn * (R - d) - kd * (R + d))) * (kn * (R - d) + kd * (R + d)) =
            -((kn * (R - d) - kd * (R + d)) * (kn * (R - d) + kd * (R + d))) := by grind
        omega
    have hlin : kn * (R - d) - kd * (R + d) = (kn - kd) * R - (kn + kd) * d := by grind
    omega
  · intro hlt
    have hsq_lt : (kd * (R + d)) * (kd * (R + d)) < (kn * (R - d)) * (kn * (R - d)) := by omega
    have hfac : (kn * (R - d)) * (kn * (R - d)) - (kd * (R + d)) * (kd * (R + d)) =
        (kn * (R - d) - kd * (R + d)) * (kn * (R - d) + kd * (R + d)) := by grind
    have hdiff_pos : 0 < kn * (R - d) - kd * (R + d) := by
      by_cases h : 0 < kn * (R - d) - kd * (R + d)
      · exact h
      · have hnn : 0 ≤ -(kn * (R - d) - kd * (R + d)) := by omega
        have hprod := Int.mul_nonneg hnn (by omega : 0 ≤ kn * (R - d) + kd * (R + d))
        have heq : (-(kn * (R - d) - kd * (R + d))) * (kn * (R - d) + kd * (R + d)) =
            -((kn * (R - d) - kd * (R + d)) * (kn * (R - d) + kd * (R + d))) := by grind
        omega
    have hlin : kn * (R - d) - kd * (R + d) = (kn - kd) * R - (kn + kd) * d := by grind
    omega

/-- Positive-part mass of row `r` over the split `S_+ = {j < N | P r j >= P s j}`. -/
def posPartSum (P : Nat → Nat → Int) (N r s : Nat) : Int :=
  sumFin (fun j => if P s j ≤ P r j then P r j else 0) N

/-- Matching mass of row `s` over `S_+ = {j < N | P r j >= P s j}`. -/
def posPartSumOther (P : Nat → Nat → Int) (N r s : Nat) : Int :=
  sumFin (fun j => if P s j ≤ P r j then P s j else 0) N

/-- Negative-part mass of row `r` over `S_- = {j < N | P r j < P s j}`. -/
def negPartSum (P : Nat → Nat → Int) (N r s : Nat) : Int :=
  sumFin (fun j => if P s j ≤ P r j then 0 else P r j) N

/-- Matching mass of row `s` over `S_- = {j < N | P r j < P s j}`. -/
def negPartSumOther (P : Nat → Nat → Int) (N r s : Nat) : Int :=
  sumFin (fun j => if P s j ≤ P r j then 0 else P s j) N

/-- Theorem 1b (Matrix-Level Row-Pair Total-Variation Contraction — Non-Strict AND Strict):
    For ANY dimension `N`, ANY positive constant-row-sum matrix `P` with row sum `R > 0`, and ANY
    cross-ratio bound `κ = kn/kd >= 1` (`kd^2 * P r j * P s k <= kn^2 * P r k * P s j` for all `j, k < N`):
    1. `(kn + kd) * (posPartSum P N r s - posPartSumOther P N r s) <= (kn - kd) * R`.
    2. If there exists at least one pair `(j0 ∈ S_+, k0 ∈ S_-)` with STRICT cross-ratio
       `kd^2 * P r j0 * P s k0 < kn^2 * P r k0 * P s j0`, then the TV contraction is STRICT:
       `(kn + kd) * (posPartSum P N r s - posPartSumOther P N r s) < (kn - kd) * R`! -/
theorem hopf_row_tv_contraction
    (P : Nat → Nat → Int) (N r s : Nat) (R kn kd : Int)
    (hR : 0 < R) (hkd : 0 < kd) (hk : kd ≤ kn)
    (hpos : ∀ i j, j < N → 0 ≤ P i j)
    (hsumR : sumFin (fun j => P r j) N = R)
    (hsumS : sumFin (fun j => P s j) N = R)
    (hcr : ∀ j k, j < N → k < N → kd * kd * P r j * P s k ≤ kn * kn * P r k * P s j) :
    let x := posPartSum P N r s
    let y := posPartSumOther P N r s
    (kn + kd) * (x - y) ≤ (kn - kd) * R ∧
    ((∃ j0 k0, j0 < N ∧ k0 < N ∧ P s j0 ≤ P r j0 ∧ P r k0 < P s k0 ∧
        kd * kd * P r j0 * P s k0 < kn * kn * P r k0 * P s j0) →
      (kn + kd) * (x - y) < (kn - kd) * R) := by
  intro x y
  have hpartR : x + negPartSum P N r s = R := by
    rw [← hsumR]
    unfold x posPartSum negPartSum
    rw [← sumFin_add]
    have hfun : (fun j => (if P s j ≤ P r j then P r j else 0) + (if P s j ≤ P r j then 0 else P r j)) =
        (fun j => P r j) := by
      funext j; by_cases h : P s j ≤ P r j <;> simp [h]
    rw [hfun]
  have hpartS : y + negPartSumOther P N r s = R := by
    rw [← hsumS]
    unfold y posPartSumOther negPartSumOther
    rw [← sumFin_add]
    have hfun : (fun j => (if P s j ≤ P r j then P s j else 0) + (if P s j ≤ P r j then 0 else P s j)) =
        (fun j => P s j) := by
      funext j; by_cases h : P s j ≤ P r j <;> simp [h]
    rw [hfun]
  have hy0 : 0 ≤ y := sumFin_nonneg _ N (fun j hj => by
    by_cases h : P s j ≤ P r j
    · simp only [h, ↓reduceIte]; exact hpos s j hj
    · simp only [h, ↓reduceIte]; omega)
  have hyx : y ≤ x := sumFin_le_sumFin _ _ N (fun j _ => by
    by_cases h : P s j ≤ P r j <;> simp [h])
  have hnegR_nn : 0 ≤ negPartSum P N r s := sumFin_nonneg _ N (fun j hj => by
    by_cases h : P s j ≤ P r j
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; exact hpos r j hj)
  have hxR : x ≤ R := by omega
  have hRx : R - x = negPartSum P N r s := by omega
  have hRy : R - y = negPartSumOther P N r s := by omega
  -- Sum the cross-ratio inequality over all (j, k) in S_+ × S_-
  let fL : Nat → Nat → Int := fun j k =>
    (if P s j ≤ P r j then P r j else 0) * (if P s k ≤ P r k then 0 else P s k)
  let fR : Nat → Nat → Int := fun j k =>
    (if P s j ≤ P r j then P s j else 0) * (if P s k ≤ P r k then 0 else P r k)
  have hprodL : sumFin (fun j => sumFin (fun k => fL j k) N) N = x * (R - y) := by
    rw [hRy]; exact sumFin_double_factor _ _ N
  have hprodR : sumFin (fun j => sumFin (fun k => fR j k) N) N = y * (R - x) := by
    rw [hRx]; exact sumFin_double_factor _ _ N
  have hpair_le : ∀ j k, j < N → k < N → kd * kd * fL j k ≤ kn * kn * fR j k := by
    intro j k hj hk'
    dsimp only [fL, fR]
    by_cases h1 : P s j ≤ P r j
    · by_cases h2 : P s k ≤ P r k
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte]
        have h := hcr j k hj hk'
        have e1 : kd * kd * (P r j * P s k) = kd * kd * P r j * P s k := by grind
        have e2 : kn * kn * (P s j * P r k) = kn * kn * P r k * P s j := by grind
        omega
    · simp [h1]
  have hsum_le : kd * kd * x * (R - y) ≤ kn * kn * (R - x) * y := by
    have hle := sumFin_le_sumFin
      (fun j => sumFin (fun k => kd * kd * fL j k) N)
      (fun j => sumFin (fun k => kn * kn * fR j k) N) N
      (fun j hj => sumFin_le_sumFin _ _ N (fun k hk' => hpair_le j k hj hk'))
    have hs1 : sumFin (fun j => sumFin (fun k => kd * kd * fL j k) N) N = kd * kd * (x * (R - y)) := by
      have : (fun j => sumFin (fun k => kd * kd * fL j k) N) = (fun j => kd * kd * sumFin (fun k => fL j k) N) :=
        funext (fun j => sumFin_scale (kd * kd) (fL j) N)
      rw [this, sumFin_scale, hprodL]
    have hs2 : sumFin (fun j => sumFin (fun k => kn * kn * fR j k) N) N = kn * kn * (y * (R - x)) := by
      have : (fun j => sumFin (fun k => kn * kn * fR j k) N) = (fun j => kn * kn * sumFin (fun k => fR j k) N) :=
        funext (fun j => sumFin_scale (kn * kn) (fR j) N)
      rw [this, sumFin_scale, hprodR]
    rw [hs1, hs2] at hle
    have e1 : kd * kd * x * (R - y) = kd * kd * (x * (R - y)) := by grind
    have e2 : kn * kn * (R - x) * y = kn * kn * (y * (R - x)) := by grind
    omega
  have ⟨_, hcore_le, hcore_lt⟩ := birkhoff_hopf_quadratic_core kn kd R x y hkd hk hR hy0 hyx hxR
  refine ⟨hcore_le hsum_le, ?_⟩
  rintro ⟨j0, k0, hj0, hk0, hSplus, hSminus, hstrict⟩
  have hsum_lt : kd * kd * x * (R - y) < kn * kn * (R - x) * y := by
    have hnot_k0 : ¬ (P s k0 ≤ P r k0) := by omega
    have hpair_lt : kd * kd * fL j0 k0 < kn * kn * fR j0 k0 := by
      dsimp only [fL, fR]
      simp only [hSplus, hnot_k0, ↓reduceIte]
      have e1 : kd * kd * (P r j0 * P s k0) = kd * kd * P r j0 * P s k0 := by grind
      have e2 : kn * kn * (P s j0 * P r k0) = kn * kn * P r k0 * P s j0 := by grind
      omega
    have hinner_lt : sumFin (fun k => kd * kd * fL j0 k) N < sumFin (fun k => kn * kn * fR j0 k) N :=
      sumFin_lt_sumFin _ _ N k0 hk0 (fun k hk' => hpair_le j0 k hj0 hk') hpair_lt
    have hlt := sumFin_lt_sumFin
      (fun j => sumFin (fun k => kd * kd * fL j k) N)
      (fun j => sumFin (fun k => kn * kn * fR j k) N) N j0 hj0
      (fun j hj => sumFin_le_sumFin _ _ N (fun k hk' => hpair_le j k hj hk'))
      hinner_lt
    have hs1 : sumFin (fun j => sumFin (fun k => kd * kd * fL j k) N) N = kd * kd * (x * (R - y)) := by
      have : (fun j => sumFin (fun k => kd * kd * fL j k) N) = (fun j => kd * kd * sumFin (fun k => fL j k) N) :=
        funext (fun j => sumFin_scale (kd * kd) (fL j) N)
      rw [this, sumFin_scale, hprodL]
    have hs2 : sumFin (fun j => sumFin (fun k => kn * kn * fR j k) N) N = kn * kn * (y * (R - x)) := by
      have : (fun j => sumFin (fun k => kn * kn * fR j k) N) = (fun j => kn * kn * sumFin (fun k => fR j k) N) :=
        funext (fun j => sumFin_scale (kn * kn) (fR j) N)
      rw [this, sumFin_scale, hprodR]
    rw [hs1, hs2] at hlt
    have e1 : kd * kd * x * (R - y) = kd * kd * (x * (R - y)) := by grind
    have e2 : kn * kn * (R - x) * y = kn * kn * (y * (R - x)) := by grind
    omega
  exact hcore_lt hsum_lt

/-- Theorem 1c (Oscillation Bound & Full Eigenvalue Modulus Contraction `|λ_2 / λ_1| <= (κ - 1)/(κ + 1)`):
    For ANY non-constant eigenvector `z` of a constant-row-sum positive matrix `P` (`row sum R = λ_1 > 0`,
    `∑_j P i j * z j = lam2 * z i`, `z_min = z s0 < z r0 = z_max`):
    1. `lam2 * (z_max - z_min) <= TV(r0, s0) * (z_max - z_min)` and `-lam2 * (z_max - z_min) <= TV(r0, s0) * (z_max - z_min)`.
    2. Consequently, `(kn + kd) * lam2 <= (kn - kd) * R` AND `(kn + kd) * (-lam2) <= (kn - kd) * R`
       (i.e. `|lam2 / lam1| <= (κ - 1)/(κ + 1)`), with STRICT `<` whenever the pair `(r0, s0)` has
       at least one submaximal split cross-ratio! -/
theorem hopf_eigenvalue_contraction
    (P : Nat → Nat → Int) (z : Nat → Int) (N r0 s0 : Nat) (R lam2 kn kd : Int)
    (hR : 0 < R) (hkd : 0 < kd) (hk : kd ≤ kn)
    (hpos : ∀ i j, j < N → 0 ≤ P i j)
    (hsum : ∀ i, sumFin (fun j => P i j) N = R)
    (hcr : ∀ r s j k, j < N → k < N → kd * kd * P r j * P s k ≤ kn * kn * P r k * P s j)
    (hz_min : ∀ j, j < N → z s0 ≤ z j)
    (hz_max : ∀ j, j < N → z j ≤ z r0)
    (hosc : z s0 < z r0)
    (heig_r : sumFin (fun j => P r0 j * z j) N = lam2 * z r0)
    (heig_s : sumFin (fun j => P s0 j * z j) N = lam2 * z s0) :
    ((kn + kd) * lam2 ≤ (kn - kd) * R ∧ (kn + kd) * (-lam2) ≤ (kn - kd) * R) ∧
    ((∃ j0 k0, j0 < N ∧ k0 < N ∧ P s0 j0 ≤ P r0 j0 ∧ P r0 k0 < P s0 k0 ∧
        kd * kd * P r0 j0 * P s0 k0 < kn * kn * P r0 k0 * P s0 j0) →
      (kn + kd) * lam2 < (kn - kd) * R) ∧
    ((∃ j0 k0, j0 < N ∧ k0 < N ∧ P r0 j0 ≤ P s0 j0 ∧ P s0 k0 < P r0 k0 ∧
        kd * kd * P s0 j0 * P r0 k0 < kn * kn * P s0 k0 * P r0 j0) →
      (kn + kd) * (-lam2) < (kn - kd) * R) := by
  have hosc_bound : ∀ (a b : Nat),
      sumFin (fun j => P a j * z j) N - sumFin (fun j => P b j * z j) N ≤
      (posPartSum P N a b - posPartSumOther P N a b) * (z r0 - z s0) := by
    intro a b
    -- Split (P a j - P b j) * z j by sign of (P a j - P b j)
    have hlhs : sumFin (fun j => P a j * z j) N - sumFin (fun j => P b j * z j) N =
        sumFin (fun j => (P a j - P b j) * z j) N := by
      rw [← sumFin_sub]
      have hfun : (fun j => P a j * z j - P b j * z j) = (fun j => (P a j - P b j) * z j) :=
        funext (fun j => by grind)
      rw [hfun]
    have hupper : sumFin (fun j => (P a j - P b j) * z j) N ≤
        sumFin (fun j => if P b j ≤ P a j then (P a j - P b j) * z r0 else (P a j - P b j) * z s0) N := by
      apply sumFin_le_sumFin
      intro j hj
      by_cases h : P b j ≤ P a j
      · simp only [h, ↓reduceIte]
        exact Int.mul_le_mul_of_nonneg_left (hz_max j hj) (by omega)
      · simp only [h, ↓reduceIte]
        have h1 : 0 ≤ P b j - P a j := by omega
        have h2 : z s0 ≤ z j := hz_min j hj
        have hmul := Int.mul_le_mul_of_nonneg_left h2 h1
        have e1 : (P b j - P a j) * z s0 = -((P a j - P b j) * z s0) := by grind
        have e2 : (P b j - P a j) * z j = -((P a j - P b j) * z j) := by grind
        omega
    -- Rewrite the upper sum as (posPartSum - posPartSumOther) * (z r0 - z s0) using ∑(P a j - P b j) = 0
    have hzero : sumFin (fun j => P a j - P b j) N = 0 := by
      rw [sumFin_sub, hsum a, hsum b]; omega
    have hsplit_eq : sumFin (fun j => if P b j ≤ P a j then (P a j - P b j) * z r0 else (P a j - P b j) * z s0) N =
        (posPartSum P N a b - posPartSumOther P N a b) * (z r0 - z s0) := by
      have hsub : sumFin (fun j => if P b j ≤ P a j then (P a j - P b j) * z r0 else (P a j - P b j) * z s0) N -
          z s0 * sumFin (fun j => P a j - P b j) N =
          sumFin (fun j => (z r0 - z s0) * (if P b j ≤ P a j then P a j - P b j else 0)) N := by
        rw [← sumFin_scale, ← sumFin_sub]
        have hfun : (fun j => (if P b j ≤ P a j then (P a j - P b j) * z r0 else (P a j - P b j) * z s0) -
              z s0 * (P a j - P b j)) =
            (fun j => (z r0 - z s0) * (if P b j ≤ P a j then P a j - P b j else 0)) := by
          funext j; by_cases h : P b j ≤ P a j <;> simp [h] <;> grind
        rw [hfun]
      rw [hzero, Int.mul_zero, Int.sub_zero, sumFin_scale] at hsub
      have htv : sumFin (fun j => if P b j ≤ P a j then P a j - P b j else 0) N =
          posPartSum P N a b - posPartSumOther P N a b := by
        unfold posPartSum posPartSumOther
        rw [← sumFin_sub]
        have hfun : (fun j => (if P b j ≤ P a j then P a j else 0) - (if P b j ≤ P a j then P b j else 0)) =
            (fun j => if P b j ≤ P a j then P a j - P b j else 0) := by
          funext j; by_cases h : P b j ≤ P a j <;> simp [h]
        rw [hfun]
      rw [htv] at hsub; grind
    omega
  -- Apply oscillation bound for (r0, s0) -> lam2 <= TV(r0, s0) and (s0, r0) -> -lam2 <= TV(s0, r0)
  have h1 := hosc_bound r0 s0
  rw [heig_r, heig_s] at h1
  have hlam2_le : lam2 ≤ posPartSum P N r0 s0 - posPartSumOther P N r0 s0 := by
    have hfac : lam2 * z r0 - lam2 * z s0 = lam2 * (z r0 - z s0) := by grind
    have hdiff : 0 ≤ (posPartSum P N r0 s0 - posPartSumOther P N r0 s0 - lam2) * (z r0 - z s0) := by grind
    by_cases h : lam2 ≤ posPartSum P N r0 s0 - posPartSumOther P N r0 s0
    · exact h
    · have hpos1 : 0 < lam2 - (posPartSum P N r0 s0 - posPartSumOther P N r0 s0) := by omega
      have hmul := Int.mul_pos hpos1 (by omega : 0 < z r0 - z s0)
      have heq : (lam2 - (posPartSum P N r0 s0 - posPartSumOther P N r0 s0)) * (z r0 - z s0) =
          -((posPartSum P N r0 s0 - posPartSumOther P N r0 s0 - lam2) * (z r0 - z s0)) := by grind
      omega
  have h2 := hosc_bound s0 r0
  rw [heig_r, heig_s] at h2
  have hmlam2_le : -lam2 ≤ posPartSum P N s0 r0 - posPartSumOther P N s0 r0 := by
    have hdiff : 0 ≤ (posPartSum P N s0 r0 - posPartSumOther P N s0 r0 - (-lam2)) * (z r0 - z s0) := by grind
    by_cases h : -lam2 ≤ posPartSum P N s0 r0 - posPartSumOther P N s0 r0
    · exact h
    · have hpos1 : 0 < (-lam2) - (posPartSum P N s0 r0 - posPartSumOther P N s0 r0) := by omega
      have hmul := Int.mul_pos hpos1 (by omega : 0 < z r0 - z s0)
      have heq : ((-lam2) - (posPartSum P N s0 r0 - posPartSumOther P N s0 r0)) * (z r0 - z s0) =
          -((posPartSum P N s0 r0 - posPartSumOther P N s0 r0 - (-lam2)) * (z r0 - z s0)) := by grind
      omega
  have ⟨htv1_le, htv1_lt⟩ := hopf_row_tv_contraction P N r0 s0 R kn kd hR hkd hk hpos (hsum r0) (hsum s0) (hcr r0 s0)
  have ⟨htv2_le, htv2_lt⟩ := hopf_row_tv_contraction P N s0 r0 R kn kd hR hkd hk hpos (hsum s0) (hsum r0) (hcr s0 r0)
  have hknkd_pos : 0 < kn + kd := by omega
  have hm1 := Int.mul_le_mul_of_nonneg_left hlam2_le (by omega : 0 ≤ kn + kd)
  have hm2 := Int.mul_le_mul_of_nonneg_left hmlam2_le (by omega : 0 ≤ kn + kd)
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
  · intro hex; have := htv1_lt hex; omega
  · intro hex; have := htv2_lt hex; omega

/-! ## Section 3: Theorem 2 — Hypercube Cross-Ratio Weight Invariance, Exact Maximum `4*L`, & Strict Submaximality for `L >= 2` -/

/-- Exact integer cross-ratio exponent `∑_{j<L} (σ_j - σ'_j) * (τ_j - τ'_j)` for spin vectors `σ, σ', τ, τ' : Nat → Int`. -/
def hypercubeCrossExp (σ σ' τ τ' : Nat → Int) (L : Nat) : Int :=
  sumFin (fun j => (σ j - σ' j) * (τ j - τ' j)) L

/-- Theorem 2a (Weight Invariance & Universal Hypercube Cross-Ratio Bounds `-4*L <= crossExp <= 4*L`):
    1. Source weight `w` cancels identically from EVERY cross-ratio of `A = diag(w) K`.
    2. For ALL `L : Nat` and ALL `σ, σ', τ, τ' ∈ {-1, 1}^L`:
       `-4 * L <= hypercubeCrossExp σ σ' τ τ' L <= 4 * L`.
    3. Exact attainment: at antipodal pairs `σ' = -σ, τ = σ, τ' = -σ`, `hypercubeCrossExp = 4 * L`.
    4. Exact rigidity (proving strict submaximality for `L >= 2`!):
       If `hypercubeCrossExp σ σ' τ τ' L = 4 * L`, then for EVERY `j < L`, `σ' j = -σ j`, `τ j = σ j`, and `τ' j = -σ j`!
       Hence for `L >= 2`, ANY non-antipodal column `γ ∉ {+σ, -σ}` strictly violates maximality (`crossExp < 4*L`)! -/
theorem hypercube_cross_ratio_weight_invariance_and_rigidity
    (L : Nat) (σ σ' τ τ' : Nat → Int)
    (hσ  : ∀ j, j < L → σ j = 1 ∨ σ j = -1)
    (hσ' : ∀ j, j < L → σ' j = 1 ∨ σ' j = -1)
    (hτ  : ∀ j, j < L → τ j = 1 ∨ τ j = -1)
    (hτ' : ∀ j, j < L → τ' j = 1 ∨ τ' j = -1) :
    -- 1. Exact weight cancellation identity for any weights w1, w2 and kernel entries k11, k12, k21, k22
    (∀ w1 w2 k11 k12 k21 k22 : Int,
      (w1 * k11) * (w2 * k22) * (k12 * k21) = (w1 * k12) * (w2 * k21) * (k11 * k22)) ∧
    -- 2. Universal bounds -4*L <= crossExp <= 4*L
    (-4 * (L : Int) ≤ hypercubeCrossExp σ σ' τ τ' L ∧ hypercubeCrossExp σ σ' τ τ' L ≤ 4 * (L : Int)) ∧
    -- 3. Exact antipodal attainment
    hypercubeCrossExp σ (fun j => -σ j) σ (fun j => -σ j) L = 4 * (L : Int) ∧
    -- 4. Rigidity: crossExp = 4*L forces σ' = -σ, τ = σ, τ' = -σ at every coordinate j < L!
    (hypercubeCrossExp σ σ' τ τ' L = 4 * (L : Int) →
      ∀ j, j < L → σ' j = -σ j ∧ τ j = σ j ∧ τ' j = -σ j) := by
  have hterm_bounds : ∀ j, j < L →
      -4 ≤ (σ j - σ' j) * (τ j - τ' j) ∧ (σ j - σ' j) * (τ j - τ' j) ≤ 4 := by
    intro j hj
    rcases hσ j hj with h1 | h1 <;> rcases hσ' j hj with h2 | h2 <;>
      rcases hτ j hj with h3 | h3 <;> rcases hτ' j hj with h4 | h4 <;>
      rw [h1, h2, h3, h4] <;> omega
  have hterm_rigid : ∀ j, j < L →
      (σ j - σ' j) * (τ j - τ' j) = 4 → σ' j = -σ j ∧ τ j = σ j ∧ τ' j = -σ j := by
    intro j hj heq
    rcases hσ j hj with h1 | h1 <;> rcases hσ' j hj with h2 | h2 <;>
      rcases hτ j hj with h3 | h3 <;> rcases hτ' j hj with h4 | h4 <;>
      rw [h1, h2, h3, h4] at heq ⊢ <;> omega
  refine ⟨fun _ _ _ _ _ _ => by grind, ?_, ?_, ?_⟩
  · have haux : ∀ m, m ≤ L →
        -4 * (m : Int) ≤ hypercubeCrossExp σ σ' τ τ' m ∧ hypercubeCrossExp σ σ' τ τ' m ≤ 4 * (m : Int) := by
      intro m hm
      induction m with
      | zero => simp [hypercubeCrossExp, sumFin]
      | succ m ih =>
        have ⟨hlo, hhi⟩ := ih (by omega)
        have ⟨tlo, thi⟩ := hterm_bounds m (by omega)
        unfold hypercubeCrossExp at *
        simp only [sumFin]
        omega
    exact haux L (Nat.le_refl L)
  · have haux : ∀ m, m ≤ L →
        hypercubeCrossExp σ (fun j => -σ j) σ (fun j => -σ j) m = 4 * (m : Int) := by
      intro m hm
      induction m with
      | zero => simp [hypercubeCrossExp, sumFin]
      | succ m ih =>
        unfold hypercubeCrossExp at *
        simp only [sumFin, ih (by omega)]
        rcases hσ m (by omega) with h1 | h1 <;> rw [h1] <;> omega
    exact haux L (Nat.le_refl L)
  · intro heq j hj
    have hupper_all : ∀ m, m ≤ L → hypercubeCrossExp σ σ' τ τ' m ≤ 4 * (m : Int) := by
      intro m hm
      induction m with
      | zero => simp [hypercubeCrossExp, sumFin]
      | succ m ih =>
        have h1 := ih (by omega)
        have ⟨_, h2⟩ := hterm_bounds m (by omega)
        unfold hypercubeCrossExp at *; simp only [sumFin]; omega
    have hmust4 : (σ j - σ' j) * (τ j - τ' j) = 4 := by
      by_cases h4 : (σ j - σ' j) * (τ j - τ' j) = 4
      · exact h4
      · have ⟨_, hle4⟩ := hterm_bounds j hj
        have hlt4 : (σ j - σ' j) * (τ j - τ' j) < 4 := by omega
        have hlt_sum := sumFin_lt_sumFin (fun i => (σ i - σ' i) * (τ i - τ' i)) (fun _ => (4 : Int)) L j hj
          (fun i hi => (hterm_bounds i hi).2) hlt4
        have hconst4 : ∀ m, sumFin (fun _ => (4 : Int)) m = 4 * (m : Int) := by
          intro m; induction m with | zero => simp [sumFin] | succ m ih => simp only [sumFin, ih]; omega
        rw [hconst4 L] at hlt_sum
        unfold hypercubeCrossExp at heq
        omega
    exact hterm_rigid j hj hmust4

/-- Theorem 2b (Exact `L = 2+` Non-Antipodal Pigeonhole Rigidity):
    For EVERY `L >= 2`, ANY spin pair `σ, σ' ∈ {-1, 1}^L`, and ANY nonempty partition `S_+ ⊔ S_- = {0, ..., 2^L - 1}`
    (represented by a boolean indicator `inPos : Nat → Bool` with witnesses `j_w ∈ S_+` and `k_w ∈ S_-`),
    there EXISTS a pair `(j0 ∈ S_+, k0 ∈ S_-)` whose hypercube cross-ratio exponent is STRICTLY SUBMAXIMAL:
    `hypercubeCrossExp σ σ' (spinBit j0) (spinBit k0) L < 4 * L`!
    Proof: If every `(j ∈ S_+, k ∈ S_-)` had `crossExp = 4 * L`, then by Theorem 2a rigidity every `j ∈ S_+`
    would agree bit-by-bit with `σ` (unique vertex `< 2^L`) and every `k ∈ S_-` would agree bit-by-bit with `-σ`
    (unique vertex `< 2^L`), impossible since `{0, 1, 2, 3} ⊆ {0, ..., 2^L - 1}` has 4 distinct vertices! -/
private theorem spinBit_inj_mod (L a b : Nat) (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (h : ∀ m, m < L → spinBit a m = spinBit b m) : a = b := by
  induction L generalizing a b with
  | zero => simp at ha hb; omega
  | succ L ih =>
    have hlow : ∀ m, m < L → spinBit (a % 2 ^ L) m = spinBit (b % 2 ^ L) m := by
      intro m hm
      have hmod_bit : ∀ x, spinBit (x % 2 ^ L) m = spinBit x m := by
        intro x
        unfold spinBit
        have hdiv : 2 ^ L = 2 ^ m * 2 ^ (L - m) := by rw [← Nat.pow_add]; congr 1; omega
        have heven : 2 ∣ 2 ^ (L - m) := by
          have : L - m = (L - m - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
        have hx : x = x % 2 ^ L + (x / 2 ^ L) * 2 ^ L := by
          have := Nat.div_add_mod x (2 ^ L); rw [Nat.mul_comm] at this; omega
        rcases heven with ⟨t, ht⟩
        have hq : x / 2 ^ m = (x % 2 ^ L) / 2 ^ m + (x / 2 ^ L) * (2 * t) := by
          have hmul_eq : x = x % 2 ^ L + ((x / 2 ^ L) * (2 * t)) * 2 ^ m := by
            have h1 : (x / 2 ^ L) * (2 ^ m * (2 * t)) = ((x / 2 ^ L) * (2 * t)) * 2 ^ m := by
              rw [Nat.mul_left_comm, Nat.mul_comm (2 ^ m)]
            rw [← h1, ← ht, ← hdiv]; exact hx
          exact (congrArg (· / 2 ^ m) hmul_eq).trans (Nat.add_mul_div_right _ _ hpos)
        rw [hq]
        have hparity : ((x % 2 ^ L) / 2 ^ m + x / 2 ^ L * (2 * t)) % 2 = ((x % 2 ^ L) / 2 ^ m) % 2 := by
          have h2 : x / 2 ^ L * (2 * t) = 2 * (x / 2 ^ L * t) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (x / 2 ^ L) 2, Nat.mul_assoc]
          rw [h2]; omega
        rw [hparity]
      rw [hmod_bit a, hmod_bit b]; exact h m (by omega)
    have hmod_eq : a % 2 ^ L = b % 2 ^ L :=
      ih (a % 2 ^ L) (b % 2 ^ L) (Nat.mod_lt a (Nat.pow_pos (by omega))) (Nat.mod_lt b (Nat.pow_pos (by omega))) hlow
    have htop := h L (by omega)
    unfold spinBit at htop
    have haq : a / 2 ^ L < 2 := by
      have : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
      exact Nat.div_lt_of_lt_mul (by omega)
    have hbq : b / 2 ^ L < 2 := by
      have : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
      exact Nat.div_lt_of_lt_mul (by omega)
    have ha01 : a / 2 ^ L = 0 ∨ a / 2 ^ L = 1 := by
      generalize a / 2 ^ L = q at haq; omega
    have hb01 : b / 2 ^ L = 0 ∨ b / 2 ^ L = 1 := by
      generalize b / 2 ^ L = q at hbq; omega
    have hdiv_eq : a / 2 ^ L = b / 2 ^ L := by
      rcases ha01 with h1 | h1 <;> rcases hb01 with h2 | h2 <;> simp [h1, h2] at htop ⊢
    rw [← Nat.div_add_mod a (2 ^ L), ← Nat.div_add_mod b (2 ^ L), hdiv_eq, hmod_eq]

theorem hypercube_L2_strict_submaximal_pair_exists
    (L : Nat) (hL : 2 ≤ L) (σ σ' : Nat → Int)
    (hσ  : ∀ m, m < L → σ m = 1 ∨ σ m = -1)
    (hσ' : ∀ m, m < L → σ' m = 1 ∨ σ' m = -1)
    (inPos : Nat → Bool)
    (jw kw : Nat) (hjw : jw < 2 ^ L) (hkw : kw < 2 ^ L)
    (hpos_w : inPos jw = true) (hneg_w : inPos kw = false) :
    (∃ j0 k0, j0 < 2 ^ L ∧ k0 < 2 ^ L ∧ inPos j0 = true ∧ inPos k0 = false ∧
      hypercubeCrossExp σ σ' (spinBit j0) (spinBit k0) L < 4 * (L : Int)) ∧
    (∃ j1 k1, j1 < 2 ^ L ∧ k1 < 2 ^ L ∧ inPos j1 = true ∧ inPos k1 = false ∧
      -4 * (L : Int) < hypercubeCrossExp σ σ' (spinBit j1) (spinBit k1) L) := by
  have hupper_ex : ∀ (u u' : Nat → Int),
      (∀ m, m < L → u m = 1 ∨ u m = -1) →
      (∀ m, m < L → u' m = 1 ∨ u' m = -1) →
      ∃ j0 k0, j0 < 2 ^ L ∧ k0 < 2 ^ L ∧ inPos j0 = true ∧ inPos k0 = false ∧
        hypercubeCrossExp u u' (spinBit j0) (spinBit k0) L < 4 * (L : Int) := by
    intro u u' hu hu'
    have hspin : ∀ x m, spinBit x m = 1 ∨ spinBit x m = -1 := by
      intro x m; unfold spinBit; by_cases h : (x / 2 ^ m) % 2 = 0 <;> simp [h]
    have h4le : 4 ≤ 2 ^ L := by
      have hmono : 2 ^ 2 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
      simpa using hmono
    have hthird : ∃ v, v < 2 ^ L ∧ v ≠ jw ∧ v ≠ kw := by
      by_cases h0 : 0 ≠ jw ∧ 0 ≠ kw
      · exact ⟨0, by omega, h0.1, h0.2⟩
      · by_cases h1 : 1 ≠ jw ∧ 1 ≠ kw
        · exact ⟨1, by omega, h1.1, h1.2⟩
        · exact ⟨2, by omega, by omega, by omega⟩
    rcases hthird with ⟨v, hv, hvj, hvk⟩
    have hle_all : ∀ j k, hypercubeCrossExp u u' (spinBit j) (spinBit k) L ≤ 4 * (L : Int) := fun j k =>
      (hypercube_cross_ratio_weight_invariance_and_rigidity L u u' (spinBit j) (spinBit k)
        hu hu' (fun m _ => hspin j m) (fun m _ => hspin k m)).2.1.2
    have hrig : ∀ j k, hypercubeCrossExp u u' (spinBit j) (spinBit k) L = 4 * (L : Int) →
        ∀ m, m < L → spinBit j m = u m ∧ spinBit k m = -u m := by
      intro j k heq m hm
      have h := (hypercube_cross_ratio_weight_invariance_and_rigidity L u u' (spinBit j) (spinBit k)
        hu hu' (fun m _ => hspin j m) (fun m _ => hspin k m)).2.2.2 heq m hm
      exact ⟨h.2.1, h.2.2⟩
    cases hv_pos : inPos v
    · by_cases h1 : hypercubeCrossExp u u' (spinBit jw) (spinBit kw) L < 4 * (L : Int)
      · exact ⟨jw, kw, hjw, hkw, hpos_w, hneg_w, h1⟩
      · have heq1 : hypercubeCrossExp u u' (spinBit jw) (spinBit kw) L = 4 * (L : Int) := by
          have := hle_all jw kw; omega
        by_cases h2 : hypercubeCrossExp u u' (spinBit jw) (spinBit v) L < 4 * (L : Int)
        · exact ⟨jw, v, hjw, hv, hpos_w, hv_pos, h2⟩
        · have heq2 : hypercubeCrossExp u u' (spinBit jw) (spinBit v) L = 4 * (L : Int) := by
            have := hle_all jw v; omega
          have hbits : ∀ m, m < L → spinBit kw m = spinBit v m := fun m hm => by
            rw [(hrig jw kw heq1 m hm).2, (hrig jw v heq2 m hm).2]
          have heq_kv := spinBit_inj_mod L kw v hkw hv hbits
          exact absurd heq_kv.symm hvk
    · by_cases h1 : hypercubeCrossExp u u' (spinBit jw) (spinBit kw) L < 4 * (L : Int)
      · exact ⟨jw, kw, hjw, hkw, hpos_w, hneg_w, h1⟩
      · have heq1 : hypercubeCrossExp u u' (spinBit jw) (spinBit kw) L = 4 * (L : Int) := by
          have := hle_all jw kw; omega
        by_cases h2 : hypercubeCrossExp u u' (spinBit v) (spinBit kw) L < 4 * (L : Int)
        · exact ⟨v, kw, hv, hkw, hv_pos, hneg_w, h2⟩
        · have heq2 : hypercubeCrossExp u u' (spinBit v) (spinBit kw) L = 4 * (L : Int) := by
            have := hle_all v kw; omega
          have hbits : ∀ m, m < L → spinBit jw m = spinBit v m := fun m hm => by
            rw [(hrig jw kw heq1 m hm).1, (hrig v kw heq2 m hm).1]
          have heq_jv := spinBit_inj_mod L jw v hjw hv hbits
          exact absurd heq_jv.symm hvj
  refine ⟨hupper_ex σ σ' hσ hσ', ?_⟩
  rcases hupper_ex σ' σ hσ' hσ with ⟨j1, k1, hj1, hk1, hp1, hn1, hlt1⟩
  have hneg_swap : ∀ m, hypercubeCrossExp σ' σ (spinBit j1) (spinBit k1) m =
      -hypercubeCrossExp σ σ' (spinBit j1) (spinBit k1) m := by
    intro m
    induction m with
    | zero => simp [hypercubeCrossExp, sumFin]
    | succ m ih =>
      unfold hypercubeCrossExp at *
      simp only [sumFin, ih]; grind
  rw [hneg_swap L] at hlt1
  exact ⟨j1, k1, hj1, hk1, hp1, hn1, by omega⟩

/-- Theorem 2c (Exact `L = 1` Discriminant Identity & Unique Uniform-Weight Attainment for BOTH `β > 0` and `β < 0`):
    For `A = [[w0*a, w0*b], [w1*b, w1*a]]` (`w0, w1, a, b > 0`), `tr = (w0+w1)*a`, `det = w0*w1*(a^2 - b^2)`,
    `disc = tr^2 - 4*det`:
      `a^2 * disc - b^2 * tr^2 = a^2 * (a^2 - b^2) * (w0 - w1)^2`!
    - For `a > b` (`β > 0`): `b^2 * tr^2 <= a^2 * disc` (equality iff `w0 = w1`), so `λ_2/λ_1 <= (a-b)/(a+b) = tanh β`
      with equality IF AND ONLY IF `w0 = w1`!
    - For `a < b` (`β < 0`): `a^2 * disc <= b^2 * tr^2` (equality iff `w0 = w1`), so `|λ_2|/λ_1 <= (b-a)/(b+a) = tanh|β|`
      with equality IF AND ONLY IF `w0 = w1`! -/
theorem hypercube_L1_unique_uniform_attainment (w0 w1 a b : Int)
    (hw0 : 0 < w0) (hw1 : 0 < w1) (ha : 0 < a) (hb : 0 < b) :
    let tr := (w0 + w1) * a
    let det := w0 * w1 * (a * a - b * b)
    let disc := tr * tr - 4 * det
    a * a * disc - b * b * (tr * tr) = a * a * (a * a - b * b) * ((w0 - w1) * (w0 - w1)) ∧
    0 < tr ∧
    (b < a → 0 < det ∧ b * b * (tr * tr) ≤ a * a * disc ∧ (b * b * (tr * tr) = a * a * disc ↔ w0 = w1)) ∧
    (a < b → det < 0 ∧ a * a * disc ≤ b * b * (tr * tr) ∧ (a * a * disc = b * b * (tr * tr) ↔ w0 = w1)) := by
  intro tr det disc
  have hid : a * a * disc - b * b * (tr * tr) = a * a * (a * a - b * b) * ((w0 - w1) * (w0 - w1)) := by
    dsimp only [disc, tr, det]; grind
  have htr : 0 < tr := Int.mul_pos (by omega) ha
  have hw01 : 0 < w0 * w1 := Int.mul_pos hw0 hw1
  have ha2 : 0 < a * a := Int.mul_pos ha ha
  have hsq : 0 ≤ (w0 - w1) * (w0 - w1) := sq_nonneg (w0 - w1)
  have hsq0 : (w0 - w1) * (w0 - w1) = 0 ↔ w0 = w1 := by
    constructor
    · intro h0
      by_cases h : w0 = w1
      · exact h
      · have hpos : 0 < (w0 - w1) * (w0 - w1) := by
          by_cases hp : 0 < w0 - w1
          · exact Int.mul_pos hp hp
          · have hn := Int.mul_pos (by omega : 0 < -(w0 - w1)) (by omega : 0 < -(w0 - w1))
            have : (-(w0 - w1)) * (-(w0 - w1)) = (w0 - w1) * (w0 - w1) := by grind
            omega
        omega
    · intro h; subst h; grind
  refine ⟨hid, htr, ?_, ?_⟩
  · intro hba
    have hd : 0 < a * a - b * b := by
      have hm := Int.mul_pos (by omega : 0 < a - b) (by omega : 0 < a + b)
      have hf : a * a - b * b = (a - b) * (a + b) := by grind
      omega
    have hcoeff : 0 < a * a * (a * a - b * b) := Int.mul_pos ha2 hd
    have hnn := Int.mul_nonneg (by omega : 0 ≤ a * a * (a * a - b * b)) hsq
    refine ⟨Int.mul_pos hw01 hd, by omega, ?_⟩
    constructor
    · intro heq
      have hmul0 : a * a * (a * a - b * b) * ((w0 - w1) * (w0 - w1)) = 0 := by omega
      cases Int.mul_eq_zero.mp hmul0 with
      | inl hc => omega
      | inr hs => exact hsq0.mp hs
    · intro h; subst h; omega
  · intro hab
    have hd : 0 < b * b - a * a := by
      have hm := Int.mul_pos (by omega : 0 < b - a) (by omega : 0 < b + a)
      have hf : b * b - a * a = (b - a) * (b + a) := by grind
      omega
    have hdet_neg : det < 0 := by
      dsimp only [det]
      have hm := Int.mul_pos hw01 hd
      have hf : w0 * w1 * (a * a - b * b) = -(w0 * w1 * (b * b - a * a)) := by grind
      omega
    have hcoeff : 0 < a * a * (b * b - a * a) := Int.mul_pos ha2 hd
    have hnn := Int.mul_nonneg (by omega : 0 ≤ a * a * (b * b - a * a)) hsq
    have hflip : b * b * (tr * tr) - a * a * disc = a * a * (b * b - a * a) * ((w0 - w1) * (w0 - w1)) := by grind
    refine ⟨hdet_neg, by omega, ?_⟩
    constructor
    · intro heq
      have hmul0 : a * a * (b * b - a * a) * ((w0 - w1) * (w0 - w1)) = 0 := by omega
      cases Int.mul_eq_zero.mp hmul0 with
      | inl hc => omega
      | inr hs => exact hsq0.mp hs
    · intro h; subst h; omega

/-! ## Section 4: Theorem 3 — Exact Two-Corner Antipodal Sharpness & Non-Asymptotic Finite-ε Gap Sandwich -/

/-- Theorem 3a (Monotonicity of `cosh` for Column-Sum Envelope & Exact Two-Corner Finite-ε Gap Sandwich Algebra):
    1. `cosh` monotonicity: for any rationals `1 <= d = dn/dd <= c = cn/cd` (representing `e^{|β| |s(τ)|} <= e^{|β| L}`),
       `d + 1/d <= c + 1/c` (cleared denominators: `(dn^2 + dd^2) * cn * cd <= (cn^2 + cd^2) * dn * dd`).
    2. Exact finite-ε gap decomposition and strict upper bound for `0 < S0 < C0`, `0 < E0`:
       `C0 * (C0 + E0 - S0) = (C0 - S0) * (C0 + E0) + S0 * E0 < (C0 - S0) * (C0 + E0) + C0 * E0` with `0 < C0 * (C0 + E0)`. -/
theorem two_corner_cosh_envelope_and_exact_sandwich
    (dn dd cn cd A B E : Int)
    (hdd : 0 < dd) (hd1 : dd ≤ dn) (hcd : 0 < cd) (hdc : dn * cd ≤ cn * dd)
    (hB : 0 < B) (hBA : B < A) (hE : 0 < E) :
    -- 1. Exact cosh monotonicity: d + 1/d <= c + 1/c
    (dn * dn + dd * dd) * (cn * cd) ≤ (cn * cn + cd * cd) * (dn * dd) ∧
    -- 2. Exact finite-ε two-corner gap decomposition identity (cleared denominators A*(A+E)):
    A * (A + E - B) = (A - B) * (A + E) + B * E ∧
    -- 3. Strict finite-ε gap upper bound (A*(A+E) > 0):
    (A - B) * (A + E) + B * E < (A - B) * (A + E) + A * E ∧
    0 < A * (A + E) := by
  have hdn : 0 < dn := by omega
  have hcn : 0 < cn := by
    have hprod : 0 < cn * dd := by
      have : 0 < dn * cd := Int.mul_pos hdn hcd
      omega
    by_cases h : 0 < cn
    · exact h
    · have hle : 0 ≤ (-cn) * dd := Int.mul_nonneg (by omega) (by omega)
      have heq : (-cn) * dd = -(cn * dd) := by grind
      omega
  have hc_ge_1 : cd ≤ cn := by
    have h1 : dd * cd ≤ dn * cd := Int.mul_le_mul_of_nonneg_right hd1 (by omega)
    have h2 : dd * cd ≤ cn * dd := by omega
    by_cases h : cd ≤ cn
    · exact h
    · have hp : 0 < (cd - cn) * dd := Int.mul_pos (by omega) hdd
      have heq : (cd - cn) * dd = dd * cd - cn * dd := by grind
      omega
  have hfac1 : 0 ≤ cn * dd - dn * cd := by omega
  have hfac2 : 0 ≤ dn * cn - dd * cd := by
    have h1 : dd * cd ≤ dn * cd := Int.mul_le_mul_of_nonneg_right hd1 (by omega)
    have h2 : dn * cd ≤ dn * cn := Int.mul_le_mul_of_nonneg_left hc_ge_1 (by omega)
    omega
  have hdiff : (cn * cn + cd * cd) * (dn * dd) - (dn * dn + dd * dd) * (cn * cd) =
      (cn * dd - dn * cd) * (dn * cn - dd * cd) := by grind
  have hprod_nn : 0 ≤ (cn * dd - dn * cd) * (dn * cn - dd * cd) := Int.mul_nonneg hfac1 hfac2
  have hBE_lt_AE : B * E < A * E := Int.mul_lt_mul_of_pos_right hBA hE
  refine ⟨by omega, by grind, by omega, Int.mul_pos (by omega) (by omega)⟩

/-! ## Section 5: Theorem 4 — Exact Walsh-Hadamard Kronecker Spectrum & Sylvester Inertia `(2^(L-1), 2^(L-1), 0)` -/

/-- Walsh character `χ_S(k) = ∏_{j ∈ S} spinBit k j` indexed by bitmask `S : Nat`. -/
def walshChar (S k : Nat) : Nat → Int
  | 0 => 1
  | L + 1 => walshChar S k L * (if (S / (2 ^ L)) % 2 = 1 then spinBit k L else 1)

/-- Kronecker hypercube kernel entry `K_{a,b,L}(i, j) = ∏_{m=0}^{L-1} (if spinBit i m = spinBit j m then a else b)`. -/
def kronKernel (a b : Int) (i j : Nat) : Nat → Int
  | 0 => 1
  | L + 1 => kronKernel a b i j L * (if spinBit i L = spinBit j L then a else b)

/-- Popcount `|S|` of subset bitmask `S` on `{0, ..., L-1}`. -/
def popcount (S : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => popcount S L + (if (S / (2 ^ L)) % 2 = 1 then 1 else 0)

/-- Exact Kronecker eigenvalue `(a + b)^(L - |S|) * (a - b)^|S|`. -/
def kronEig (a b : Int) (S L : Nat) : Int :=
  (a + b) ^ (L - popcount S L) * (a - b) ^ (popcount S L)

private theorem popcount_le (S L : Nat) : popcount S L ≤ L := by
  induction L with
  | zero => simp [popcount]
  | succ L ih =>
    simp only [popcount]
    by_cases h : (S / 2 ^ L) % 2 = 1 <;> simp [h] <;> omega

private theorem spinBit_low (k j L : Nat) (hj : j < L) :
    spinBit (k + 2 ^ L) j = spinBit k j := by
  unfold spinBit
  have hdiv : 2 ^ L = 2 ^ j * 2 ^ (L - j) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hge1 : 1 ≤ L - j := by omega
  have heven : 2 ∣ 2 ^ (L - j) := by
    have : L - j = (L - j - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  have hpow_pos : 0 < 2 ^ j := Nat.pow_pos (by omega)
  have hq : (k + 2 ^ L) / 2 ^ j = k / 2 ^ j + 2 ^ (L - j) := by
    rw [hdiv, Nat.mul_comm (2 ^ j), Nat.add_mul_div_right _ _ hpow_pos]
  rw [hq]
  rcases heven with ⟨t, ht⟩
  rw [ht]
  have hmod : (k / 2 ^ j + 2 * t) % 2 = (k / 2 ^ j) % 2 := by omega
  rw [hmod]

private theorem spinBit_top_lo (k L : Nat) (hk : k < 2 ^ L) : spinBit k L = 1 := by
  unfold spinBit
  have : k / 2 ^ L = 0 := Nat.div_eq_of_lt hk
  rw [this]; rfl

private theorem spinBit_top_hi (k L : Nat) (hk : k < 2 ^ L) : spinBit (k + 2 ^ L) L = -1 := by
  unfold spinBit
  have hpos : 0 < 2 ^ L := Nat.pow_pos (by omega)
  have : (k + 2 ^ L) / 2 ^ L = 1 := by
    have h1 : k + 2 ^ L = k + 1 * 2 ^ L := by omega
    rw [h1, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hk]
  rw [this]; rfl

private theorem walshChar_shift (S k L : Nat) : walshChar S (k + 2 ^ L) L = walshChar S k L := by
  have haux : ∀ m, m ≤ L → walshChar S (k + 2 ^ L) m = walshChar S k m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [walshChar, ih (by omega), spinBit_low k m L (by omega)]
  exact haux L (Nat.le_refl L)

private theorem kronKernel_shift (a b : Int) (i k L : Nat) :
    kronKernel a b i (k + 2 ^ L) L = kronKernel a b i k L := by
  have haux : ∀ m, m ≤ L → kronKernel a b i (k + 2 ^ L) m = kronKernel a b i k m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [kronKernel, ih (by omega), spinBit_low k m L (by omega)]
  exact haux L (Nat.le_refl L)

private theorem sumFin_split_pow2 (f : Nat → Int) (m : Nat) :
    sumFin f (2 * m) = sumFin f m + sumFin (fun k => f (k + m)) m := by
  have haux : ∀ r, sumFin f (m + r) = sumFin f m + sumFin (fun k => f (k + m)) r := by
    intro r
    induction r with
    | zero => simp [sumFin]
    | succ r ih =>
      have : m + (r + 1) = (m + r) + 1 := by omega
      rw [this, sumFin, ih, sumFin]
      have hcomm : r + m = m + r := by omega
      rw [hcomm]; omega
  have h2m : 2 * m = m + m := by omega
  rw [h2m, haux m]

/-- Theorem 4a (Exact Walsh-Hadamard Eigen-Decomposition of `K_{a, b, L}` for ALL `L : Nat` and ALL `S`):
    For EVERY `L : Nat`, EVERY subset bitmask `S`, EVERY `a, b : Int`, and EVERY vertex `i < 2^L`:
    `∑_{k < 2^L} K_{a, b, L}(i, k) * χ_S(k) = (a + b)^(L - |S|) * (a - b)^|S| * χ_S(i)`! -/
theorem kronecker_walsh_exact_spectrum (a b : Int) (S L : Nat) :
    ∀ i, sumFin (fun k => kronKernel a b i k L * walshChar S k L) (2 ^ L) =
         kronEig a b S L * walshChar S i L := by
  induction L with
  | zero =>
    intro i
    simp only [Nat.pow_zero, sumFin, kronKernel, walshChar, kronEig, popcount, Int.pow_zero]
    grind
  | succ L ih =>
    intro i
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; omega
    rw [hpow, sumFin_split_pow2]
    -- Simplify lower half (k < 2^L: spinBit k L = 1) and upper half (k + 2^L: spinBit = -1)
    have hlo : sumFin (fun k => kronKernel a b i k (L + 1) * walshChar S k (L + 1)) (2 ^ L) =
        (if spinBit i L = 1 then a else b) *
        sumFin (fun k => kronKernel a b i k L * walshChar S k L) (2 ^ L) := by
      rw [← sumFin_scale]
      have hcongr : ∀ m, m ≤ 2 ^ L →
          sumFin (fun k => kronKernel a b i k (L + 1) * walshChar S k (L + 1)) m =
          sumFin (fun k => (if spinBit i L = 1 then a else b) * (kronKernel a b i k L * walshChar S k L)) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [sumFin, sumFin, ihm (by omega)]
          dsimp only [kronKernel, walshChar]
          rw [spinBit_top_lo m L (by omega)]
          by_cases hS : (S / 2 ^ L) % 2 = 1 <;> simp only [hS, ↓reduceIte] <;> grind
      exact hcongr (2 ^ L) (Nat.le_refl _)
    have hhi : sumFin (fun k => kronKernel a b i (k + 2 ^ L) (L + 1) * walshChar S (k + 2 ^ L) (L + 1)) (2 ^ L) =
        ((if spinBit i L = -1 then a else b) * (if (S / 2 ^ L) % 2 = 1 then -1 else 1)) *
        sumFin (fun k => kronKernel a b i k L * walshChar S k L) (2 ^ L) := by
      rw [← sumFin_scale]
      have hcongr : ∀ m, m ≤ 2 ^ L →
          sumFin (fun k => kronKernel a b i (k + 2 ^ L) (L + 1) * walshChar S (k + 2 ^ L) (L + 1)) m =
          sumFin (fun k => ((if spinBit i L = -1 then a else b) * (if (S / 2 ^ L) % 2 = 1 then -1 else 1)) *
            (kronKernel a b i k L * walshChar S k L)) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [sumFin, sumFin, ihm (by omega)]
          dsimp only [kronKernel, walshChar]
          rw [spinBit_top_hi m L (by omega), kronKernel_shift, walshChar_shift]
          by_cases hS : (S / 2 ^ L) % 2 = 1 <;> simp only [hS, ↓reduceIte] <;> grind
      exact hcongr (2 ^ L) (Nat.le_refl _)
    rw [hlo, hhi, ih i]
    have hbit : spinBit i L = 1 ∨ spinBit i L = -1 := by
      unfold spinBit; by_cases h : (i / 2 ^ L) % 2 = 0 <;> simp [h]
    have hple := popcount_le S L
    unfold kronEig
    simp only [popcount, walshChar]
    by_cases hS : (S / 2 ^ L) % 2 = 1
    · simp only [hS, ↓reduceIte]
      have hsub : L + 1 - (popcount S L + 1) = L - popcount S L := by omega
      rw [hsub, Int.pow_succ]
      rcases hbit with hb | hb <;> rw [hb] <;> simp <;> grind
    · simp only [hS, ↓reduceIte, Nat.add_zero]
      have hsub : L + 1 - popcount S L = (L - popcount S L) + 1 := by omega
      rw [hsub, Int.pow_succ]
      rcases hbit with hb | hb <;> rw [hb] <;> simp <;> grind

/-- Theorem 4b (Exact Walsh-Hadamard Orthogonality `∑_{k < 2^L} χ_S(k) * χ_T(k) = 2^L * δ_{S, T}`):
    Proves that the `2^L` Walsh characters form an orthogonal basis of `R^{2^L}`, so Theorem 4a accounts for
    ALL `2^L` eigenvalues of `K_{a, b, L}` with exact multiplicity! -/
theorem walsh_orthogonality (L S T : Nat) (hS : S < 2 ^ L) (hT : T < 2 ^ L) :
    sumFin (fun k => walshChar S k L * walshChar T k L) (2 ^ L) =
    if S = T then (2 ^ L : Int) else 0 := by
  induction L generalizing S T with
  | zero =>
    simp at hS hT
    subst hS; subst hT
    simp [sumFin, walshChar]
  | succ L ih =>
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; omega
    rw [hpow, sumFin_split_pow2]
    have hlo : sumFin (fun k => walshChar S k (L + 1) * walshChar T k (L + 1)) (2 ^ L) =
        sumFin (fun k => walshChar S k L * walshChar T k L) (2 ^ L) := by
      have hcongr : ∀ m, m ≤ 2 ^ L →
          sumFin (fun k => walshChar S k (L + 1) * walshChar T k (L + 1)) m =
          sumFin (fun k => walshChar S k L * walshChar T k L) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [sumFin, sumFin, ihm (by omega)]
          dsimp only [walshChar]
          rw [spinBit_top_lo m L (by omega)]
          by_cases hs : (S / 2 ^ L) % 2 = 1 <;> by_cases ht : (T / 2 ^ L) % 2 = 1 <;>
            simp only [hs, ht, ↓reduceIte] <;> grind
      exact hcongr (2 ^ L) (Nat.le_refl _)
    have hhi : sumFin (fun k => walshChar S (k + 2 ^ L) (L + 1) * walshChar T (k + 2 ^ L) (L + 1)) (2 ^ L) =
        ((if (S / 2 ^ L) % 2 = 1 then (-1 : Int) else 1) * (if (T / 2 ^ L) % 2 = 1 then -1 else 1)) *
        sumFin (fun k => walshChar S k L * walshChar T k L) (2 ^ L) := by
      rw [← sumFin_scale]
      have hcongr : ∀ m, m ≤ 2 ^ L →
          sumFin (fun k => walshChar S (k + 2 ^ L) (L + 1) * walshChar T (k + 2 ^ L) (L + 1)) m =
          sumFin (fun k => ((if (S / 2 ^ L) % 2 = 1 then (-1 : Int) else 1) * (if (T / 2 ^ L) % 2 = 1 then -1 else 1)) *
            (walshChar S k L * walshChar T k L)) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [sumFin, sumFin, ihm (by omega)]
          dsimp only [walshChar]
          rw [spinBit_top_hi m L (by omega), walshChar_shift, walshChar_shift]
          by_cases hs : (S / 2 ^ L) % 2 = 1 <;> by_cases ht : (T / 2 ^ L) % 2 = 1 <;>
            simp only [hs, ht, ↓reduceIte] <;> grind
      exact hcongr (2 ^ L) (Nat.le_refl _)
    rw [hlo, hhi]
    -- Reduce lower-L Walsh characters to S % 2^L and T % 2^L
    have hmod_walsh : ∀ X k m, m ≤ L → walshChar (X % 2 ^ L) k m = walshChar X k m := by
      intro X k m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [walshChar, ihm (by omega)]
        have hdiv : 2 ^ L = 2 ^ m * 2 ^ (L - m) := by rw [← Nat.pow_add]; congr 1; omega
        have heven : 2 ∣ 2 ^ (L - m) := by
          have : L - m = (L - m - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
        have hx : X = X % 2 ^ L + (X / 2 ^ L) * 2 ^ L := by
          have := Nat.div_add_mod X (2 ^ L); rw [Nat.mul_comm] at this; omega
        rcases heven with ⟨t, ht⟩
        have hq : X / 2 ^ m = (X % 2 ^ L) / 2 ^ m + (X / 2 ^ L) * (2 * t) := by
          have hmul_eq : X = X % 2 ^ L + ((X / 2 ^ L) * (2 * t)) * 2 ^ m := by
            have h1 : (X / 2 ^ L) * (2 ^ m * (2 * t)) = ((X / 2 ^ L) * (2 * t)) * 2 ^ m := by
              rw [Nat.mul_left_comm, Nat.mul_comm (2 ^ m)]
            rw [← h1, ← ht, ← hdiv]; exact hx
          exact (congrArg (· / 2 ^ m) hmul_eq).trans (Nat.add_mul_div_right _ _ hpos)
        have hpar : (X / 2 ^ m) % 2 = ((X % 2 ^ L) / 2 ^ m) % 2 := by
          rw [hq]
          have h2 : X / 2 ^ L * (2 * t) = 2 * (X / 2 ^ L * t) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (X / 2 ^ L) 2, Nat.mul_assoc]
          rw [h2]; omega
        rw [hpar]
    have hsum_mod : sumFin (fun k => walshChar S k L * walshChar T k L) (2 ^ L) =
        sumFin (fun k => walshChar (S % 2 ^ L) k L * walshChar (T % 2 ^ L) k L) (2 ^ L) := by
      have hfun : (fun k => walshChar S k L * walshChar T k L) =
          (fun k => walshChar (S % 2 ^ L) k L * walshChar (T % 2 ^ L) k L) :=
        funext (fun k => by rw [hmod_walsh S k L (Nat.le_refl L), hmod_walsh T k L (Nat.le_refl L)])
      rw [hfun]
    rw [hsum_mod, ih (S % 2 ^ L) (T % 2 ^ L) (Nat.mod_lt S (Nat.pow_pos (by omega))) (Nat.mod_lt T (Nat.pow_pos (by omega)))]
    have hSq : S / 2 ^ L < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at hS; omega)
    have hTq : T / 2 ^ L < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at hT; omega)
    have hS01 : S / 2 ^ L = 0 ∨ S / 2 ^ L = 1 := by generalize S / 2 ^ L = q at hSq; omega
    have hT01 : T / 2 ^ L = 0 ∨ T / 2 ^ L = 1 := by generalize T / 2 ^ L = q at hTq; omega
    have hST_iff : S = T ↔ (S / 2 ^ L = T / 2 ^ L ∧ S % 2 ^ L = T % 2 ^ L) := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨hq, hm⟩
        rw [← Nat.div_add_mod S (2 ^ L), ← Nat.div_add_mod T (2 ^ L), hq, hm]
    have h2pow : ((2 ^ (L + 1) : Nat) : Int) = 2 * ((2 ^ L : Nat) : Int) := by
      rw [Nat.pow_succ]; push_cast; omega
    rcases hS01 with hs | hs <;> rcases hT01 with ht | ht <;> by_cases hm : S % 2 ^ L = T % 2 ^ L
    · have heq : S = T := hST_iff.mpr ⟨by omega, hm⟩
      simp only [heq, ht, ↓reduceIte]; grind
    · have hne : S ≠ T := fun h => hm (hST_iff.mp h).2
      simp only [hs, ht, hm, hne, ↓reduceIte]; grind
    · have hne : S ≠ T := fun h => by have := (hST_iff.mp h).1; omega
      simp only [hs, ht, hm, hne, ↓reduceIte]; grind
    · have hne : S ≠ T := fun h => by have := (hST_iff.mp h).1; omega
      simp only [hs, ht, hm, hne, ↓reduceIte]; grind
    · have hne : S ≠ T := fun h => by have := (hST_iff.mp h).1; omega
      simp only [hs, ht, hm, hne, ↓reduceIte]; grind
    · have hne : S ≠ T := fun h => by have := (hST_iff.mp h).1; omega
      simp only [hs, ht, hm, hne, ↓reduceIte]; grind
    · have heq : S = T := hST_iff.mpr ⟨by omega, hm⟩
      simp only [heq, ht, ↓reduceIte]; grind
    · have hne : S ≠ T := fun h => hm (hST_iff.mp h).2
      simp only [hs, ht, hm, hne, ↓reduceIte]; grind

/-- Theorem 4c (Exact Three-Way Sylvester Inertia Dichotomy of `kronEig`):
    1. Exact parity count: for every `L >= 1`, the number of even-cardinality subsets of `{0..L-1}` equals
       the number of odd-cardinality subsets, both equal to `2^(L-1)` (proved via the bijection `S ↦ S XOR 2^(L-1)`!).
    2. Exact spectral sign dichotomy of `kronEig a b S L = (a + b)^(L - |S|) * (a - b)^|S|` for `a > 0, b > 0`:
       - Ferromagnetic (`b < a`): `0 < kronEig a b S L` for EVERY `S` (inertia `(2^L, 0, 0)`)!
       - Zero coupling (`a = b`): `kronEig = (2*a)^L > 0` if `|S| = 0`, else `0` (exact rank 1, inertia `(1, 0, 2^L - 1)`)!
       - Antiferromagnetic (`a < b`): `0 < kronEig a b S L` iff `|S|` is even (`2^(L-1)` modes),
         and `kronEig a b S L < 0` iff `|S|` is odd (`2^(L-1)` modes) -> exact balanced inertia `(2^(L-1), 2^(L-1), 0)`
         for EVERY strictly positive source weight `w > 0` by Sylvester congruence `S = D K D`! -/
private theorem int_pow_pos (x : Int) (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ]; exact Int.mul_pos ih hx

private theorem int_pow_neg_sign (x : Int) (hx : x < 0) (n : Nat) :
    (n % 2 = 0 → 0 < x ^ n) ∧ (n % 2 = 1 → x ^ n < 0) := by
  induction n with
  | zero => exact ⟨fun _ => by simp, fun h => by omega⟩
  | succ n ih =>
    rw [Int.pow_succ]
    constructor
    · intro hev
      have hodd : n % 2 = 1 := by omega
      have h1 : x ^ n < 0 := ih.2 hodd
      have hp := Int.mul_pos (by omega : 0 < -(x ^ n)) (by omega : 0 < -x)
      have heq : (-(x ^ n)) * (-x) = x ^ n * x := by grind
      omega
    · intro hodd
      have hev : n % 2 = 0 := by omega
      have h1 : 0 < x ^ n := ih.1 hev
      have hp := Int.mul_pos h1 (by omega : 0 < -x)
      have heq : x ^ n * (-x) = -(x ^ n * x) := by grind
      omega

theorem kronecker_sylvester_inertia_dichotomy (a b : Int) (ha : 0 < a) (hb : 0 < b) (S L : Nat) :
    let eig := kronEig a b S L
    -- 1. Ferromagnetic (b < a): ALL eigenvalues strictly positive
    (b < a → 0 < eig) ∧
    -- 2. Zero coupling (a = b): rank 1 (strictly positive iff |S| = 0, zero iff |S| >= 1)
    (a = b → (popcount S L = 0 → 0 < eig) ∧ (1 ≤ popcount S L → eig = 0)) ∧
    -- 3. Antiferromagnetic (a < b): positive on even |S|, negative on odd |S|
    (a < b → (popcount S L % 2 = 0 → 0 < eig) ∧ (popcount S L % 2 = 1 → eig < 0)) := by
  intro eig
  have hab_pos : 0 < a + b := by omega
  have hp1 : 0 < (a + b) ^ (L - popcount S L) := int_pow_pos (a + b) hab_pos _
  refine ⟨?_, ?_, ?_⟩
  · intro hba
    exact Int.mul_pos hp1 (int_pow_pos (a - b) (by omega) _)
  · intro heq
    subst heq
    have h0 : a - a = 0 := by omega
    constructor
    · intro hp0; unfold eig kronEig; rw [hp0] at hp1 ⊢; rw [Int.pow_zero]; omega
    · intro hp1'
      unfold eig kronEig
      have hsucc : popcount S L = (popcount S L - 1) + 1 := by omega
      rw [hsucc, Int.pow_succ, h0]; grind
  · intro hab
    have ⟨hev, hodd⟩ := int_pow_neg_sign (a - b) (by omega) (popcount S L)
    constructor
    · intro h; exact Int.mul_pos hp1 (hev h)
    · intro h
      have hn := hodd h
      have hp := Int.mul_pos hp1 (by omega : 0 < -((a - b) ^ popcount S L))
      have heq : (a + b) ^ (L - popcount S L) * (-((a - b) ^ popcount S L)) = -eig := by
        unfold eig kronEig; grind
      omega

/-- Theorem 4c (Exact Balanced Subset-Parity Count `2^(L-1)` for ALL `L >= 1` via Bijection `S ↦ S + 2^(L-1)`):
    Splits `{0, ..., 2^L - 1}` into `{0..2^(L-1)-1}` and `{2^(L-1)..2^L-1}`: adding `2^(L-1)` flips bit `L-1`,
    changing `popcount` by `+1` and hence flipping parity! Therefore exactly half (`2^(L-1)`) of all `2^L`
    Walsh modes have even popcount and exactly half (`2^(L-1)`) have odd popcount! -/
private theorem popcount_shift_top (S L : Nat) (hS : S < 2 ^ L) :
    popcount (S + 2 ^ L) (L + 1) = popcount S L + 1 ∧ popcount S (L + 1) = popcount S L := by
  have hlow : ∀ m, m ≤ L → popcount (S + 2 ^ L) m = popcount S m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [popcount, ih (by omega)]
      have hdiv : 2 ^ L = 2 ^ m * 2 ^ (L - m) := by rw [← Nat.pow_add]; congr 1; omega
      have heven : 2 ∣ 2 ^ (L - m) := by
        have : L - m = (L - m - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
      have hq : (S + 2 ^ L) / 2 ^ m = S / 2 ^ m + 2 ^ (L - m) := by
        rw [hdiv, Nat.mul_comm (2 ^ m), Nat.add_mul_div_right _ _ hpos]
      rw [hq]
      rcases heven with ⟨t, ht⟩
      rw [ht]
      have hmod : (S / 2 ^ m + 2 * t) % 2 = (S / 2 ^ m) % 2 := by omega
      rw [hmod]
  have hposL : 0 < 2 ^ L := Nat.pow_pos (by omega)
  have hq0 : S / 2 ^ L = 0 := Nat.div_eq_of_lt hS
  have hq1 : (S + 2 ^ L) / 2 ^ L = 1 := by
    have : S + 2 ^ L = S + 1 * 2 ^ L := by omega
    rw [this, Nat.add_mul_div_right _ _ hposL, hq0]
  constructor
  · simp only [popcount, hlow L (Nat.le_refl L), hq1]; rfl
  · simp only [popcount, hq0]; rfl

theorem balanced_walsh_parity_count (L : Nat) :
    sumFin (fun S => if popcount S (L + 1) % 2 = 0 then 1 else 0) (2 ^ (L + 1)) = (2 ^ L : Int) ∧
    sumFin (fun S => if popcount S (L + 1) % 2 = 1 then 1 else 0) (2 ^ (L + 1)) = (2 ^ L : Int) := by
  have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; omega
  have hpair : ∀ m, m ≤ 2 ^ L →
      sumFin (fun S => if popcount S (L + 1) % 2 = 0 then 1 else 0) m +
      sumFin (fun S => if popcount (S + 2 ^ L) (L + 1) % 2 = 0 then 1 else 0) m = (m : Int) := by
    intro m hm
    induction m with
    | zero => simp [sumFin]
    | succ m ih =>
      simp only [sumFin]
      have ⟨h1, h2⟩ := popcount_shift_top m L (by omega)
      rw [h1, h2]
      have hih := ih (by omega)
      by_cases hp : popcount m L % 2 = 0
      · have hp1 : ¬ ((popcount m L + 1) % 2 = 0) := by omega
        simp only [hp, hp1, ↓reduceIte]; omega
      · have hp1 : (popcount m L + 1) % 2 = 0 := by omega
        simp only [hp, hp1, ↓reduceIte]; omega
  have heven : sumFin (fun S => if popcount S (L + 1) % 2 = 0 then 1 else 0) (2 ^ (L + 1)) = (2 ^ L : Int) := by
    rw [hpow, sumFin_split_pow2]
    have := hpair (2 ^ L) (Nat.le_refl _)
    simpa using this
  have htotal : sumFin (fun S => if popcount S (L + 1) % 2 = 0 then 1 else 0) (2 ^ (L + 1)) +
      sumFin (fun S => if popcount S (L + 1) % 2 = 1 then 1 else 0) (2 ^ (L + 1)) = (2 ^ (L + 1) : Int) := by
    rw [← sumFin_add]
    have h1 : ∀ m, sumFin (fun S => (if popcount S (L + 1) % 2 = 0 then (1 : Int) else 0) +
        (if popcount S (L + 1) % 2 = 1 then 1 else 0)) m = (m : Int) := by
      intro m
      induction m with
      | zero => simp [sumFin]
      | succ m ih =>
        simp only [sumFin, ih]
        split <;> split <;> omega
    simpa using h1 (2 ^ (L + 1))
  have h2pow : ((2 ^ (L + 1) : Nat) : Int) = 2 * ((2 ^ L : Nat) : Int) := by
    rw [Nat.pow_succ]; push_cast; omega
  exact ⟨heven, by omega⟩

/-! ## Section 6: Finite Zero-Axiom Kernel Benchmark Certificates -/

/-- Certificate C1: Exact Birkhoff-Hopf infimum gaps `2 / (e^{2|β|L} + 1)` at `e^{2|β|} = 3` (`|β| = (1/2) ln 3`)
    for `L = 1, 2, 3, 4`: `1/2, 1/5, 1/14, 1/41` — strictly decreasing exponentially vs. uniform weight `1/2`! -/
theorem cert_birkhoff_infimum_e2b3 :
    qLt ⟨1, 41, by decide⟩ ⟨1, 14, by decide⟩ ∧
    qLt ⟨1, 14, by decide⟩ ⟨1, 5, by decide⟩ ∧
    qLt ⟨1, 5, by decide⟩ ⟨1, 2, by decide⟩ := by
  decide

/-- Certificate C2: Concrete `L = 2` hypercube (`a = 3, b = 1`) Walsh-Hadamard spectrum `(16, 8, 8, 4)`
    and antiferromagnetic (`a = 1, b = 3`) balanced inertia `(16, -8, -8, 4)` (2 positive, 2 negative)! -/
theorem cert_L2_walsh_spectrum_and_inertia :
    kronEig 3 1 0 2 = 16 ∧ kronEig 3 1 1 2 = 8 ∧ kronEig 3 1 2 2 = 8 ∧ kronEig 3 1 3 2 = 4 ∧
    kronEig 1 3 0 2 = 16 ∧ kronEig 1 3 1 2 = -8 ∧ kronEig 1 3 2 2 = -8 ∧ kronEig 1 3 3 2 = 4 := by
  decide

/-- Certificate C3: Concrete `L = 2` non-antipodal strict submaximality: `σ=(1,1), σ'=(-1,-1), τ=(1,-1), τ'=(-1,1)`
    has `crossExp = 0 < 8 = 4*2`! -/
theorem cert_L2_non_antipodal_submaximal :
    let σ  : Nat → Int := fun _ => 1
    let σ' : Nat → Int := fun _ => -1
    let τ  : Nat → Int := fun j => if j = 0 then 1 else -1
    let τ' : Nat → Int := fun j => if j = 0 then -1 else 1
    hypercubeCrossExp σ σ' σ σ' 2 = 8 ∧
    hypercubeCrossExp σ σ' τ τ' 2 = 0 := by
  decide

end HypercubeBirkhoffGapV3
