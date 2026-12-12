/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1DA6JQKJGW8HJRK4/
  Paper: The sharp Hardy constant for fractional powers of the discrete Laplacian with the pure power weight: coincidence with Herbst's constant for every exponent
  Source: papers/2026/12/1D/ARR-2026-1DA6JQKJGW8HJRK4/src/lean/FracHardy.lean (2026-12-12)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM-275 — Pure-`Init` Lean 4.36.0 certificate (no Mathlib, no Std imports).

  Formalised (exact, over `Nat`):
  (1) `weierstrass`  : the scaled Weierstrass product inequality
        ∏ dᵢ ≤ ∏ (dᵢ - xᵢ) + Σᵢ xᵢ ∏_{j≠i} dⱼ    (0 ≤ xᵢ ≤ dᵢ),
      i.e. ∏(1-aᵢ) ≥ 1 - Σ aᵢ for aᵢ = xᵢ/dᵢ ∈ [0,1]  (used in Lemma 2 of the paper:
      1 - R_σ(x) ≤ σ(1-4σ²)/(12x²)).
  (2) `tail_ratio_le` : the YM-265 binomial-tail ratio rule
        (Ebar + j)/(j+1) ≤ max(1, (Ebar+J+1)/(J+2))  for all j ≥ J+1,
      in cross-multiplied form with Ebar = e/q.
  (3) `thmA_final_chain` : the last (polynomial) step of Theorem A,
        (q²-4p²)·22·4·(qn+p)·(n+1) ≤ 7·48·n²·(4qn+q+2p)·q²   (σ = p/q, 2p < q, n ≥ 1),
      i.e. (1-4σ²)·(22/7)·(n+σ)(n+1) ≤ 48 n² (n+t), t = (1+2σ)/4, with π < 22/7.
-/

namespace YM275

/-! ### (1) Weierstrass product inequality -/

/-- product of the denominators `dᵢ` -/
def dprod : List (Nat × Nat) → Nat
  | [] => 1
  | (_, d) :: l => d * dprod l

/-- product of `dᵢ - xᵢ` -/
def pprod : List (Nat × Nat) → Nat
  | [] => 1
  | (x, d) :: l => (d - x) * pprod l

/-- `Σᵢ xᵢ ∏_{j ≠ i} dⱼ`, written recursively -/
def sterm : List (Nat × Nat) → Nat
  | [] => 0
  | (x, d) :: l => x * dprod l + d * sterm l

/-- all pairs satisfy `xᵢ ≤ dᵢ` -/
def Admissible : List (Nat × Nat) → Prop
  | [] => True
  | (x, d) :: l => x ≤ d ∧ Admissible l

theorem weierstrass : ∀ (l : List (Nat × Nat)), Admissible l → dprod l ≤ pprod l + sterm l
  | [], _ => by simp [dprod, pprod, sterm]
  | (x, d) :: l, h => by
    have hxd : x ≤ d := h.1
    have ih : dprod l ≤ pprod l + sterm l := weierstrass l h.2
    have e1 : d * dprod l = (d - x) * dprod l + x * dprod l := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hxd]
    have e2 : (d - x) * dprod l ≤ (d - x) * pprod l + (d - x) * sterm l := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left (d - x) ih
    have e3 : (d - x) * sterm l ≤ d * sterm l := Nat.mul_le_mul_right (sterm l) (Nat.sub_le d x)
    show d * dprod l ≤ (d - x) * pprod l + (x * dprod l + d * sterm l)
    omega

/-- sanity instance: a₁ = 1/4, a₂ = 1/9, a₃ = 1/16 (the first terms of Σ 1/k²) -/
example : dprod [(1, 4), (1, 9), (1, 16)] ≤ pprod [(1, 4), (1, 9), (1, 16)] + sterm [(1, 4), (1, 9), (1, 16)] :=
  weierstrass _ ⟨by decide, by decide, by decide, trivial⟩

/-! ### (2) YM-265 binomial-tail ratio rule -/

/-- Case `Ebar ≤ 1` (i.e. `e ≤ q`): `(e/q + j)/(j+1) ≤ 1`. -/
theorem tail_ratio_small (e q j : Nat) (h : e ≤ q) : e + q * j ≤ q * (j + 1) := by
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Case `Ebar ≥ 1` (i.e. `q ≤ e`), `j = J + 1 + i`:
    `(e + q j)(J+2) ≤ (e + q(J+1))(j+1)`, i.e. the ratio bound is monotone decreasing in `j`. -/
theorem tail_ratio_large (e q J i : Nat) (h : q ≤ e) :
    (e + q * (J + 1 + i)) * (J + 2) ≤ (e + q * (J + 1)) * (J + 1 + i + 1) := by
  -- expand both sides; the difference is (e - q) * i ≥ 0
  have hL : (e + q * (J + 1 + i)) * (J + 2)
      = (e + q * (J + 1)) * (J + 2) + q * i * (J + 2) := by
    rw [Nat.mul_add q (J + 1) i, ← Nat.add_assoc, Nat.add_mul]
  have hR : (e + q * (J + 1)) * (J + 1 + i + 1)
      = (e + q * (J + 1)) * (J + 2) + (e + q * (J + 1)) * i := by
    have : J + 1 + i + 1 = (J + 2) + i := by omega
    rw [this, Nat.mul_add]
  rw [hL, hR]
  apply Nat.add_le_add_left
  -- q * i * (J+2) ≤ (e + q*(J+1)) * i
  have h1 : q * i * (J + 2) = q * (J + 1) * i + q * i := by
    rw [show J + 2 = (J + 1) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.mul_right_comm]
  have h2 : (e + q * (J + 1)) * i = e * i + q * (J + 1) * i := by
    rw [Nat.add_mul]
  rw [h1, h2]
  have h3 : q * i ≤ e * i := Nat.mul_le_mul_right i h
  omega

/-- Combined rule: for every `j ≥ J+1`,
    `(e + q j) (J+2) ≤ max (q (J+2)) (e + q (J+1)) · (j+1)`,
    i.e. `(Ebar + j)/(j+1) ≤ max(1, (Ebar+J+1)/(J+2))` with `Ebar = e/q`. -/
theorem tail_ratio_le (e q J j : Nat) (hj : J + 1 ≤ j) :
    (e + q * j) * (J + 2) ≤ Nat.max (q * (J + 2)) (e + q * (J + 1)) * (j + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = J + 1 + i := ⟨j - (J + 1), by omega⟩
  by_cases h : e ≤ q
  · have hs := tail_ratio_small e q (J + 1 + i) h
    have hm : q * (J + 2) ≤ Nat.max (q * (J + 2)) (e + q * (J + 1)) := Nat.le_max_left _ _
    calc (e + q * (J + 1 + i)) * (J + 2) ≤ (q * (J + 1 + i + 1)) * (J + 2) :=
          Nat.mul_le_mul_right _ hs
      _ = (q * (J + 2)) * (J + 1 + i + 1) := by
          rw [Nat.mul_assoc, Nat.mul_comm (J + 1 + i + 1) (J + 2), ← Nat.mul_assoc]
      _ ≤ Nat.max (q * (J + 2)) (e + q * (J + 1)) * (J + 1 + i + 1) := Nat.mul_le_mul_right _ hm
  · have hl := tail_ratio_large e q J i (by omega)
    have hm : e + q * (J + 1) ≤ Nat.max (q * (J + 2)) (e + q * (J + 1)) := Nat.le_max_right _ _
    exact Nat.le_trans hl (Nat.mul_le_mul_right _ hm)

/-! ### (3) Final polynomial step of Theorem A -/

theorem thmA_final_chain (p q n : Nat) (hpq : 2 * p < q) (hn : 1 ≤ n) :
    (q * q - 4 * (p * p)) * 22 * 4 * (q * n + p) * (n + 1)
      ≤ 7 * 48 * (n * n) * (4 * q * n + q + 2 * p) * (q * q) := by
  -- (q²-4p²) ≤ q², qn+p ≤ q(n+1), (n+1) ≤ 2n, so LHS ≤ 88·q²·q(n+1)·2n ≤ 88·q³·4n²·... ≤ RHS
  have a1 : q * q - 4 * (p * p) ≤ q * q := Nat.sub_le _ _
  have a2 : q * n + p ≤ q * (2 * n) := by
    have : p ≤ q * n := by
      have : q ≤ q * n := by
        have := Nat.mul_le_mul_left q hn
        rwa [Nat.mul_one] at this
      omega
    rw [Nat.mul_comm q (2 * n), Nat.mul_assoc 2 n q, Nat.mul_comm n q]
    omega
  have a3 : n + 1 ≤ 2 * n := by omega
  -- LHS ≤ q² · 88 · (q·2n) · (2n)
  have s1 : (q * q - 4 * (p * p)) * 22 * 4 * (q * n + p) * (n + 1)
      ≤ (q * q) * 22 * 4 * (q * (2 * n)) * (2 * n) := by
    apply Nat.mul_le_mul
    · apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right 22 a1)
      · exact a2
    · exact a3
  -- RHS ≥ 336 · n² · (4qn) · q²  and  q²·88·(2qn)·(2n) = 352 q³ n² ≤ 1344 q³ n³ ≤ 336·n²·4qn·q²
  have s2 : (q * q) * 22 * 4 * (q * (2 * n)) * (2 * n) ≤ 7 * 48 * (n * n) * (4 * q * n) * (q * q) := by
    -- both sides are monomials: 352·q³n² ≤ 1344·q³n³
    have hL : (q * q) * 22 * 4 * (q * (2 * n)) * (2 * n) = 352 * ((q * q * q) * (n * n)) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] <;> omega
    have hR : 7 * 48 * (n * n) * (4 * q * n) * (q * q) = 1344 * ((q * q * q) * (n * n)) * n := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] <;> omega
    rw [hL, hR]
    have : 352 * ((q * q * q) * (n * n)) ≤ 1344 * ((q * q * q) * (n * n)) :=
      Nat.mul_le_mul_right _ (by decide)
    have h2 : 1344 * ((q * q * q) * (n * n)) ≤ 1344 * ((q * q * q) * (n * n)) * n := by
      have := Nat.mul_le_mul_left (1344 * ((q * q * q) * (n * n))) hn
      rwa [Nat.mul_one] at this
    exact Nat.le_trans this h2
  have s3 : 7 * 48 * (n * n) * (4 * q * n) * (q * q) ≤ 7 * 48 * (n * n) * (4 * q * n + q + 2 * p) * (q * q) := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    omega
  exact Nat.le_trans s1 (Nat.le_trans s2 s3)

/-- concrete instances (σ = 1/4, 1/3, 49/100; n = 1, 2, 10) checked by evaluation -/
example : (4 * 4 - 4 * (1 * 1)) * 22 * 4 * (4 * 1 + 1) * (1 + 1)
    ≤ 7 * 48 * (1 * 1) * (4 * 4 * 1 + 4 + 2 * 1) * (4 * 4) := by decide
example : (3 * 3 - 4 * (1 * 1)) * 22 * 4 * (3 * 2 + 1) * (2 + 1)
    ≤ 7 * 48 * (2 * 2) * (4 * 3 * 2 + 3 + 2 * 1) * (3 * 3) := by decide
example : (100 * 100 - 4 * (49 * 49)) * 22 * 4 * (100 * 10 + 49) * (10 + 1)
    ≤ 7 * 48 * (10 * 10) * (4 * 100 * 10 + 100 + 2 * 49) * (100 * 100) := by decide

end YM275
