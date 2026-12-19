/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1CBE2NEZWP85QBK5/
  Paper: Complete Resolution of Shirokov's Bounded-Energy and Relative-Entropy Conjectures for Continuity of the Von Neumann Entropy
  Source: papers/2026/12/1C/ARR-2026-1CBE2NEZWP85QBK5/src/lean/Basic.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Pure Init-only Lean 4.36.0 mechanization of the algebraic, combinatorial,
  dyadic-amplification, projective-convexity, sublinear-mollification, and
  dyadic-shell witness identities backing the resolution of Shirokov (2012)
  Conjectures 1 and 2 (arXiv:1201.1093).

  Zero external dependencies (Init only), complete kernel-checked proofs,
  compiled with -DwarningAsError=true.
-/

namespace ShirokovEntropy

/-! ### 0. Finite Sum Helpers -/

/-- Number of indices `i < n` with `p i = true`. -/
def countLe (n : Nat) (p : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => countLe k p + (if p k then 1 else 0)

/-- Sum of `f 0 + ... + f (n - 1)`. -/
def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumNat k f + f k

theorem sumNat_succ (n : Nat) (f : Nat → Nat) :
    sumNat (n + 1) f = sumNat n f + f n := rfl

theorem sumNat_scale (c n : Nat) (f : Nat → Nat) :
    sumNat n (fun j => c * f j) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ, ih, Nat.mul_add]

theorem sumNat_congr (n : Nat) (f g : Nat → Nat) (h : ∀ j, j < n → f j = g j) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

/-! ### 1. Pigeonhole Density Lemma (Compactness Contradiction Step) -/

/-- Counting complement identity: indices satisfying `p` plus indices failing `p` equal `n`. -/
theorem countLe_complement (n : Nat) (p : Nat → Bool) :
    countLe n p + countLe n (fun i => !(p i)) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countLe]
    by_cases hpk : p k = true <;> simp [hpk] <;> omega

/-- Markov-type lower bound on the sum over indices where `N * f i > 2 * S`. -/
theorem sumNat_ge_large_count (n N S : Nat) (f : Nat → Nat) :
    N * sumNat n f ≥ (2 * S + 1) * countLe n (fun i => decide (2 * S < N * f i)) := by
  induction n with
  | zero => simp [sumNat, countLe]
  | succ k ih =>
    rw [sumNat_succ, Nat.mul_add]
    simp only [countLe]
    by_cases h : 2 * S < N * f k
    · simp only [h, decide_true, ite_true, Nat.mul_add, Nat.mul_one]
      omega
    · simp [h]
      omega

/-- Pigeonhole density lemma: for any `N`, `S`, and nonnegative weights
`f 0, ..., f (N - 1)` with `sumNat N f ≤ S`, at least `N / 2` indices satisfy
`N * f i ≤ 2 * S` (i.e. `2 * count ≥ N`). -/
theorem not_decide_le_eq_decide_lt (a b : Nat) :
    (!decide (a ≤ b)) = decide (b < a) := by
  cases Nat.lt_or_ge b a with
  | inl hlt =>
    have hnle : ¬ (a ≤ b) := Nat.not_le_of_gt hlt
    rw [decide_eq_false hnle, decide_eq_true hlt]
    rfl
  | inr hle =>
    have hnlt : ¬ (b < a) := Nat.not_lt_of_ge hle
    rw [decide_eq_true hle, decide_eq_false hnlt]
    rfl

theorem pigeonhole_half_small (N S : Nat) (f : Nat → Nat)
    (hsum : sumNat N f ≤ S) :
    N ≤ 2 * countLe N (fun i => decide (N * f i ≤ 2 * S)) := by
  have hmarkov := sumNat_ge_large_count N N S f
  have hbound : N * sumNat N f ≤ N * S := Nat.mul_le_mul_left N hsum
  have hchain : (2 * S + 1) * countLe N (fun i => decide (2 * S < N * f i)) ≤ N * S :=
    Nat.le_trans hmarkov hbound
  have hbad_le : 2 * countLe N (fun i => decide (2 * S < N * f i)) ≤ N := by
    cases S with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul] at hchain
      have h0 : countLe N (fun i => decide (0 < N * f i)) = 0 := Nat.eq_zero_of_le_zero hchain
      rw [h0]
      exact Nat.zero_le N
    | succ s' =>
      cases hcnt : countLe N (fun i => decide (2 * (s' + 1) < N * f i)) with
      | zero => exact Nat.zero_le N
      | succ c' =>
        rw [hcnt] at hchain
        have h1 : (2 * (s' + 1)) * (c' + 1) < (2 * (s' + 1) + 1) * (c' + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.lt_add_of_pos_right (Nat.succ_pos c')
        have h2 : (2 * (s' + 1)) * (c' + 1) < N * (s' + 1) := Nat.lt_of_lt_of_le h1 hchain
        have h3 : (2 * (c' + 1)) * (s' + 1) < N * (s' + 1) := by
          have hassoc : (2 * (s' + 1)) * (c' + 1) = (2 * (c' + 1)) * (s' + 1) := by
            rw [Nat.mul_assoc, Nat.mul_comm (s' + 1), ← Nat.mul_assoc]
          rw [← hassoc]
          exact h2
        cases Nat.lt_or_ge (2 * (c' + 1)) N with
        | inl hlt => exact Nat.le_of_lt hlt
        | inr hge =>
          have hmul : N * (s' + 1) ≤ (2 * (c' + 1)) * (s' + 1) :=
            Nat.mul_le_mul_right (s' + 1) hge
          exact False.elim (Nat.not_lt_of_ge hmul h3)
  have hcompl := countLe_complement N (fun i => decide (N * f i ≤ 2 * S))
  have hcongr : ∀ m (p q : Nat → Bool), (∀ i, p i = q i) → countLe m p = countLe m q := by
    intro m p q hpq
    induction m with
    | zero => rfl
    | succ k ih =>
      unfold countLe
      rw [ih, hpq k]
  have heq : countLe N (fun i => !(decide (N * f i ≤ 2 * S))) =
             countLe N (fun i => decide (2 * S < N * f i)) :=
    hcongr N _ _ (fun i => not_decide_le_eq_decide_lt (N * f i) (2 * S))
  rw [heq] at hcompl
  have h2compl : 2 * countLe N (fun i => decide (N * f i ≤ 2 * S)) +
                 2 * countLe N (fun i => decide (2 * S < N * f i)) = 2 * N := by
    rw [← Nat.mul_add, hcompl]
  have h2N : N + N = 2 * N := by rw [Nat.two_mul]
  have hle : N + 2 * countLe N (fun i => decide (2 * S < N * f i)) ≤
             2 * countLe N (fun i => decide (N * f i ≤ 2 * S)) +
             2 * countLe N (fun i => decide (2 * S < N * f i)) := by
    rw [h2compl, ← h2N]
    exact Nat.add_le_add_left hbad_le N
  exact Nat.le_of_add_le_add_right hle

/-! ### 2. Dyadic Amplifier Trace Bounds (`2 ≤ Tr(Ψ(ρ)) ≤ 4`) -/

/-- Exact dyadic-tail geometric sum in scaled integer form:
for `m ≥ 0`, `∑_{j=0}^{m-1} 2^(m - j) + 2 = 2^(m + 1)`. -/
theorem dyadic_geom_sum_exact (m : Nat) :
    sumNat m (fun j => 2 ^ (m - j)) + 2 = 2 ^ (m + 1) := by
  induction m with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [sumNat_succ]
    have h1 : k + 1 - k = 1 := by omega
    rw [h1, Nat.pow_one]
    have hcongr : sumNat k (fun j => 2 ^ (k + 1 - j)) =
                  sumNat k (fun j => 2 * 2 ^ (k - j)) := by
      apply sumNat_congr
      intro j hj
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
    rw [hcongr, sumNat_scale, Nat.pow_succ]
    omega

/-- Lower bound on the dyadic amplifier trace:
`2 * ∑_{k=0}^{m} q k ≤ ∑_{k=0}^{m} 2^(k+1) * q k`. -/
theorem dyadic_amplifier_trace_lower (m : Nat) (q : Nat → Nat) :
    2 * sumNat (m + 1) q ≤ sumNat (m + 1) (fun k => 2 ^ (k + 1) * q k) := by
  induction m with
  | zero =>
    rw [sumNat_succ, sumNat_succ]
    simp [sumNat]
  | succ k ih =>
    rw [sumNat_succ (k + 1) q, Nat.mul_add, sumNat_succ (k + 1) (fun i => 2 ^ (i + 1) * q i)]
    have hpow : 2 ≤ 2 ^ (k + 1 + 1) := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
      rw [Nat.pow_succ]
      omega
    have hterm : 2 * q (k + 1) ≤ 2 ^ (k + 1 + 1) * q (k + 1) :=
      Nat.mul_le_mul_right (q (k + 1)) hpow
    omega

/-- Upper bound on the dyadic amplifier trace (scaled by common denominator `D`):
if `q 0 ≤ D` and `4^k * q k ≤ D` for all `1 ≤ k ≤ m`, then
`2^m * ∑_{k=0}^{m} 2^(k+1) * q k ≤ (4 * 2^m - 2) * D`. -/
theorem dyadic_amplifier_trace_upper_scaled (m D : Nat) (q : Nat → Nat)
    (h0 : q 0 ≤ D)
    (htail : ∀ k, 1 ≤ k → k ≤ m → 4 ^ k * q k ≤ D) :
    2 ^ m * sumNat (m + 1) (fun k => 2 ^ (k + 1) * q k) ≤
      (4 * 2 ^ m - 2) * D := by
  induction m with
  | zero =>
    rw [sumNat_succ]
    simp [sumNat]
    omega
  | succ k ih =>
    have htail_k : ∀ j, 1 ≤ j → j ≤ k → 4 ^ j * q j ≤ D := fun j hj1 hjk =>
      htail j hj1 (Nat.le_succ_of_le hjk)
    have ihk := ih htail_k
    have hlast : 4 ^ (k + 1) * q (k + 1) ≤ D := htail (k + 1) (by omega) (Nat.le_refl _)
    have hterm : 2 ^ (k + 1) * (2 ^ (k + 1 + 1) * q (k + 1)) = 2 * (4 ^ (k + 1) * q (k + 1)) := by
      have h4 : 4 ^ (k + 1) = 2 ^ (k + 1) * 2 ^ (k + 1) := by
        have : (4 : Nat) = 2 * 2 := rfl
        rw [this, Nat.mul_pow]
      rw [h4, Nat.pow_succ 2 (k + 1)]
      calc
        2 ^ (k + 1) * (2 ^ (k + 1) * 2 * q (k + 1))
            = 2 ^ (k + 1) * (2 * (2 ^ (k + 1) * q (k + 1))) := by
              rw [Nat.mul_comm (2 ^ (k + 1)) 2, Nat.mul_assoc]
        _   = 2 * (2 ^ (k + 1) * (2 ^ (k + 1) * q (k + 1))) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (k + 1)) 2, Nat.mul_assoc]
        _   = 2 * (2 ^ (k + 1) * 2 ^ (k + 1) * q (k + 1)) := by
              rw [← Nat.mul_assoc (2 ^ (k + 1))]
    have hterm_le : 2 ^ (k + 1) * (2 ^ (k + 1 + 1) * q (k + 1)) ≤ 2 * D := by
      rw [hterm]
      exact Nat.mul_le_mul_left 2 hlast
    rw [sumNat_succ (k + 1) (fun j => 2 ^ (j + 1) * q j), Nat.mul_add]
    have hfirst : 2 ^ (k + 1) * sumNat (k + 1) (fun j => 2 ^ (j + 1) * q j) =
                  2 * (2 ^ k * sumNat (k + 1) (fun j => 2 ^ (j + 1) * q j)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [hfirst]
    have h2ih := Nat.mul_le_mul_left 2 ihk
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hcomb : 2 * ((4 * 2 ^ k - 2) * D) + 2 * D = (4 * 2 ^ (k + 1) - 2) * D := by
      rw [hpow_succ]
      have hsub1 : 2 * (4 * 2 ^ k - 2) + 2 = 4 * (2 * 2 ^ k) - 2 := by omega
      calc
        2 * ((4 * 2 ^ k - 2) * D) + 2 * D
            = (2 * (4 * 2 ^ k - 2)) * D + 2 * D := by rw [← Nat.mul_assoc]
        _   = (2 * (4 * 2 ^ k - 2) + 2) * D := by rw [← Nat.add_mul]
        _   = (4 * (2 * 2 ^ k) - 2) * D := by rw [hsub1]
    omega

/-- Unscaled corollary: `∑_{k=0}^{m} 2^(k+1) * q k ≤ 4 * D`. -/
theorem dyadic_amplifier_trace_upper (m D : Nat) (q : Nat → Nat)
    (h0 : q 0 ≤ D)
    (htail : ∀ k, 1 ≤ k → k ≤ m → 4 ^ k * q k ≤ D) :
    sumNat (m + 1) (fun k => 2 ^ (k + 1) * q k) ≤ 4 * D := by
  have h1 := dyadic_amplifier_trace_upper_scaled m D q h0 htail
  have h2 : (4 * 2 ^ m - 2) * D ≤ 2 ^ m * (4 * D) := by
    have : 4 * 2 ^ m - 2 ≤ 4 * 2 ^ m := Nat.sub_le _ _
    have h3 : (4 * 2 ^ m - 2) * D ≤ (4 * 2 ^ m) * D := Nat.mul_le_mul_right D this
    have h4 : (4 * 2 ^ m) * D = 2 ^ m * (4 * D) := by
      rw [Nat.mul_comm 4 (2 ^ m), Nat.mul_assoc]
    omega
  have h3 := Nat.le_trans h1 h2
  have hpos : 0 < 2 ^ m := by
    have := Nat.one_le_pow m 2 (by decide)
    omega
  exact Nat.le_of_mul_le_mul_left h3 hpos

/-! ### 3. Projective Convexity Identity (`B_hat` is Convex) -/

/-- Exact algebraic projective convexity identity: for traces `t1, t2 > 0`,
convex weights `θ, θ' ≥ 0` with `θ + θ' = W`, the lifted weights `a1 = θ * t2`
and `a2 = θ' * t1` satisfy `a1 * t1 + a2 * t2 = W * t1 * t2` and preserve
normalized convex combinations identically. -/
theorem projective_convexity_identity (t1 t2 θ θ' W B1 B2 : Int)
    (hW : θ + θ' = W) :
    let a1 := θ * t2
    let a2 := θ' * t1
    a1 * t1 + a2 * t2 = W * (t1 * t2) ∧
    (a1 * B1 + a2 * B2) * (W * (t1 * t2)) =
      (θ * (B1 * t2) + θ' * (B2 * t1)) * (a1 * t1 + a2 * t2) := by
  dsimp only
  have h1 : θ * t2 * t1 + θ' * t1 * t2 = W * (t1 * t2) := by
    rw [← hW]
    have e1 : θ * t2 * t1 = θ * (t1 * t2) := by rw [Int.mul_assoc, Int.mul_comm t2 t1]
    have e2 : θ' * t1 * t2 = θ' * (t1 * t2) := by rw [Int.mul_assoc]
    rw [e1, e2, ← Int.add_mul]
  refine ⟨h1, ?_⟩
  rw [h1]
  have e3 : θ * t2 * B1 = θ * (B1 * t2) := by rw [Int.mul_assoc, Int.mul_comm t2 B1]
  have e4 : θ' * t1 * B2 = θ' * (B2 * t1) := by rw [Int.mul_assoc, Int.mul_comm t1 B2]
  rw [e3, e4]

/-! ### 4. Sublinear Energy Mollification & Partition Function Dominance -/

/-- Exponent dominance for `h'_j = h_j / m`: if `λ = p / q` satisfies `λ * m ≥ 1`
(i.e. `p * m ≥ q`), then `λ * (h / m) ≥ h / m^2` (cross-multiplied: `p * m * h ≥ q * h`). -/
theorem mollification_exponent_dominance (p q m h : Nat) (hpm : q ≤ p * m) :
    q * h ≤ p * m * h :=
  Nat.mul_le_mul_right h hpm

/-- Uniform tail energy bound for `h'_j = h_j / m`: for `m ≥ M`,
`M * (h / m) ≤ h` (cross-multiplied: `M * h ≤ m * h`). -/
theorem mollification_tail_energy_bound (M m h : Nat) (hm : M ≤ m) :
    M * h ≤ m * h :=
  Nat.mul_le_mul_right h hm

/-- Partition-function dominance on the kernel sector `S_k`:
for all `nk` and `r ≥ 1`, `nk < (nk + 2)^r`, ensuring `rank(S_k) * (nk + 2)^(-r) < 1`. -/
theorem partition_block_dominance (nk r : Nat) (hr : 1 ≤ r) :
    nk < (nk + 2) ^ r := by
  have h1 : nk + 2 ≤ (nk + 2) ^ r := by
    have hbase : 1 ≤ nk + 2 := by omega
    have hpow : (nk + 2) ^ 1 ≤ (nk + 2) ^ r := Nat.pow_le_pow_right hbase hr
    simpa using hpow
  omega

/-! ### 5. Dyadic-Shell Pure-State Witness Exact Rational Identities -/

/-- Exact rational representation of `∑_{m=1}^M 1 / (m * (m + 1))` as `(num, den)`. -/
def shellSumPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | m + 1 =>
    let p := shellSumPair m
    (p.1 * ((m + 1) * (m + 2)) + p.2, p.2 * ((m + 1) * (m + 2)))

theorem dyadic_shell_telescoping (M : Nat) :
    (shellSumPair M).1 * (M + 1) = M * (shellSumPair M).2 ∧ 0 < (shellSumPair M).2 := by
  induction M with
  | zero =>
    simp [shellSumPair]
  | succ m ih =>
    simp only [shellSumPair]
    rcases ih with ⟨heq, hpos⟩
    have hm2 : m + 1 + 1 = m + 2 := rfl
    rw [hm2]
    constructor
    · have step1 : (shellSumPair m).1 * ((m + 1) * (m + 2)) =
                   ((shellSumPair m).1 * (m + 1)) * (m + 2) := by
        rw [Nat.mul_assoc]
      rw [step1, heq]
      have hsq : m * (m + 2) + 1 = (m + 1) * (m + 1) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      calc
        (m * (shellSumPair m).2 * (m + 2) + (shellSumPair m).2) * (m + 2)
            = (m * (m + 2) * (shellSumPair m).2 + 1 * (shellSumPair m).2) * (m + 2) := by
              rw [Nat.one_mul, Nat.mul_assoc m (shellSumPair m).2 (m + 2),
                  Nat.mul_comm (shellSumPair m).2 (m + 2), ← Nat.mul_assoc]
        _   = ((m * (m + 2) + 1) * (shellSumPair m).2) * (m + 2) := by rw [← Nat.add_mul]
        _   = ((m + 1) * (m + 1) * (shellSumPair m).2) * (m + 2) := by rw [hsq]
        _   = (m + 1) * ((shellSumPair m).2 * ((m + 1) * (m + 2))) := by
              calc
                (m + 1) * (m + 1) * (shellSumPair m).2 * (m + 2)
                    = (m + 1) * ((m + 1) * (shellSumPair m).2 * (m + 2)) := by
                      rw [Nat.mul_assoc (m + 1) (m + 1), Nat.mul_assoc (m + 1)]
                _   = (m + 1) * ((shellSumPair m).2 * (m + 1) * (m + 2)) := by
                      rw [Nat.mul_comm (m + 1) (shellSumPair m).2]
                _   = (m + 1) * ((shellSumPair m).2 * ((m + 1) * (m + 2))) := by
                      rw [Nat.mul_assoc (shellSumPair m).2 (m + 1) (m + 2)]
    · exact Nat.mul_pos hpos (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos (m + 1)))

/-- Exact threshold bound for block cutoffs `M_k = 16^k - 1`:
for all `k ≥ 1`, `4 * k ≤ 4^k` (hence `4 * k * ln(2) < 4^k`, so `η(P_{n_k}^⊥ ρ P_{n_k}^⊥) < 4^{-k}`). -/
theorem dyadic_shell_tail_threshold (k : Nat) (hk : 1 ≤ k) :
    4 * k ≤ 4 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have hm : 1 ≤ r + 1 := by omega
      have ihm := ih hm
      rw [Nat.pow_succ]
      omega

/-- Exact unrotated divergence growth: for all `m ≥ 5`, `m * (m + 1) ≤ 2^m`. -/
theorem dyadic_shell_divergence_growth (m : Nat) (hm : 5 ≤ m) :
    m * (m + 1) ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 4
    · subst hk; decide
    · have hk5 : 5 ≤ k := by omega
      have ihk := ih hk5
      have hk2 : k + 1 + 1 = k + 2 := rfl
      rw [hk2, Nat.pow_succ]
      have hquad : (k + 1) * (k + 2) ≤ 2 * (k * (k + 1)) := by
        have h2k : k + 2 ≤ 2 * k := by omega
        calc
          (k + 1) * (k + 2) ≤ (k + 1) * (2 * k) := Nat.mul_le_mul_left (k + 1) h2k
          _                 = 2 * (k * (k + 1)) := by
            rw [Nat.mul_comm (k + 1) (2 * k), Nat.mul_assoc]
      omega

/-- Exact closed form for the dyadic-shell witness amplifier trace partial sums:
`∑_{k=1}^{K} 2^k * (15 / 16^k) = 15/7 - 15 / (56 * 8^(K-1))`,
in exact integer form: `7 * ∑_{j=0}^{K-1} 15 * 8^(K - 1 - j) + 15 = 120 * 8^(K-1)`. -/
theorem dyadic_shell_amplifier_trace_exact (K : Nat) (hK : 1 ≤ K) :
    7 * sumNat K (fun j => 15 * 8 ^ (K - 1 - j)) + 15 = 120 * 8 ^ (K - 1) := by
  induction K with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have hr : 1 ≤ r + 1 := by omega
      have ihr := ih hr
      have hsub1 : r + 1 + 1 - 1 = r + 1 := by omega
      have hsub0 : r + 1 - 1 = r := by omega
      rw [hsub1]
      rw [hsub0] at ihr
      rw [sumNat_succ (r + 1) (fun j => 15 * 8 ^ (r + 1 - j))]
      have hself : r + 1 - (r + 1) = 0 := Nat.sub_self (r + 1)
      rw [hself, Nat.pow_zero, Nat.mul_one]
      have hcongr : sumNat (r + 1) (fun j => 15 * 8 ^ (r + 1 - j)) =
                    sumNat (r + 1) (fun j => 8 * (15 * 8 ^ (r - j))) := by
        apply sumNat_congr
        intro j hj
        have hs : r + 1 - j = (r - j) + 1 := by omega
        rw [hs, Nat.pow_succ, Nat.mul_comm (8 ^ (r - j)) 8, ← Nat.mul_assoc, Nat.mul_comm 15 8, Nat.mul_assoc]
      rw [hcongr, sumNat_scale, Nat.pow_succ]
      omega

/-- Exact normalization of the minimax Gibbs weights `γ_{*,k} = 7 / 8^k`:
`∑_{j=0}^{K-1} 7 * 8^(K - 1 - j) + 1 = 8^K`. -/
theorem dyadic_shell_gamma_norm_exact (K : Nat) :
    sumNat K (fun j => 7 * 8 ^ (K - 1 - j)) + 1 = 8 ^ K := by
  induction K with
  | zero => simp [sumNat]
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have hsub1 : r + 1 + 1 - 1 = r + 1 := by omega
      have hsub0 : r + 1 - 1 = r := by omega
      rw [hsub1]
      rw [hsub0] at ih
      rw [sumNat_succ (r + 1) (fun j => 7 * 8 ^ (r + 1 - j))]
      have hself : r + 1 - (r + 1) = 0 := Nat.sub_self (r + 1)
      rw [hself, Nat.pow_zero, Nat.mul_one]
      have hcongr : sumNat (r + 1) (fun j => 7 * 8 ^ (r + 1 - j)) =
                    sumNat (r + 1) (fun j => 8 * (7 * 8 ^ (r - j))) := by
        apply sumNat_congr
        intro j hj
        have hs : r + 1 - j = (r - j) + 1 := by omega
        rw [hs, Nat.pow_succ, Nat.mul_comm (8 ^ (r - j)) 8, ← Nat.mul_assoc, Nat.mul_comm 7 8, Nat.mul_assoc]
      rw [hcongr, sumNat_scale, Nat.pow_succ]
      omega

/-- Exact first-moment identity for the minimax Gibbs energy
`∑_{k=1}^K 7*k / 8^k = 8/7 - (7*K+8)/(7*8^K)`, in integer form:
`7 * ∑_{j=0}^{K-1} 7 * (j + 1) * 8^(K - 1 - j) + (7 * K + 8) = 8 * 8^K`. -/
theorem dyadic_shell_gamma_weighted_exact (K : Nat) :
    7 * sumNat K (fun j => 7 * (j + 1) * 8 ^ (K - 1 - j)) + (7 * K + 8) = 8 * 8 ^ K := by
  induction K with
  | zero => simp [sumNat]
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have hsub1 : r + 1 + 1 - 1 = r + 1 := by omega
      have hsub0 : r + 1 - 1 = r := by omega
      rw [hsub1]
      rw [hsub0] at ih
      rw [sumNat_succ (r + 1) (fun j => 7 * (j + 1) * 8 ^ (r + 1 - j))]
      have hself : r + 1 - (r + 1) = 0 := Nat.sub_self (r + 1)
      rw [hself, Nat.pow_zero, Nat.mul_one]
      have hcongr : sumNat (r + 1) (fun j => 7 * (j + 1) * 8 ^ (r + 1 - j)) =
                    sumNat (r + 1) (fun j => 8 * (7 * (j + 1) * 8 ^ (r - j))) := by
        apply sumNat_congr
        intro j hj
        have hs : r + 1 - j = (r - j) + 1 := by omega
        rw [hs, Nat.pow_succ, Nat.mul_comm (8 ^ (r - j)) 8, ← Nat.mul_assoc,
            Nat.mul_comm (7 * (j + 1)) 8, Nat.mul_assoc]
      rw [hcongr, sumNat_scale, Nat.pow_succ]
      omega

end ShirokovEntropy
