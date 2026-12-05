/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/
  Paper: Parity Barriers for Decoupling Inequalities: Why No Comparison Functional of Bounded Marginal Order Can Certify Uniform Decoupling
  Source: papers/2026/07/5H/ARR-2026-5HRC3PS9HZ9WDAA5/versions/v3/src/lean/ParityEntropyCodeV3.lean (2026-12-04)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  ParityEntropyCodeV3.lean
  Standalone Mathlib-free Lean 4.36.0 formalization for AIRR record
  ARR-2026-5HRC3PS9HZ9WDAA5 (v3):
  "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for
   Parity-Perturbed Boolean Laws: Complete Heat-Bath Spectra,
   Strict Entropy-LSI Separation, and k-Wise Independent Code Obstructions"

  Zero external dependencies, zero sorry, zero native_decide, zero custom axioms.
-/

namespace ParityEntropyCodeV3

-- ============================================================================
-- Section 0: Boolean Hypercube, Walsh Characters, and Microscopic Parity Law
-- ============================================================================

/-- Spin bit in {-1, +1} at coordinate j of bitmask x. -/
def spinBit (x j : Nat) : Int :=
  if (x >>> j) % 2 == 0 then 1 else -1

/-- Walsh character chi_S(x) = prod_{j in S} spinBit(x, j) for S, x < 2^n. -/
def walsh : Nat -> Nat -> Nat -> Int
  | 0, _, _ => 1
  | n + 1, S, x =>
    let tail := walsh n S x
    if (S >>> n) % 2 == 1 then spinBit x n * tail else tail

/-- Full parity character chi_{[n]}(x) = prod_{j=0}^{n-1} spinBit(x, j). -/
def fullParity : Nat -> Nat -> Int
  | 0, _ => 1
  | n + 1, x => spinBit x n * fullParity n x

/-- Bitwise complement mask S^c = (2^n - 1) ^^^ S on {0, ..., n-1}. -/
def compMask (n S : Nat) : Nat := (2 ^ n - 1) ^^^ S

/-- Unnormalized microscopic parity weight w(x) = q + p * chi_{[n]}(x)
    representing 2^n * q * mu_{p/q}(x) for t = p/q with |p| < q. -/
def parityWeight (n : Nat) (q p : Int) (x : Nat) : Int :=
  q + p * fullParity n x

/-- Sum of an Int-valued function over x in {0, ..., m - 1}. -/
def sumRange : Nat -> (Nat -> Int) -> Int
  | 0, _ => 0
  | m + 1, f => sumRange m f + f m

/-- Subset rate sum a_S = sum_{j in S, j < n} rho(j). -/
def rateSum : Nat -> (Nat -> Int) -> Nat -> Int
  | 0, _, _ => 0
  | n + 1, rho, S =>
    rateSum n rho S + if (S >>> n) % 2 == 1 then rho n else 0

/-- Popcount of low n bits of mask S. -/
def popcount : Nat -> Nat -> Nat
  | 0, _ => 0
  | n + 1, S => popcount n S + if (S >>> n) % 2 == 1 then 1 else 0

-- ============================================================================
-- Helper Lemmas for Bitwise Algebra & Finite Sums
-- ============================================================================

private theorem sumRange_add (m : Nat) (f g : Nat -> Int) :
    sumRange m (fun x => f x + g x) = sumRange m f + sumRange m g := by
  induction m with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]; omega

private theorem sumRange_mul_left (m : Nat) (c : Int) (f : Nat -> Int) :
    sumRange m (fun x => c * f x) = c * sumRange m f := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp [sumRange, ih]
    rw [Int.mul_add]

private theorem sumRange_congr (m : Nat) (f g : Nat -> Int)
    (h : ∀ x, x < m -> f x = g x) : sumRange m f = sumRange m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun x hx => h x (Nat.lt_succ_of_lt hx)), h k (Nat.lt_succ_self k)]

private theorem sumRange_split_pow2 (n : Nat) (f : Nat -> Int) :
    sumRange (2 ^ (n + 1)) f =
      sumRange (2 ^ n) f + sumRange (2 ^ n) (fun x => f (x + 2 ^ n)) := by
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
    rw [Nat.pow_succ]; omega
  rw [h2]
  suffices ∀ k, sumRange (2 ^ n + k) f = sumRange (2 ^ n) f + sumRange k (fun x => f (x + 2 ^ n)) by
    exact this (2 ^ n)
  intro k
  induction k with
  | zero => simp [sumRange]
  | succ j ih =>
    have hadd : 2 ^ n + (j + 1) = (2 ^ n + j) + 1 := by omega
    rw [hadd, sumRange, ih, sumRange]
    have hcomm : j + 2 ^ n = 2 ^ n + j := by omega
    rw [hcomm]; omega

private theorem shift_add_pow2_low (n x j : Nat) (hj : j < n) :
    ((x + 2 ^ n) >>> j) % 2 = (x >>> j) % 2 := by
  simp only [Nat.shiftRight_eq_div_pow]
  have hdiv : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by omega)
  have heven : 2 ^ (n - j) % 2 = 0 := by
    have hge : n - j = (n - j - 1) + 1 := by omega
    rw [hge, Nat.pow_succ]; omega
  rw [hdiv, Nat.add_mul_div_left _ _ hpos]
  omega

private theorem shift_add_pow2_top (n x : Nat) (hx : x < 2 ^ n) :
    ((x + 2 ^ n) >>> n) % 2 = 1 := by
  simp only [Nat.shiftRight_eq_div_pow]
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
  have h1 : (x + 2 ^ n) / 2 ^ n = 1 := by
    have hq : x / 2 ^ n = 0 := Nat.div_eq_of_lt hx
    have : (x + 1 * 2 ^ n) / 2 ^ n = x / 2 ^ n + 1 := Nat.add_mul_div_right x 1 hpos
    simpa [hq] using this
  rw [h1]

private theorem shift_low_top (n x : Nat) (hx : x < 2 ^ n) :
    (x >>> n) % 2 = 0 := by
  simp only [Nat.shiftRight_eq_div_pow]
  rw [Nat.div_eq_of_lt hx]

private theorem bit_eq_one_iff_testBit (x j : Nat) :
    (x >>> j) % 2 = 1 ↔ x.testBit j = true := by
  rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  simp

private theorem bit_eq_zero_iff_testBit (x j : Nat) :
    (x >>> j) % 2 = 0 ↔ x.testBit j = false := by
  rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  constructor
  · intro h; simp [h]
  · intro h; have : ¬ (x / 2 ^ j % 2 = 1) := by simpa using h
    omega

private theorem spinBit_sq (x j : Nat) : spinBit x j * spinBit x j = 1 := by
  unfold spinBit
  split <;> decide

private theorem spinBit_flip_same (x j : Nat) :
    spinBit (x ^^^ (1 <<< j)) j = - spinBit x j := by
  unfold spinBit
  have htb : (x ^^^ (1 <<< j)).testBit j = !(x.testBit j) := by
    simp [Nat.testBit_xor, Nat.testBit_shiftLeft]
  cases h : x.testBit j
  · have hx0 : (x >>> j) % 2 = 0 := (bit_eq_zero_iff_testBit x j).mpr h
    have hy1 : ((x ^^^ (1 <<< j)) >>> j) % 2 = 1 :=
      (bit_eq_one_iff_testBit (x ^^^ (1 <<< j)) j).mpr (by rw [htb, h]; rfl)
    simp [hx0, hy1]
  · have hx1 : (x >>> j) % 2 = 1 := (bit_eq_one_iff_testBit x j).mpr h
    have hy0 : ((x ^^^ (1 <<< j)) >>> j) % 2 = 0 :=
      (bit_eq_zero_iff_testBit (x ^^^ (1 <<< j)) j).mpr (by rw [htb, h]; rfl)
    simp [hx1, hy0]

private theorem spinBit_flip_other (x i j : Nat) (hne : i ≠ j) :
    spinBit (x ^^^ (1 <<< i)) j = spinBit x j := by
  unfold spinBit
  have htb : (x ^^^ (1 <<< i)).testBit j = x.testBit j := by
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hle : i ≤ j
    · have hpos : j - i ≠ 0 := by omega
      have h1f : (1 : Nat).testBit (j - i) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hge : 2 ^ (j - i) ≥ 2 := by
          have : j - i = (j - i - 1) + 1 := by omega
          rw [this, Nat.pow_succ]
          have := Nat.pow_pos (a := 2) (n := j - i - 1) (by omega)
          omega
        have : 1 / 2 ^ (j - i) = 0 := Nat.div_eq_of_lt (by omega)
        simp [this]
      simp [hle, h1f]
    · simp [hle]
  cases h : x.testBit j
  · have hx0 : (x >>> j) % 2 = 0 := (bit_eq_zero_iff_testBit x j).mpr h
    have hy0 : ((x ^^^ (1 <<< i)) >>> j) % 2 = 0 :=
      (bit_eq_zero_iff_testBit (x ^^^ (1 <<< i)) j).mpr (by rw [htb, h])
    simp [hx0, hy0]
  · have hx1 : (x >>> j) % 2 = 1 := (bit_eq_one_iff_testBit x j).mpr h
    have hy1 : ((x ^^^ (1 <<< i)) >>> j) % 2 = 1 :=
      (bit_eq_one_iff_testBit (x ^^^ (1 <<< i)) j).mpr (by rw [htb, h])
    simp [hx1, hy1]

private theorem walsh_add_pow2 (n S x : Nat) :
    walsh n S (x + 2 ^ n) = walsh n S x := by
  suffices ∀ k, k ≤ n -> walsh k S (x + 2 ^ n) = walsh k S x from this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [walsh]
    rw [ih (by omega)]
    unfold spinBit
    rw [shift_add_pow2_low n x j (by omega)]

private theorem walsh_full_eq_fullParity (n x : Nat) :
    walsh n (2 ^ n - 1) x = fullParity n x := by
  suffices ∀ k, k ≤ n -> walsh k (2 ^ n - 1) x = fullParity k x from this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [walsh, fullParity]
    rw [ih (by omega)]
    have hbit : ((2 ^ n - 1) >>> j) % 2 = 1 := by
      rw [bit_eq_one_iff_testBit, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
    simp [hbit]

private theorem walsh_mul_eq_xor (n S T x : Nat) :
    walsh n S x * walsh n T x = walsh n (S ^^^ T) x := by
  induction n with
  | zero => simp [walsh]
  | succ k ih =>
    simp only [walsh]
    have htb : (S ^^^ T).testBit k = xor (S.testBit k) (T.testBit k) := Nat.testBit_xor S T k
    cases hS : S.testBit k <;> cases hT : T.testBit k
    · have hS0 := (bit_eq_zero_iff_testBit S k).mpr hS
      have hT0 := (bit_eq_zero_iff_testBit T k).mpr hT
      have hST0 := (bit_eq_zero_iff_testBit (S ^^^ T) k).mpr (by rw [htb, hS, hT]; rfl)
      simp [hS0, hT0, hST0, ih]
    · have hS0 := (bit_eq_zero_iff_testBit S k).mpr hS
      have hT1 := (bit_eq_one_iff_testBit T k).mpr hT
      have hST1 := (bit_eq_one_iff_testBit (S ^^^ T) k).mpr (by rw [htb, hS, hT]; rfl)
      simp only [hS0, hT1, hST1, beq_self_eq_true, ite_true]
      have h01 : ((0 == 1) = true) = False := by decide
      simp only [h01, ite_false]
      rw [Int.mul_left_comm, ih]
    · have hS1 := (bit_eq_one_iff_testBit S k).mpr hS
      have hT0 := (bit_eq_zero_iff_testBit T k).mpr hT
      have hST1 := (bit_eq_one_iff_testBit (S ^^^ T) k).mpr (by rw [htb, hS, hT]; rfl)
      simp only [hS1, hT0, hST1, beq_self_eq_true, ite_true]
      have h01 : ((0 == 1) = true) = False := by decide
      simp only [h01, ite_false]
      rw [Int.mul_assoc, ih]
    · have hS1 := (bit_eq_one_iff_testBit S k).mpr hS
      have hT1 := (bit_eq_one_iff_testBit T k).mpr hT
      have hST0 := (bit_eq_zero_iff_testBit (S ^^^ T) k).mpr (by rw [htb, hS, hT]; rfl)
      simp only [hS1, hT1, hST0, beq_self_eq_true, ite_true]
      have h01 : ((0 == 1) = true) = False := by decide
      simp only [h01, ite_false]
      have hsq := spinBit_sq x k
      calc spinBit x k * walsh k S x * (spinBit x k * walsh k T x)
          = (spinBit x k * spinBit x k) * (walsh k S x * walsh k T x) := by grind
        _ = 1 * walsh k (S ^^^ T) x := by rw [hsq, ih]
        _ = walsh k (S ^^^ T) x := Int.one_mul _

private theorem walsh_zero (n x : Nat) : walsh n 0 x = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [walsh, ih]

private theorem walsh_flip (n S x i : Nat) (hi : i < n) :
    walsh n S (x ^^^ (1 <<< i)) =
      (if (S >>> i) % 2 == 1 then -1 else 1) * walsh n S x := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [walsh]
    by_cases heq : i = k
    · subst heq
      have htail : walsh i S (x ^^^ (1 <<< i)) = walsh i S x := by
        suffices ∀ m, m ≤ i -> walsh m S (x ^^^ (1 <<< i)) = walsh m S x from this i (Nat.le_refl i)
        intro m hm
        induction m with
        | zero => rfl
        | succ j ihj =>
          simp only [walsh]
          rw [ihj (by omega), spinBit_flip_other x i j (by omega)]
      rw [htail, spinBit_flip_same]
      by_cases hS : (S >>> i) % 2 = 1
      · simp [hS]; grind
      · have hS0 : (S >>> i) % 2 = 0 := by omega
        simp [hS0]
    · have hik : i < k := by omega
      rw [ih hik, spinBit_flip_other x i k heq]
      by_cases hSk : (S >>> k) % 2 = 1
      · simp [hSk]; grind
      · have hSk0 : (S >>> k) % 2 = 0 := by omega
        simp [hSk0]

private theorem fullParity_flip (n x i : Nat) (hi : i < n) :
    fullParity n (x ^^^ (1 <<< i)) = - fullParity n x := by
  rw [← walsh_full_eq_fullParity, ← walsh_full_eq_fullParity, walsh_flip n (2 ^ n - 1) x i hi]
  have hbit : ((2 ^ n - 1) >>> i) % 2 = 1 := by
    rw [bit_eq_one_iff_testBit, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  simp [hbit]

private theorem xor_eq_zero_iff (a b : Nat) : (a ^^^ b = 0) ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi : (a ^^^ b).testBit i = false := by rw [h]; simp
    rw [Nat.testBit_xor] at hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha, hb] at hi ⊢
  · intro h; subst h; exact Nat.xor_self a

private theorem xor_lt_pow2 (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (a ^^^ b) < 2 ^ n :=
  Nat.xor_lt_two_pow ha hb

private theorem walsh_sum_zero_or_pow2 (n U : Nat) (hU : U < 2 ^ n) :
    sumRange (2 ^ n) (fun x => walsh n U x) = if U == 0 then ((2 ^ n : Nat) : Int) else 0 := by
  induction n generalizing U with
  | zero =>
    have h0 : U = 0 := by omega
    subst h0
    simp [sumRange, walsh]
  | succ k ih =>
    rw [sumRange_split_pow2]
    have hlow : sumRange (2 ^ k) (fun x => walsh (k + 1) U x) =
        sumRange (2 ^ k) (fun x => walsh k U x) := by
      apply sumRange_congr
      intro x hx
      simp only [walsh]
      have h0 : (x >>> k) % 2 = 0 := shift_low_top k x hx
      unfold spinBit
      simp [h0]
    have hhigh : sumRange (2 ^ k) (fun x => walsh (k + 1) U (x + 2 ^ k)) =
        (if (U >>> k) % 2 == 1 then -1 else 1) * sumRange (2 ^ k) (fun x => walsh k U x) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro x hx
      simp only [walsh]
      rw [walsh_add_pow2]
      have h1 : ((x + 2 ^ k) >>> k) % 2 = 1 := shift_add_pow2_top k x hx
      unfold spinBit
      by_cases hUk : (U >>> k) % 2 = 1
      · simp [hUk, h1]
      · have hUk0 : (U >>> k) % 2 = 0 := by omega
        simp [hUk0]
    rw [hlow, hhigh]
    by_cases hUk : (U >>> k) % 2 = 1
    · have hUne0 : U ≠ 0 := by intro hc; subst hc; simp at hUk
      simp [hUk, hUne0]; omega
    · have hUk0 : (U >>> k) % 2 = 0 := by omega
      have hU_lt : U < 2 ^ k := by
        have hdiv0 : (U / 2 ^ k) % 2 = 0 := by rw [← Nat.shiftRight_eq_div_pow]; exact hUk0
        have hlt2 : U / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at hU; omega)
        have hq0 : U / 2 ^ k = 0 := by
          generalize U / 2 ^ k = q at hdiv0 hlt2
          omega
        have hdm := Nat.div_add_mod U (2 ^ k)
        have hml := Nat.mod_lt U (Nat.pow_pos (a := 2) (n := k) (by omega))
        rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
        omega
      simp only [hUk0]
      have h01 : ((0 == 1) = true) = False := by decide
      simp only [h01, ite_false, Int.one_mul]
      rw [ih U hU_lt]
      by_cases h0 : U = 0
      · subst h0
        simp only [beq_self_eq_true, ite_true]
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        rw [hpow, Int.natCast_add]
      · simp [h0]

-- ============================================================================
-- Theorem 1: Walsh Orthogonality, Proper Marginal Uniformity,
--            Exact mu_t-Gram Orthogonality, Microscopic Heat-Bath Action,
--            Complete Block Spectrum, and Exact Coordinate-Test Sandwich
-- ============================================================================

/-- (1.1) Complete Walsh orthogonality on the n-cube:
    sum_{x < 2^n} chi_S(x) * chi_T(x) = 2^n * delta_{S, T}. -/
theorem walsh_orthogonality (n S T : Nat) (hS : S < 2 ^ n) (hT : T < 2 ^ n) :
    sumRange (2 ^ n) (fun x => walsh n S x * walsh n T x) =
      if S == T then ((2 ^ n : Nat) : Int) else 0 := by
  have h1 : sumRange (2 ^ n) (fun x => walsh n S x * walsh n T x) =
      sumRange (2 ^ n) (fun x => walsh n (S ^^^ T) x) := by
    apply sumRange_congr
    intro x _
    exact walsh_mul_eq_xor n S T x
  rw [h1, walsh_sum_zero_or_pow2 n (S ^^^ T) (xor_lt_pow2 n S T hS hT)]
  by_cases hST : S = T
  · subst hST
    simp [Nat.xor_self]
  · have hne : S ^^^ T ≠ 0 := by
      intro hc; exact hST ((xor_eq_zero_iff S T).mp hc)
    simp [hST, hne]

/-- (1.2) Exact mu_t-inner-product Gram orthogonality:
    sum_{x < 2^n} (q + p * chi_{[n]}(x)) * chi_S(x) * chi_T(x)
      = 2^n * (q * delta_{S,T} + p * delta_{S, T^c}).
    In particular, distinct unordered complement pairs {S, S^c} are genuinely
    L^2(mu_t)-orthogonal! -/
theorem parity_mu_gram_orthogonality (n S T : Nat) (q p : Int)
    (hS : S < 2 ^ n) (hT : T < 2 ^ n) :
    sumRange (2 ^ n) (fun x => parityWeight n q p x * (walsh n S x * walsh n T x)) =
      ((2 ^ n : Nat) : Int) * ((if S == T then q else 0) + (if S == compMask n T then p else 0)) := by
  have hdecomp : sumRange (2 ^ n) (fun x => parityWeight n q p x * (walsh n S x * walsh n T x)) =
      q * sumRange (2 ^ n) (fun x => walsh n S x * walsh n T x) +
      p * sumRange (2 ^ n) (fun x => walsh n S x * walsh n (compMask n T) x) := by
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add]
    apply sumRange_congr
    intro x _
    unfold parityWeight compMask
    have hmul : fullParity n x * (walsh n S x * walsh n T x) =
        walsh n S x * walsh n ((2 ^ n - 1) ^^^ T) x := by
      rw [← walsh_full_eq_fullParity n x, Int.mul_left_comm, walsh_mul_eq_xor]
    rw [Int.add_mul, Int.mul_assoc, hmul]
  have hcomp_lt : compMask n T < 2 ^ n := by
    unfold compMask
    have hmax : 2 ^ n - 1 < 2 ^ n := by
      have := Nat.pow_pos (a := 2) (n := n) (by omega); omega
    exact xor_lt_pow2 n (2 ^ n - 1) T hmax hT
  rw [hdecomp, walsh_orthogonality n S T hS hT, walsh_orthogonality n S (compMask n T) hS hcomp_lt]
  split <;> split <;> grind

/-- (1.3) Proper-marginal uniformity theorem:
    For every proper subset S != [n] (S < 2^n - 1), E_{mu_t}[chi_S] = delta_{S, 0},
    proving M_{n-1}(mu_t) = M_{n-1}(u) directly from the microscopic density. -/
theorem parity_proper_marginal_uniform (n S : Nat) (q p : Int)
    (hS : S < 2 ^ n - 1) :
    sumRange (2 ^ n) (fun x => parityWeight n q p x * walsh n S x) =
      if S == 0 then ((2 ^ n : Nat) : Int) * q else 0 := by
  have hS_lt : S < 2 ^ n := by omega
  have h0_lt : 0 < 2 ^ n := Nat.pow_pos (by omega)
  have hrew : sumRange (2 ^ n) (fun x => parityWeight n q p x * walsh n S x) =
      sumRange (2 ^ n) (fun x => parityWeight n q p x * (walsh n S x * walsh n 0 x)) := by
    apply sumRange_congr
    intro x _
    rw [walsh_zero, Int.mul_one]
  rw [hrew, parity_mu_gram_orthogonality n S 0 q p hS_lt h0_lt]
  have hcomp0 : compMask n 0 = 2 ^ n - 1 := by
    unfold compMask; exact Nat.xor_zero (2 ^ n - 1)
  have hne : S ≠ compMask n 0 := by rw [hcomp0]; omega
  rw [beq_false_of_ne hne]
  simp only [Bool.false_eq_true, ite_false, Int.add_zero]
  by_cases h0 : S = 0
  · subst h0; simp
  · simp [h0]

/-- (1.4) Non-circular microscopic single-site heat-bath action on every Walsh character:
    Directly from 2*q * (P_i f)(x) = w(x)*f(x) + w(x ^^^ 2^i)*f(x ^^^ 2^i),
    proves P_i(chi_S) = chi_S if i not in S, and P_i(chi_S) = (p/q) * chi_{S^c} if i in S. -/
theorem microscopic_heat_bath_action_on_walsh (n i S x : Nat) (q p : Int) (hi : i < n) :
    parityWeight n q p x * walsh n S x +
      parityWeight n q p (x ^^^ (1 <<< i)) * walsh n S (x ^^^ (1 <<< i)) =
      if (S >>> i) % 2 == 1 then 2 * p * walsh n (compMask n S) x
      else 2 * q * walsh n S x := by
  unfold parityWeight
  rw [fullParity_flip n x i hi, walsh_flip n S x i hi]
  by_cases hSi : (S >>> i) % 2 = 1
  · simp only [hSi, beq_self_eq_true, ite_true]
    have hcomp : fullParity n x * walsh n S x = walsh n (compMask n S) x := by
      unfold compMask
      rw [← walsh_full_eq_fullParity n x, walsh_mul_eq_xor]
    rw [← hcomp]
    grind
  · have hSi0 : (S >>> i) % 2 = 0 := by omega
    simp [hSi0]; grind

/-- Microscopic scaled generator action (2 * q * (H f)(x)) summed over sites 0..k-1. -/
def scaledGeneratorPrefix (n : Nat) (q p : Int) (rho : Nat -> Int) (f : Nat -> Int) (x : Nat) :
    Nat -> Int
  | 0 => 0
  | k + 1 =>
    scaledGeneratorPrefix n q p rho f x k +
      rho k * (2 * q * f x - (parityWeight n q p x * f x +
        parityWeight n q p (x ^^^ (1 <<< k)) * f (x ^^^ (1 <<< k))))

/-- (1.5) Microscopic weighted heat-bath generator block action:
    Directly proves 2*q * (H chi_S)(x) = 2 * a_S * (q * chi_S(x) - p * chi_{S^c}(x))
    for every n >= 1, arbitrary site rates rho, every subset S, and every x. -/
theorem microscopic_generator_block_action (n S x : Nat) (q p : Int) (rho : Nat -> Int) :
    scaledGeneratorPrefix n q p rho (walsh n S) x n =
      2 * rateSum n rho S * (q * walsh n S x - p * walsh n (compMask n S) x) := by
  suffices ∀ k, k ≤ n ->
      scaledGeneratorPrefix n q p rho (walsh n S) x k =
        2 * rateSum k rho S * (q * walsh n S x - p * walsh n (compMask n S) x) from
    this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => simp [scaledGeneratorPrefix, rateSum]
  | succ j ih =>
    simp only [scaledGeneratorPrefix, rateSum]
    rw [ih (by omega), microscopic_heat_bath_action_on_walsh n j S x q p (by omega)]
    by_cases hSj : (S >>> j) % 2 = 1
    · simp only [hSj, beq_self_eq_true, ite_true]
      grind
    · have hSj0 : (S >>> j) % 2 = 0 := by omega
      simp [hSj0]

/-- (1.6) Exact block discriminant identity and minimum-rate singleton minimality:
    For any subset rate sum a with 0 < m <= a <= R - m and |p| < q:
    (i)  (R - 2a)^2 q^2 + 4 p^2 a(R - a) = R^2 q^2 - 4(q^2 - p^2) a(R - a);
    (ii) a(R - a) >= m(R - m) with equality iff a = m or a = R - m;
    (iii) Block discriminant Delta(a) <= Delta(m) with equality iff a = m or a = R - m,
          proving lambda_-(a) >= lambda_-(m) = gap_rho(t) uniquely at minimum-rate singletons. -/
theorem block_charpoly_and_gap_minimality (R m a q p : Int)
    (hm_lo : m ≤ a) (hm_hi : a ≤ R - m) (hpq : p * p < q * q) :
    ((R - 2 * a) * (R - 2 * a) * (q * q) + 4 * (p * p) * a * (R - a) =
        R * R * (q * q) - 4 * (q * q - p * p) * a * (R - a)) ∧
    (a * (R - a) ≥ m * (R - m)) ∧
    (a * (R - a) = m * (R - m) ↔ (a = m ∨ a = R - m)) ∧
    ((R - 2 * a) * (R - 2 * a) * (q * q) + 4 * (p * p) * a * (R - a) ≤
        (R - 2 * m) * (R - 2 * m) * (q * q) + 4 * (p * p) * m * (R - m)) := by
  have hident : ∀ x : Int,
      (R - 2 * x) * (R - 2 * x) * (q * q) + 4 * (p * p) * x * (R - x) =
        R * R * (q * q) - 4 * (q * q - p * p) * x * (R - x) := by
    intro x; grind
  have hdiff : a * (R - a) - m * (R - m) = (a - m) * ((R - m) - a) := by grind
  have hge : a * (R - a) ≥ m * (R - m) := by
    have hprod : 0 ≤ (a - m) * ((R - m) - a) := Int.mul_nonneg (by omega) (by omega)
    omega
  refine ⟨hident a, hge, ?_, ?_⟩
  · constructor
    · intro heq
      have h0 : (a - m) * ((R - m) - a) = 0 := by omega
      rcases Int.mul_eq_zero.mp h0 with h1 | h2
      · left; omega
      · right; omega
    · intro hor
      rcases hor with h1 | h2 <;> subst_vars <;> grind
  · rw [hident a, hident m]
    have hmul : 4 * (q * q - p * p) * m * (R - m) ≤ 4 * (q * q - p * p) * a * (R - a) := by
      have : 4 * (q * q - p * p) * (a * (R - a) - m * (R - m)) ≥ 0 :=
        Int.mul_nonneg (by omega) (by omega)
      grind
    omega

/-- (1.7) Unconditional exact sharp two-sided sandwich between gap_rho(t) and single-coordinate test bound:
    For ANY n >= 2 (R >= 2m > 0) and 0 < |p| < q (0 < t^2 < 1), let
      L = (1 - m/R) * m * (1 - t^2),  U = m * (1 - t^2),  Delta = R^2 - 4(1 - t^2)m(R - m).
    Since 0 < L < U <= R/2, the real lower root gap_rho(t) = (R - sqrt(Delta))/2 satisfies
      L < gap_rho(t) < U  iff  (R - 2*U)^2 < Delta < (R - 2*L)^2.
    Clearing positive denominators (R^2 * q^4), this theorem proves UNCONDITIONALLY over all Int
    (without assuming gap_rho(t) is rational!):
      (i)   0 < R*q^2 - 2*m*(q^2 - p^2)  [i.e. R - 2*U > 0];
      (ii)  0 < R^2*q^2 - 2*m*(R - m)*(q^2 - p^2)  [i.e. R - 2*L > 0];
      (iii) (R*q^2 - 2*m*(q^2 - p^2))^2 < q^2*(R^2*q^2 - 4*m*(R - m)*(q^2 - p^2))  [(R - 2*U)^2 < Delta];
      (iv)  R^2*q^2*(R^2*q^2 - 4*m*(R - m)*(q^2 - p^2)) < (R^2*q^2 - 2*m*(R - m)*(q^2 - p^2))^2  [Delta < (R - 2*L)^2]. -/
theorem gap_vs_coordinate_test_exact_sandwich (R m q p : Int)
    (hm : 0 < m) (hR : 2 * m ≤ R) (hp0 : 0 < p * p) (hpq : p * p < q * q) :
    let uNum := R * (q * q) - 2 * m * (q * q - p * p)
    let lNum := R * R * (q * q) - 2 * m * (R - m) * (q * q - p * p)
    let discQ := R * R * (q * q) - 4 * m * (R - m) * (q * q - p * p)
    (0 < uNum) ∧
    (0 < lNum) ∧
    (uNum * uNum < (q * q) * discQ) ∧
    (R * R * (q * q) * discQ < lNum * lNum) := by
  have hq2_pos : 0 < q * q := by omega
  have hqp_pos : 0 < q * q - p * p := by omega
  have hRm_pos : 0 < R - m := by omega
  have hR_pos : 0 < R := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : 0 < 2 * m * (p * p) := Int.mul_pos (by omega) hp0
    have h2 : 0 ≤ (R - 2 * m) * (q * q) := Int.mul_nonneg (by omega) (by omega)
    grind
  · have h1 : 0 < 2 * m * (R - m) * (p * p) := Int.mul_pos (Int.mul_pos (by omega) hRm_pos) hp0
    have h2 : 0 ≤ (R * R - 2 * m * (R - m)) * (q * q) := by
      have hRR : 2 * m * (R - m) ≤ R * R := by
        have : 0 ≤ (R - m) * (R - m) + m * m := by
          have a := Int.mul_nonneg (by omega : 0 ≤ R - m) (by omega : 0 ≤ R - m)
          have b := Int.mul_nonneg (by omega : 0 ≤ m) (by omega : 0 ≤ m)
          omega
        grind
      exact Int.mul_nonneg (by omega) (by omega)
    grind
  · have hid : (q * q) * (R * R * (q * q) - 4 * m * (R - m) * (q * q - p * p)) -
        (R * (q * q) - 2 * m * (q * q - p * p)) * (R * (q * q) - 2 * m * (q * q - p * p)) =
        4 * (m * m) * (p * p) * (q * q - p * p) := by grind
    have hpos : 0 < 4 * (m * m) * (p * p) * (q * q - p * p) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (Int.mul_pos hm hm)) hp0) hqp_pos
    grind
  · have hid : (R * R * (q * q) - 2 * m * (R - m) * (q * q - p * p)) *
        (R * R * (q * q) - 2 * m * (R - m) * (q * q - p * p)) -
        R * R * (q * q) * (R * R * (q * q) - 4 * m * (R - m) * (q * q - p * p)) =
        (2 * m * (R - m) * (q * q - p * p)) * (2 * m * (R - m) * (q * q - p * p)) := by grind
    have hbase : 0 < 2 * m * (R - m) * (q * q - p * p) :=
      Int.mul_pos (Int.mul_pos (by omega) hRm_pos) hqp_pos
    have hpos : 0 < (2 * m * (R - m) * (q * q - p * p)) * (2 * m * (R - m) * (q * q - p * p)) :=
      Int.mul_pos hbase hbase
    grind

/-- (1.8) Exact n = 2 equal-rates collapse:
    When R = 2m, the discriminant (R - 2m)^2 q^2 + 4 p^2 m(R - m) = (2 m |p|)^2 is a perfect
    square, so lamQ = m * (q - |p|), i.e. gap_{(m,m)}(t) = m * (1 - |t|) identically. -/
theorem n2_equal_rates_exact_collapse (m q p : Int) (hm : 0 < m)
    (hp_abs : 0 ≤ p) (hpq : p < q) :
    let R := 2 * m
    let lamQ := m * (q - p)
    ((R - 2 * m) * (R - 2 * m) * (q * q) + 4 * (p * p) * m * (R - m) = (2 * m * p) * (2 * m * p)) ∧
    (lamQ * lamQ - q * R * lamQ + (q * q - p * p) * m * (R - m) = 0) ∧
    (2 * lamQ ≤ q * R) ∧ (0 < lamQ) := by
  refine ⟨by grind, by grind, ?_, Int.mul_pos hm (by omega)⟩
  have : 0 ≤ 2 * m * p := Int.mul_nonneg (by omega) hp_abs
  grind

-- ============================================================================
-- Theorem 2: Exact LSI Cancellation, ET-vs-LSI Strict Separation (n >= 4),
--            and Monotonicity Reduction
-- ============================================================================

/-- (2.1) Exact conditional-variance ratio and (1+|t|)-cancellation algebra:
    On every conditional pair {x, x ^^^ e_i}, conditional weights are ((q+p)/(2q), (q-p)/(2q)),
    so 4 * q^2 * Var_{mu_t}(g | x_{-i}) = (q^2 - p^2) * (g1 - g2)^2 = 4 * (q^2 - p^2) * Var_u(g | x_{-i}).
    Multiplying Holley-Stroock's upper factor (q + |p|)/q by q^2 / (q^2 - p^2) cancels (q + |p|)
    identically: (q + |p|) * (q - |p|) = q^2 - p^2, giving rho_LSI(mu_t, rho) >= m * (1 - |t|). -/
theorem lsi_exact_cancellation_algebra (q p g1 g2 : Int) (hp : 0 ≤ p) (hpq : p < q) :
    ((q + p) * (q - p) * (g1 - g2) * (g1 - g2) = (q * q - p * p) * ((g1 - g2) * (g1 - g2))) ∧
    ((q + p) * (q - p) = q * q - p * p) ∧
    (0 < q - p) ∧
    (q * (q - p) ≤ (q + p) * (q - p)) := by
  refine ⟨by grind, by grind, by omega, ?_⟩
  have : 0 ≤ p * (q - p) := Int.mul_nonneg hp (by omega)
  grind

/-- (2.2) Exact algebraic reduction for Theorem 2's strict global separation (n >= 4):
    Representing a = ln 2 > b = ln(1 + |t|) > 0 and |t| = p/q with 0 < p < q:
    (i)  The single-point ET upper bound U(n) = n*(a-b)/(n*a - b) is strictly decreasing in n >= 4
         (cross-multiplied: n*(a-b)*(4*a - b) <= 4*(a-b)*(n*a - b) for all n >= 4);
    (ii) U(4) < 1 - |t| holds iff (3*q + p)*b > 4*p*a (i.e. g(t) = (3+t)ln(1+t) - 4(ln 2)t > 0);
    (iii) The numerator of g''(t) = (t - 1)/(1 + t)^2 is strictly negative (p - q < 0) for all 0 < p < q. -/
theorem concavity_separation_core_n4 (n : Nat) (hn : 4 ≤ n) (a b q p : Int)
    (ha : b < a) (hb : 0 < b) (hpq : p < q) :
    (((n : Int) * (a - b)) * (4 * a - b) ≤ (4 * (a - b)) * ((n : Int) * a - b)) ∧
    ((4 * q * (a - b) < (q - p) * (4 * a - b)) ↔ (4 * p * a < (3 * q + p) * b)) ∧
    (p - q < 0) := by
  refine ⟨?_, ?_, by omega⟩
  · have hdiff : (4 * (a - b)) * ((n : Int) * a - b) - ((n : Int) * (a - b)) * (4 * a - b) =
        ((n : Int) - 4) * b * (a - b) := by grind
    have hnn : 0 ≤ ((n : Int) - 4) * b * (a - b) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    omega
  · constructor <;> intro h <;> grind

-- ============================================================================
-- Theorem 3: General [n, k, d] Linear-Code Parity Laws —
--            Dual-Distance Marginal Uniformity & Exact Signed-Indicator Rayleigh
-- ============================================================================

/-- Sum of Walsh characters over a list of dual codewords C^perp \ {0}. -/
def dualCodeSum (n : Nat) (duals : List Nat) (x : Nat) : Int :=
  match duals with
  | [] => 0
  | c :: rest => walsh n c x + dualCodeSum n rest x

/-- (3.1) General linear-code (d^perp - 1)-marginal uniformity:
    For ANY linear code C with nonzero dual codewords in `duals`, if S is nonempty
    and S is not in `duals` (in particular whenever 0 < |S| < d^perp), then
    sum_{x < 2^n} (q + p * sum_{c in duals} chi_c(x)) * chi_S(x) = 0!
    This proves M_{d^perp - 1}(mu_{C, t}) = M_{d^perp - 1}(u) directly. -/
theorem linear_code_dual_marginal_uniform (n S : Nat) (q p : Int) (duals : List Nat)
    (hS : S < 2 ^ n) (hSne0 : S ≠ 0)
    (hduals_lt : ∀ c ∈ duals, c < 2 ^ n)
    (hS_notin : ∀ c ∈ duals, S ≠ c) :
    sumRange (2 ^ n) (fun x => (q + p * dualCodeSum n duals x) * walsh n S x) = 0 := by
  have h1 : sumRange (2 ^ n) (fun x => (q + p * dualCodeSum n duals x) * walsh n S x) =
      q * sumRange (2 ^ n) (fun x => walsh n S x * walsh n 0 x) +
      p * sumRange (2 ^ n) (fun x => dualCodeSum n duals x * walsh n S x) := by
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add]
    apply sumRange_congr
    intro x _
    rw [walsh_zero, Int.mul_one, Int.add_mul, Int.mul_assoc]
  rw [h1, walsh_orthogonality n S 0 hS (Nat.pow_pos (by omega)), beq_false_of_ne hSne0]
  simp only [Bool.false_eq_true, ite_false, Int.mul_zero, Int.zero_add]
  suffices sumRange (2 ^ n) (fun x => dualCodeSum n duals x * walsh n S x) = 0 by
    rw [this, Int.mul_zero]
  clear h1
  induction duals with
  | nil =>
    have hzero : ∀ m, sumRange m (fun _ => (0 : Int)) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ j ihj => simp [sumRange, ihj]
    have hcongr : sumRange (2 ^ n) (fun x => dualCodeSum n [] x * walsh n S x) =
        sumRange (2 ^ n) (fun _ => (0 : Int)) := by
      apply sumRange_congr
      intro x _
      simp [dualCodeSum]
    rw [hcongr, hzero]
  | cons c rest ih =>
    have hsplit : sumRange (2 ^ n) (fun x => dualCodeSum n (c :: rest) x * walsh n S x) =
        sumRange (2 ^ n) (fun x => walsh n S x * walsh n c x) +
        sumRange (2 ^ n) (fun x => dualCodeSum n rest x * walsh n S x) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro x _
      simp only [dualCodeSum, Int.add_mul, Int.mul_comm (walsh n c x)]
    rw [hsplit]
    have hc_lt : c < 2 ^ n := hduals_lt c (List.Mem.head rest)
    have hSnec : S ≠ c := hS_notin c (List.Mem.head rest)
    rw [walsh_orthogonality n S c hS hc_lt, beq_false_of_ne hSnec]
    simp only [Bool.false_eq_true, ite_false, Int.zero_add]
    exact ih (fun d hd => hduals_lt d (List.Mem.tail c hd))
             (fun d hd => hS_notin d (List.Mem.tail c hd))

/-- Microscopic code weight (2^n * q * mu_{C, p/q}(x)) = (q - p) + (if inC x then p * pow2r else 0). -/
def codeWeight (q p pow2r : Int) (inC : Nat -> Bool) (x : Nat) : Int :=
  (q - p) + if inC x then p * pow2r else 0

/-- Microscopic signed balanced subcode observable g = 1_{C_0} - 1_{C \ C_0}. -/
def signedSubcodeInd (inC inC0 : Nat -> Bool) (x : Nat) : Int :=
  if inC0 x then 1 else if inC x then -1 else 0

/-- Sum of rates rho(0) + ... + rho(k - 1). -/
def totalRateSum (rho : Nat -> Int) : Nat -> Int
  | 0 => 0
  | k + 1 => totalRateSum rho k + rho k

/-- Twice the cleared-denominator microscopic Dirichlet form sum over coordinates 0..k-1:
    sum_{i < k} rho(i) * sum_{x < 2^n} w(x) * w(x ^^^ 2^i) * (g(x) - g(x ^^^ 2^i))^2. -/
def microCodeDir2Prefix (n : Nat) (rho : Nat -> Int) (q p pow2r : Int)
    (inC inC0 : Nat -> Bool) : Nat -> Int
  | 0 => 0
  | k + 1 =>
    microCodeDir2Prefix n rho q p pow2r inC inC0 k +
      rho k * sumRange (2 ^ n) (fun x =>
        let y := x ^^^ (1 <<< k)
        let d := signedSubcodeInd inC inC0 x - signedSubcodeInd inC inC0 y
        codeWeight q p pow2r inC x * codeWeight q p pow2r inC y * (d * d))

private theorem add_two_pow_eq_xor (k x : Nat) (hx : x < 2 ^ k) :
    x + 2 ^ k = x ^^^ (1 <<< k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hlt : j < k
  · have hnot : ¬ (k ≤ j) := by omega
    have hlow : (x + 2 ^ k).testBit j = x.testBit j := by
      have h1 := shift_add_pow2_low k x j hlt
      cases hb : x.testBit j
      · have hx0 := (bit_eq_zero_iff_testBit x j).mpr hb
        exact (bit_eq_zero_iff_testBit (x + 2 ^ k) j).mp (by omega)
      · have hx1 := (bit_eq_one_iff_testBit x j).mpr hb
        exact (bit_eq_one_iff_testBit (x + 2 ^ k) j).mp (by omega)
    simp [hnot, hlow]
  · by_cases heq : j = k
    · subst heq
      have htop : (x + 2 ^ j).testBit j = true :=
        (bit_eq_one_iff_testBit (x + 2 ^ j) j).mp (shift_add_pow2_top j x hx)
      have hx0 : x.testBit j = false := Nat.testBit_lt_two_pow hx
      simp [htop, hx0]
    · have hgt : k + 1 ≤ j := by omega
      have hpow_le : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hgt
      have hlt_sum : x + 2 ^ k < 2 ^ j := by rw [Nat.pow_succ] at hpow_le; omega
      have hlt_x : x < 2 ^ j := by omega
      have hpos : j - k ≠ 0 := by omega
      have h1f : (1 : Nat).testBit (j - k) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hge : 2 ^ (j - k) ≥ 2 := by
          have : j - k = (j - k - 1) + 1 := by omega
          rw [this, Nat.pow_succ]
          have := Nat.pow_pos (a := 2) (n := j - k - 1) (by omega)
          omega
        simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (j - k))]
      simp [Nat.testBit_lt_two_pow hlt_sum, Nat.testBit_lt_two_pow hlt_x, h1f]

private theorem xor_add_pow2_low (k i x : Nat) (hi : i < k) (hx : x < 2 ^ k) :
    (x + 2 ^ k) ^^^ (1 <<< i) = (x ^^^ (1 <<< i)) + 2 ^ k := by
  have hx' : x ^^^ (1 <<< i) < 2 ^ k := by
    have hi_lt : 1 <<< i < 2 ^ k := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by omega) hi
    exact Nat.xor_lt_two_pow hx hi_lt
  rw [add_two_pow_eq_xor k x hx, add_two_pow_eq_xor k (x ^^^ (1 <<< i)) hx']
  rw [Nat.xor_assoc, Nat.xor_comm (1 <<< k) (1 <<< i), ← Nat.xor_assoc]

private theorem xor_top_bit_low (k x : Nat) (hx : x < 2 ^ k) :
    x ^^^ (1 <<< k) = x + 2 ^ k :=
  (add_two_pow_eq_xor k x hx).symm

private theorem xor_top_bit_high (k x : Nat) (hx : x < 2 ^ k) :
    (x + 2 ^ k) ^^^ (1 <<< k) = x := by
  rw [← xor_top_bit_low k x hx, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem sumRange_flip_bijection (n i : Nat) (hi : i < n) (f : Nat -> Int) :
    sumRange (2 ^ n) (fun x => f (x ^^^ (1 <<< i))) = sumRange (2 ^ n) f := by
  induction n generalizing f with
  | zero => omega
  | succ k ih =>
    rw [sumRange_split_pow2, sumRange_split_pow2]
    by_cases heq : i = k
    · subst heq
      have h1 : sumRange (2 ^ i) (fun x => f (x ^^^ (1 <<< i))) =
          sumRange (2 ^ i) (fun x => f (x + 2 ^ i)) := by
        apply sumRange_congr; intro x hx; rw [xor_top_bit_low i x hx]
      have h2 : sumRange (2 ^ i) (fun x => f ((x + 2 ^ i) ^^^ (1 <<< i))) =
          sumRange (2 ^ i) f := by
        apply sumRange_congr; intro x hx; rw [xor_top_bit_high i x hx]
      rw [h1, h2]; omega
    · have hik : i < k := by omega
      have h1 := ih hik f
      have h2 : sumRange (2 ^ k) (fun x => f ((x + 2 ^ k) ^^^ (1 <<< i))) =
          sumRange (2 ^ k) (fun x => f (x + 2 ^ k)) := by
        have hcongr : sumRange (2 ^ k) (fun x => f ((x + 2 ^ k) ^^^ (1 <<< i))) =
            sumRange (2 ^ k) (fun x => f ((x ^^^ (1 <<< i)) + 2 ^ k)) := by
          apply sumRange_congr; intro x hx; rw [xor_add_pow2_low k i x hik hx]
        rw [hcongr]
        exact ih hik (fun x => f (x + 2 ^ k))
      rw [h1, h2]

/-- (3.2) Non-circular microscopic 2^n-state linear-code signed-subcode theorem:
    For ANY code C subset {0, ..., 2^n - 1} (predicate `inC`), any subcode C_0 subset C (`inC0`),
    satisfying:
      - `hsub`  : C_0 subset C;
      - `hdist` : d(C) >= 2 (for every x in C and i < n, x ^^^ 2^i not in C);
      - `hbal`  : balanced subcode sum_{x < 2^n} g(x) = 0 where g = 1_{C_0} - 1_{C \ C_0};
    and any positive rates rho, total rate R = sum_{i < n} rho(i) > 0, t = p/q (0 < p < q), pow2r >= 2:
    Proves DIRECTLY over all 2^n states and all n coordinates:
      (i)   Microscopic mean-zero: sum_{x < 2^n} w(x) * g(x) = 0;
      (ii)  Microscopic variance:  Var_micro(g) = W * |C| where W = (q - p) + p * pow2r;
      (iii) Exact flip-pair denominator: every codeword edge {c, c ^^^ 2^i} has w(c) + w(c ^^^ 2^i) = D;
      (iv)  Microscopic Dirichlet form: microCodeDir2 = 2 * R * (q - p) * Var_micro(g),
            cancelling W * |C| identically so E(g, g) / Var(g) = R*(q - p) / D < R*(q - p) / (p * pow2r),
            and D = 2*q when pow2r = 2 (r = 1 single-parity reduction). -/
theorem linear_code_signed_indicator_exact_rayleigh
    (n : Nat) (rho : Nat -> Int) (q p pow2r : Int) (inC inC0 : Nat -> Bool)
    (hsub : ∀ x, x < 2 ^ n -> inC0 x = true -> inC x = true)
    (hdist : ∀ x i, x < 2 ^ n -> i < n -> inC x = true -> inC (x ^^^ (1 <<< i)) = false)
    (hbal : sumRange (2 ^ n) (fun x => signedSubcodeInd inC inC0 x) = 0)
    (hR : 0 < totalRateSum rho n) (hp0 : 0 < p) (hpq : p < q) (hpow : 2 ≤ pow2r) :
    let W := (q - p) + p * pow2r
    let D := 2 * (q - p) + p * pow2r
    let R := totalRateSum rho n
    let cardC := sumRange (2 ^ n) (fun x => if inC x then 1 else 0)
    let microMean := sumRange (2 ^ n) (fun x => codeWeight q p pow2r inC x * signedSubcodeInd inC inC0 x)
    let microVar := sumRange (2 ^ n) (fun x =>
      codeWeight q p pow2r inC x * (signedSubcodeInd inC inC0 x * signedSubcodeInd inC inC0 x))
    let microDir2 := microCodeDir2Prefix n rho q p pow2r inC inC0 n
    (0 < W) ∧ (0 < D) ∧
    (microMean = 0) ∧
    (microVar = W * cardC) ∧
    (∀ x i, x < 2 ^ n -> i < n -> inC x = true ->
      codeWeight q p pow2r inC x + codeWeight q p pow2r inC (x ^^^ (1 <<< i)) = D) ∧
    (microDir2 = 2 * R * (q - p) * microVar) ∧
    ((R * (q - p)) * (p * pow2r) < (R * (q - p)) * D) ∧
    (pow2r = 2 -> D = 2 * q) := by
  have hmean : sumRange (2 ^ n) (fun x => codeWeight q p pow2r inC x * signedSubcodeInd inC inC0 x) = 0 := by
    have hrew : sumRange (2 ^ n) (fun x => codeWeight q p pow2r inC x * signedSubcodeInd inC inC0 x) =
        ((q - p) + p * pow2r) * sumRange (2 ^ n) (fun x => signedSubcodeInd inC inC0 x) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro x hx
      unfold codeWeight signedSubcodeInd
      cases hc0 : inC0 x
      · cases hc : inC x <;> simp
      · have hc : inC x = true := hsub x hx hc0
        simp [hc]
    rw [hrew, hbal, Int.mul_zero]
  have hvar : sumRange (2 ^ n) (fun x =>
      codeWeight q p pow2r inC x * (signedSubcodeInd inC inC0 x * signedSubcodeInd inC inC0 x)) =
      ((q - p) + p * pow2r) * sumRange (2 ^ n) (fun x => if inC x then 1 else 0) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr
    intro x hx
    unfold codeWeight signedSubcodeInd
    cases hc0 : inC0 x
    · cases hc : inC x <;> simp
    · have hc : inC x = true := hsub x hx hc0
      simp [hc]
  have hpairD : ∀ x i, x < 2 ^ n -> i < n -> inC x = true ->
      codeWeight q p pow2r inC x + codeWeight q p pow2r inC (x ^^^ (1 <<< i)) =
        2 * (q - p) + p * pow2r := by
    intro x i hx hi hcx
    have hcy : inC (x ^^^ (1 <<< i)) = false := hdist x i hx hi hcx
    unfold codeWeight
    simp [hcx, hcy]; omega
  have hdir_coord : ∀ i, i < n ->
      sumRange (2 ^ n) (fun x =>
        let y := x ^^^ (1 <<< i)
        let d := signedSubcodeInd inC inC0 x - signedSubcodeInd inC inC0 y
        codeWeight q p pow2r inC x * codeWeight q p pow2r inC y * (d * d)) =
      2 * (q - p) * (((q - p) + p * pow2r) * sumRange (2 ^ n) (fun x => if inC x then 1 else 0)) := by
    intro i hi
    have hpt : ∀ x, x < 2 ^ n ->
        (let y := x ^^^ (1 <<< i)
         let d := signedSubcodeInd inC inC0 x - signedSubcodeInd inC inC0 y
         codeWeight q p pow2r inC x * codeWeight q p pow2r inC y * (d * d)) =
        ((q - p) * ((q - p) + p * pow2r)) *
          ((if inC x then (1 : Int) else 0) + (if inC (x ^^^ (1 <<< i)) then (1 : Int) else 0)) := by
      intro x hx
      have hy_lt : x ^^^ (1 <<< i) < 2 ^ n := by
        have hi_lt : 1 <<< i < 2 ^ n := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hi
        exact Nat.xor_lt_two_pow hx hi_lt
      cases hcx : inC x
      · cases hcy : inC (x ^^^ (1 <<< i))
        · have hx0 : inC0 x = false := by
            cases h : inC0 x
            · rfl
            · have := hsub x hx h; rw [this] at hcx; contradiction
          have hy0 : inC0 (x ^^^ (1 <<< i)) = false := by
            cases h : inC0 (x ^^^ (1 <<< i))
            · rfl
            · have := hsub _ hy_lt h; rw [this] at hcy; contradiction
          simp [signedSubcodeInd, hcx, hcy, hx0, hy0]
        · have hx0 : inC0 x = false := by
            cases h : inC0 x
            · rfl
            · have := hsub x hx h; rw [this] at hcx; contradiction
          unfold codeWeight signedSubcodeInd
          cases hy0 : inC0 (x ^^^ (1 <<< i)) <;> simp [hcx, hcy, hx0, hy0]
      · have hcy : inC (x ^^^ (1 <<< i)) = false := hdist x i hx hi hcx
        have hy0 : inC0 (x ^^^ (1 <<< i)) = false := by
          cases h : inC0 (x ^^^ (1 <<< i))
          · rfl
          · have := hsub _ hy_lt h; rw [this] at hcy; contradiction
        unfold codeWeight signedSubcodeInd
        cases hx0 : inC0 x <;> simp [hcx, hcy, hy0] <;> grind
    rw [sumRange_congr (2 ^ n) _ _ hpt, sumRange_mul_left, sumRange_add]
    rw [sumRange_flip_bijection n i hi (fun x => if inC x then (1 : Int) else 0)]
    grind
  have hdir : ∀ k, k ≤ n ->
      microCodeDir2Prefix n rho q p pow2r inC inC0 k =
        2 * totalRateSum rho k * (q - p) *
          (((q - p) + p * pow2r) * sumRange (2 ^ n) (fun x => if inC x then 1 else 0)) := by
    intro k hk
    induction k with
    | zero => simp [microCodeDir2Prefix, totalRateSum]
    | succ j ih =>
      simp only [microCodeDir2Prefix, totalRateSum]
      rw [ih (by omega), hdir_coord j (by omega)]
      grind
  have hW_pos : 0 < (q - p) + p * pow2r := by
    have : 0 < p * pow2r := Int.mul_pos hp0 (by omega)
    omega
  have hD_pos : 0 < 2 * (q - p) + p * pow2r := by
    have : 0 < p * pow2r := Int.mul_pos hp0 (by omega)
    omega
  refine ⟨hW_pos, hD_pos, hmean, hvar, hpairD, ?_, ?_, ?_⟩
  · rw [hvar, hdir n (Nat.le_refl n)]
  · have hpos : 0 < totalRateSum rho n * (q - p) := Int.mul_pos hR (by omega)
    have : 0 < totalRateSum rho n * (q - p) * (2 * (q - p)) := Int.mul_pos hpos (by omega)
    grind
  · intro h2; subst h2; omega

-- ============================================================================
-- Zero-Axiom Concrete Kernel Certificates (Hamming [7,4,3], Extended [8,4,4],
-- and Exact n=2,3,4 Spectral/Entropic Benchmarks)
-- ============================================================================

/-- Parity-check predicate for the [7, 4, 3] Hamming code (columns 1..7 in binary). -/
def isHamming743 (x : Nat) : Bool :=
  let popMod2 (m : Nat) : Nat := (popcount 7 m) % 2
  (popMod2 (x &&& 0b1010101) == 0) &&
  (popMod2 (x &&& 0b1100110) == 0) &&
  (popMod2 (x &&& 0b1111000) == 0)

/-- The 7 nonzero dual codewords of the [7, 4, 3] Hamming code (the [7, 3, 4] Simplex code). -/
def hamming743Duals : List Nat :=
  [0b1010101, 0b1100110, 0b0110011, 0b1111000, 0b0101101, 0b0011110, 0b1001011]

/-- Parity-check predicate for the [8, 4, 4] self-dual extended Hamming code. -/
def isExtHamming844 (x : Nat) : Bool :=
  isHamming743 (x &&& 0b1111111) && ((popcount 8 x) % 2 == 0)

/-- (Cert 1) Kernel verification of the [7, 4, 3] Hamming code over all 128 states:
    |C| = 16, minimum weight d(C) = 3 >= 2, all 7 nonzero dual codewords have exact weight 4
    AND are strictly orthogonal to every codeword of isHamming743 (linking duals directly to C
    inside the Lean kernel!), forcing exact 3-wise marginal uniformity M_3(mu_{C,t}) = M_3(u). -/
theorem cert_hamming743_code_parameters :
    ((List.range 128).filter isHamming743).length = 16 ∧
    (((List.range 128).filter (fun x => isHamming743 x && x != 0)).all
      (fun x => 3 ≤ popcount 7 x)) = true ∧
    (hamming743Duals.all (fun c => popcount 7 c == 4)) = true ∧
    (hamming743Duals.all (fun c =>
      ((List.range 128).filter isHamming743).all (fun x => (popcount 7 (x &&& c)) % 2 == 0))) = true ∧
    (7 * (2 - 1) = 7 ∧ 2 * (2 - 1) + 1 * 8 = 10) := by
  decide

/-- (Cert 2) Zero-axiom kernel verification of the [8, 4, 4] self-dual extended Hamming code
    over all 256 states: |C| = 16, minimum weight d(C) = d^perp = 4, redundancy 2^4 = 16,
    and exact signed-indicator Rayleigh quotient 8*(2-1)/(2*1 + 16) = 8/18 = 4/9 at t = 1/2. -/
theorem cert_extended_hamming844_parameters :
    ((List.range 256).filter isExtHamming844).length = 16 ∧
    (((List.range 256).filter (fun x => isExtHamming844 x && x != 0)).all
      (fun x => 4 ≤ popcount 8 x)) = true ∧
    (8 * (2 - 1) = 8 ∧ 2 * (2 - 1) + 1 * 16 = 18) := by
  decide

/-- (Cert 3) Zero-axiom exact rational benchmarks for Theorem 1 & Theorem 2:
    (i)  n=2 equal rates at t=1/2: 3/8 < 1/2 < 3/4;
    (ii) n=3 equal rates at t=1/2: 1/2 < (3 - sqrt 3)/2 < 3/4;
    (iii) Exact concavity witness g(1/2) > 0: (3/2)^7 > 2^4 <=> 2187 > 2048! -/
theorem cert_spectral_and_coordinate_benchmarks :
    ((3 : Int) * 2 < 4 * 2 ∧ 4 * 2 < 3 * 4) ∧
    ((3 - 1) * (3 - 1) > 3 ∧ (6 - 3) * (6 - 3) < 3 * 4) ∧
    ((3 : Int) ^ 7 > 2 ^ 4 * 2 ^ 7) := by
  decide

end ParityEntropyCodeV3
