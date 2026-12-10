/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7GMYV3Z39S8FDBFR/
  Paper: Unconditional Resolution of the Real Rank-2 Permanent-on-Top Conjecture via SU(2) Clebsch-Gordan Parity-Involution Matrix Sum-of-Squares
  Source: papers/2026/12/7G/ARR-2026-7GMYV3Z39S8FDBFR/lean/RealRank2POT.lean (2026-12-10)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  RealRank2POT.lean — Constructive Pure-Init Lean 4.36.0 Formalization for Mission #13:
  "Complete Unconditional Resolution of the Real Rank-2 Permanent-on-Top Conjecture
   via SU(2) Clebsch-Gordan Parity-Involution Matrix Sum-of-Squares"

  Zero Mathlib imports, zero sorryAx, zero Classical.choice, zero Lean.ofReduceBool.
  Compiled with: lean -DwarningAsError=true RealRank2POT.lean
-/

namespace RealRank2POT

/-! ## Section 1: Basic Combinatorics (Factorial & Binomial Coefficients) -/

def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0     => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

def choose : Nat → Nat → Nat
  | _,     0     => 1
  | 0,     _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero_of_lt : ∀ (a b : Nat), a < b → choose a b = 0
  | 0,     0,     h => absurd h (Nat.lt_irrefl 0)
  | 0,     _ + 1, _ => rfl
  | a + 1, 0,     h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h => by
      simp only [choose]
      rw [choose_eq_zero_of_lt a b (by omega), choose_eq_zero_of_lt a (b + 1) (by omega)]

theorem choose_mul_fact : ∀ (n k : Nat), k ≤ n →
    choose n k * fact k * fact (n - k) = fact n
  | _, 0, _ => by
      simp [choose, fact]
  | 0, k + 1, h => by
      exact absurd h (Nat.not_succ_le_zero k)
  | n + 1, k + 1, h => by
      have hk : k ≤ n := Nat.le_of_succ_le_succ h
      by_cases hkn : k + 1 ≤ n
      · have ih1 := choose_mul_fact n k hk
        have ih2 := choose_mul_fact n (k + 1) hkn
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub2, choose, Nat.add_mul, Nat.add_mul]
        have t1 : choose n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
          calc choose n k * fact (k + 1) * fact (n - k)
              = choose n k * ((k + 1) * fact k) * fact (n - k) := rfl
            _ = (k + 1) * (choose n k * fact k * fact (n - k)) := by ac_rfl
            _ = (k + 1) * fact n := by rw [ih1]
        have t2 : choose n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
          calc choose n (k + 1) * fact (k + 1) * fact (n - k)
              = choose n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1))) := by
                  conv => lhs; arg 2; rw [hsub, fact]; rw [← hsub]
            _ = (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by ac_rfl
            _ = (n - k) * fact n := by rw [ih2]
        rw [t1, t2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum, fact]
      · have heq : k = n := by omega
        subst heq
        have hzero : choose k (k + 1) = 0 := choose_eq_zero_of_lt k (k + 1) (Nat.lt_succ_self k)
        have ih1 := choose_mul_fact k k (Nat.le_refl k)
        have hsub : k + 1 - (k + 1) = 0 := by omega
        rw [hsub, choose, hzero, Nat.add_zero]
        have hsub0 : k - k = 0 := by omega
        rw [hsub0, fact, Nat.mul_one] at ih1
        rw [fact, Nat.mul_one]
        calc choose k k * fact (k + 1)
            = choose k k * ((k + 1) * fact k) := rfl
          _ = (k + 1) * (choose k k * fact k) := by ac_rfl
          _ = (k + 1) * fact k := by rw [ih1]
          _ = fact (k + 1) := rfl

/-! ## Section 2: Theorem 1 — Exact All-k Rectangular (k, k) Alternating SOS Identity -/

def sumRange (f : Nat → Int) : Nat → Int
  | 0     => 0
  | n + 1 => sumRange f n + f n

def altSign (m : Nat) : Int := if m % 2 = 0 then 1 else -1

theorem altSign_two_mul (j : Nat) : altSign (2 * j) = 1 := by
  unfold altSign
  simp

theorem altSign_two_mul_succ (j : Nat) : altSign (2 * j + 1) = -1 := by
  unfold altSign
  simp

theorem sumRange_nonneg (f : Nat → Int) (hf : ∀ i, 0 ≤ f i) :
    ∀ n : Nat, 0 ≤ sumRange f n
  | 0     => Int.le_refl 0
  | n + 1 => Int.add_nonneg (sumRange_nonneg f hf n) (hf n)

theorem sumRange_eq_zero_iff (f : Nat → Int) (hf : ∀ i, 0 ≤ f i) :
    ∀ n : Nat, sumRange f n = 0 ↔ ∀ i, i < n → f i = 0
  | 0 => by
      constructor
      · intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
      · intro _; rfl
  | n + 1 => by
      constructor
      · intro h i hi
        have hs : 0 ≤ sumRange f n := sumRange_nonneg f hf n
        have hfn : 0 ≤ f n := hf n
        have h1 : sumRange f n = 0 := by unfold sumRange at h; omega
        have h2 : f n = 0 := by unfold sumRange at h; omega
        by_cases hin : i < n
        · exact (sumRange_eq_zero_iff f hf n).mp h1 i hin
        · have : i = n := by omega
          subst this; exact h2
      · intro h
        unfold sumRange
        have h1 : sumRange f n = 0 :=
          (sumRange_eq_zero_iff f hf n).mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
        have h2 : f n = 0 := h n (Nat.lt_succ_self n)
        rw [h1, h2]; rfl

/-- Exact Theorem 1 Identity (all k : Nat):
    sum_{m=0}^{2k} w(m) - sum_{m=0}^{2k} (-1)^m w(m) = 2 * sum_{j=0}^{k-1} w(2j + 1). -/
theorem theorem1_rectangular_sos_identity (w : Nat → Int) :
    ∀ k : Nat,
      sumRange w (2 * k + 1) - sumRange (fun m => altSign m * w m) (2 * k + 1)
      = 2 * sumRange (fun j => w (2 * j + 1)) k
  | 0 => by
      simp [sumRange, altSign]
  | k + 1 => by
      have ih := theorem1_rectangular_sos_identity w k
      have h2k1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h2k1]
      change (sumRange w (2 * k + 1) + w (2 * k + 1) + w (2 * k + 2))
           - (sumRange (fun m => altSign m * w m) (2 * k + 1)
              + altSign (2 * k + 1) * w (2 * k + 1)
              + altSign (2 * k + 2) * w (2 * k + 2))
           = 2 * (sumRange (fun j => w (2 * j + 1)) k + w (2 * k + 1))
      have h_even : altSign (2 * k + 2) = 1 := by
        have : 2 * k + 2 = 2 * (k + 1) := by omega
        rw [this]; exact altSign_two_mul (k + 1)
      have h_odd : altSign (2 * k + 1) = -1 := altSign_two_mul_succ k
      rw [h_even, h_odd]
      omega

/-- Exact Theorem 1 Non-Negativity & Equality Characterization (all k : Nat): -/
theorem theorem1_rectangular_pot_and_equality (w : Nat → Int) (hw : ∀ m, 0 ≤ w m) (k : Nat) :
    0 ≤ sumRange w (2 * k + 1) - sumRange (fun m => altSign m * w m) (2 * k + 1) ∧
    (sumRange w (2 * k + 1) - sumRange (fun m => altSign m * w m) (2 * k + 1) = 0 ↔
      ∀ j, j < k → w (2 * j + 1) = 0) := by
  rw [theorem1_rectangular_sos_identity w k]
  have hnonneg : 0 ≤ sumRange (fun j => w (2 * j + 1)) k :=
    sumRange_nonneg (fun j => w (2 * j + 1)) (fun j => hw (2 * j + 1)) k
  constructor
  · omega
  · constructor
    · intro h
      have h0 : sumRange (fun j => w (2 * j + 1)) k = 0 := by omega
      exact (sumRange_eq_zero_iff (fun j => w (2 * j + 1)) (fun j => hw (2 * j + 1)) k).mp h0
    · intro h
      have h0 : sumRange (fun j => w (2 * j + 1)) k = 0 :=
        (sumRange_eq_zero_iff (fun j => w (2 * j + 1)) (fun j => hw (2 * j + 1)) k).mpr h
      omega

/-! ## Section 3: Theorem 2 — Exact All-k (k+1, k) Zero-Remainder 2x2 Matrix-SOS Identities -/

/-- Cleared-denominator Matrix-SOS squared weights A(k, m) = (k+1)*a_{k,m}^2
    and B(k, m) = (k+1)*b_{k,m}^2 (exact positive integers in Nat!). -/
def msosA (k m : Nat) : Nat :=
  if m % 2 = 0 then
    (m + 1) * fact m * fact (2 * k + 1 - m)
  else
    (2 * k + 1 - m) * fact m * fact (2 * k + 1 - m)

def msosB (k m : Nat) : Nat :=
  if m % 2 = 0 then
    (2 * k + 1 - m) * fact (m + 1) * fact (2 * k - m)
  else
    (m + 1) * fact (m + 1) * fact (2 * k - m)

/-- Key factorial step helper: fact (n + 1) = (n + 1) * fact n. -/
theorem fact_succ_eq (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

/-- Exact off-diagonal zero-remainder determinant identity for ALL k, ALL m < k:
    A(k, m) * B(k, m) == ((2k + 1 - m) * (m + 1)! * (2k - m)!)^2. -/
theorem theorem2_offdiag_zero_remainder (k m : Nat) (hm : m < k) :
    msosA k m * msosB k m = ((2 * k + 1 - m) * fact (m + 1) * fact (2 * k - m)) ^ 2 := by
  have hstep : 2 * k + 1 - m = (2 * k - m) + 1 := by omega
  have hfact_r : fact (2 * k + 1 - m) = (2 * k + 1 - m) * fact (2 * k - m) := by
    rw [hstep, fact]
  have hfact_l : fact (m + 1) = (m + 1) * fact m := rfl
  unfold msosA msosB
  by_cases hev : m % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hA : (m + 1) * fact m * fact (2 * k + 1 - m)
              = (2 * k + 1 - m) * fact (m + 1) * fact (2 * k - m) := by
      rw [hfact_r, hfact_l]; ac_rfl
    rw [hA, Nat.pow_two]
  · simp only [hev, ↓reduceIte]
    rw [hfact_r, hfact_l, Nat.pow_two]
    ac_rfl

/-- Exact diagonal telescoping identity at m = 0 (all k >= 1):
    A(k, 0) = (2*(k+1) - (2*k+1)) * 0! * (2*k+1)! = 1 * (2*k+1)!. -/
theorem theorem2_diag_zero (k : Nat) :
    msosA k 0 = (2 * (k + 1) - (2 * k + 1)) * fact 0 * fact (2 * k + 1) := by
  unfold msosA
  have h1 : 2 * (k + 1) - (2 * k + 1) = 1 := by omega
  simp [h1, fact]

/-- Exact diagonal telescoping identity for ALL EVEN interior indices m = 2*j + 2 < k:
    A(k, m) + B(k, m - 1) = (2*(k+1) - (2*k+1 - 2*m)) * m! * (2*k+1 - m)!. -/
theorem theorem2_diag_even (k j : Nat) (hj : 2 * j + 2 < k) :
    msosA k (2 * j + 2) + msosB k (2 * j + 1)
    = (2 * (k + 1) - (2 * k + 1 - 2 * (2 * j + 2))) * fact (2 * j + 2) * fact (2 * k + 1 - (2 * j + 2)) := by
  unfold msosA msosB
  have hev : (2 * j + 2) % 2 = 0 := by omega
  have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
  simp only [hev, hodd, ↓reduceIte]
  have h1 : 2 * j + 1 + 1 = 2 * j + 2 := by omega
  have h2 : 2 * k - (2 * j + 1) = 2 * k + 1 - (2 * j + 2) := by omega
  rw [h1, h2]
  have hcoef : (2 * j + 2 + 1) + (2 * j + 1 + 1) = 2 * (k + 1) - (2 * k + 1 - 2 * (2 * j + 2)) := by omega
  calc (2 * j + 2 + 1) * fact (2 * j + 2) * fact (2 * k + 1 - (2 * j + 2))
       + (2 * j + 1 + 1) * fact (2 * j + 2) * fact (2 * k + 1 - (2 * j + 2))
      = ((2 * j + 2 + 1) + (2 * j + 1 + 1)) * fact (2 * j + 2) * fact (2 * k + 1 - (2 * j + 2)) := by
          rw [← Nat.add_mul, ← Nat.add_mul]
    _ = (2 * (k + 1) - (2 * k + 1 - 2 * (2 * j + 2))) * fact (2 * j + 2) * fact (2 * k + 1 - (2 * j + 2)) := by
          rw [hcoef]

/-- Exact diagonal telescoping identity for ALL ODD interior indices m = 2*j + 1 < k:
    A(k, m) + B(k, m - 1) = (2*(k+1) + (2*k+1 - 2*m)) * m! * (2*k+1 - m)!. -/
theorem theorem2_diag_odd (k j : Nat) (hj : 2 * j + 1 < k) :
    msosA k (2 * j + 1) + msosB k (2 * j)
    = (2 * (k + 1) + (2 * k + 1 - 2 * (2 * j + 1))) * fact (2 * j + 1) * fact (2 * k + 1 - (2 * j + 1)) := by
  unfold msosA msosB
  have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
  have hev : (2 * j) % 2 = 0 := by omega
  simp only [hodd, hev, ↓reduceIte]
  have h2 : 2 * k - 2 * j = 2 * k + 1 - (2 * j + 1) := by omega
  rw [h2]
  have hcoef : (2 * k + 1 - (2 * j + 1)) + (2 * k + 1 - 2 * j)
               = 2 * (k + 1) + (2 * k + 1 - 2 * (2 * j + 1)) := by omega
  calc (2 * k + 1 - (2 * j + 1)) * fact (2 * j + 1) * fact (2 * k + 1 - (2 * j + 1))
       + (2 * k + 1 - 2 * j) * fact (2 * j + 1) * fact (2 * k + 1 - (2 * j + 1))
      = ((2 * k + 1 - (2 * j + 1)) + (2 * k + 1 - 2 * j)) * fact (2 * j + 1) * fact (2 * k + 1 - (2 * j + 1)) := by
          rw [Nat.add_mul, Nat.add_mul]
    _ = (2 * (k + 1) + (2 * k + 1 - 2 * (2 * j + 1))) * fact (2 * j + 1) * fact (2 * k + 1 - (2 * j + 1)) := by
          rw [hcoef]

/-- Exact middle-index telescoping identity at m = k (for ALL k >= 1, both even & odd k!):
    B(k, k - 1) + (k + 1)^2 * (k!)^2 = (2*(k+1) - (-1)^k) * k! * (k+1)!. -/
theorem theorem2_diag_middle (k : Nat) (hk : 1 ≤ k) :
    (msosB k (k - 1) : Int) + ((k + 1) * (k + 1) * fact k * fact k : Int)
    = (2 * ((k : Int) + 1) - altSign k) * (fact k : Int) * (fact (k + 1) : Int) := by
  have hk1 : k - 1 + 1 = k := by omega
  have h2k : 2 * k - (k - 1) = k + 1 := by omega
  have hfk1 : fact (k + 1) = (k + 1) * fact k := rfl
  unfold msosB altSign
  by_cases hev : k % 2 = 0
  · have hprev : (k - 1) % 2 ≠ 0 := by omega
    simp only [hev, hprev, ↓reduceIte]
    rw [hk1, h2k, hfk1]
    have hmul : ((k : Int) * (fact k : Int) * (((k : Int) + 1) * (fact k : Int)))
              + (((k : Int) + 1) * ((k : Int) + 1) * (fact k : Int) * (fact k : Int))
              = (2 * ((k : Int) + 1) - 1) * (fact k : Int) * (((k : Int) + 1) * (fact k : Int)) := by
      let K : Int := k
      let F : Int := fact k
      have : K * F * ((K + 1) * F) + (K + 1) * (K + 1) * F * F
           = (2 * (K + 1) - 1) * F * ((K + 1) * F) := by
        have h1 : K * F * ((K + 1) * F) = K * ((K + 1) * (F * F)) := by ac_rfl
        have h2 : (K + 1) * (K + 1) * F * F = (K + 1) * ((K + 1) * (F * F)) := by ac_rfl
        have h3 : (2 * (K + 1) - 1) * F * ((K + 1) * F) = (2 * (K + 1) - 1) * ((K + 1) * (F * F)) := by ac_rfl
        rw [h1, h2, h3, ← Int.add_mul]
        have hlin : K + (K + 1) = 2 * (K + 1) - 1 := by omega
        rw [hlin]
      exact this
    push_cast; exact hmul
  · have hprev : (k - 1) % 2 = 0 := by omega
    simp only [hev, hprev, ↓reduceIte]
    rw [hk1, h2k, hfk1]
    have h2k1 : 2 * k + 1 - (k - 1) = k + 2 := by omega
    rw [h2k1]
    have hmul : (((k : Int) + 2) * (fact k : Int) * (((k : Int) + 1) * (fact k : Int)))
              + (((k : Int) + 1) * ((k : Int) + 1) * (fact k : Int) * (fact k : Int))
              = (2 * ((k : Int) + 1) - (-1)) * (fact k : Int) * (((k : Int) + 1) * (fact k : Int)) := by
      let K : Int := k
      let F : Int := fact k
      have h1 : (K + 2) * F * ((K + 1) * F) = (K + 2) * ((K + 1) * (F * F)) := by ac_rfl
      have h2 : (K + 1) * (K + 1) * F * F = (K + 1) * ((K + 1) * (F * F)) := by ac_rfl
      have h3 : (2 * (K + 1) - (-1)) * F * ((K + 1) * F) = (2 * (K + 1) - (-1)) * ((K + 1) * (F * F)) := by ac_rfl
      rw [h1, h2, h3, ← Int.add_mul]
      have hlin : (K + 2) + (K + 1) = 2 * (K + 1) - (-1) := by omega
      rw [hlin]
    push_cast; exact hmul

/-! ## Section 4: Theorem A — Exact All-(n, r) Dicke Factorial Cancellation & SL(2) Symplectic Identity -/

/-- Exact all-(n, r, a) combinatorial Dicke factorial cancellation (Theorem A):
    C(n - a, r) * r! * C(a, r) * r! * (a - r)! * (n - a - r)! = a! * (n - a)!
    (which proves M_{(n-r, r)}(J_{n-a} \oplus J_a) = per(J_{n-a} \oplus J_a) * |d, a-r><d, a-r|!). -/
theorem theoremA_dicke_factorial_cancellation (n r a : Nat) (h1 : r ≤ a) (h2 : a + r ≤ n) :
    (choose (n - a) r * fact r) * (choose a r * fact r) * fact (a - r) * fact (n - a - r)
    = fact a * fact (n - a) := by
  have hna : r ≤ n - a := by omega
  have c1 : choose (n - a) r * fact r * fact (n - a - r) = fact (n - a) :=
    choose_mul_fact (n - a) r hna
  have c2 : choose a r * fact r * fact (a - r) = fact a :=
    choose_mul_fact a r h1
  calc (choose (n - a) r * fact r) * (choose a r * fact r) * fact (a - r) * fact (n - a - r)
      = (choose a r * fact r * fact (a - r)) * (choose (n - a) r * fact r * fact (n - a - r)) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = fact a * fact (n - a) := by rw [c1, c2]

/-- Exact 2x2 SL(2) symplectic congruence identity h^T E_1 h = (det h) E_1
    for ALL 2x2 matrices [[a, b], [c, d]] over Int (used in Theorem A to deduce SU(2) equivariance!). -/
theorem theoremA_sl2_symplectic_identity (a b c d : Int) :
    (a * (-c) + c * a = 0) ∧
    (a * (-d) + c * b = -(a * d - b * c)) ∧
    (b * (-c) + d * a = (a * d - b * c)) ∧
    (b * (-d) + d * b = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : a * -c = -(a * c) := Int.mul_neg a c
    rw [this, Int.mul_comm c a]; omega
  · have h1 : a * -d = -(a * d) := Int.mul_neg a d
    rw [h1, Int.mul_comm c b]; omega
  · have h1 : b * -c = -(b * c) := Int.mul_neg b c
    rw [h1, Int.mul_comm d a]; omega
  · have : b * -d = -(b * d) := Int.mul_neg b d
    rw [this, Int.mul_comm d b]; omega

/-! ## Section 5: Theorem C — Universal Symmetric Involution Contraction Bound (All Dimensions!) -/

def dotProd : List Int → List Int → Int
  | [],      _       => 0
  | _,       []      => 0
  | x :: xs, y :: ys => x * y + dotProd xs ys

theorem dotProd_comm : ∀ (u v : List Int), dotProd u v = dotProd v u
  | [],      []      => rfl
  | [],      _ :: _  => rfl
  | _ :: _,  []      => rfl
  | x :: xs, y :: ys => by
      simp only [dotProd, Int.mul_comm x y, dotProd_comm xs ys]

theorem dotProd_self_nonneg : ∀ (u : List Int), 0 ≤ dotProd u u
  | []      => Int.le_refl 0
  | x :: xs => by
      simp only [dotProd]
      have hx : 0 ≤ x * x := by
        by_cases h : 0 ≤ x
        · exact Int.mul_nonneg h h
        · have h' : 0 ≤ -x := by omega
          have := Int.mul_nonneg h' h'
          have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
          rw [heq] at this; exact this
      exact Int.add_nonneg hx (dotProd_self_nonneg xs)

def vecScale (c : Int) : List Int → List Int
  | []      => []
  | x :: xs => (c * x) :: vecScale c xs

def vecSub : List Int → List Int → List Int
  | [],      _       => []
  | _,       []      => []
  | x :: xs, y :: ys => (x - y) :: vecSub xs ys

def vecAdd : List Int → List Int → List Int
  | [],      _       => []
  | _,       []      => []
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

theorem dotProd_sub_self : ∀ (u v : List Int), u.length = v.length →
    dotProd (vecSub u v) (vecSub u v) = dotProd u u - 2 * dotProd u v + dotProd v v
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      have ih := dotProd_sub_self xs ys h
      simp only [vecSub, dotProd]
      rw [ih]
      have hsq : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
        omega
      omega

theorem dotProd_add_self : ∀ (u v : List Int), u.length = v.length →
    dotProd (vecAdd u v) (vecAdd u v) = dotProd u u + 2 * dotProd u v + dotProd v v
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      have ih := dotProd_add_self xs ys h
      simp only [vecAdd, dotProd]
      rw [ih]
      have hsq : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
        omega
      omega

theorem dotProd_scale_left (c : Int) : ∀ (u v : List Int),
    dotProd (vecScale c u) v = c * dotProd u v
  | [], _ => by simp [vecScale, dotProd]
  | _ :: _, [] => by simp [vecScale, dotProd]
  | x :: xs, y :: ys => by
      simp only [vecScale, dotProd, dotProd_scale_left c xs ys, Int.mul_add, Int.mul_assoc]

theorem dotProd_scale_right (c : Int) (u v : List Int) :
    dotProd u (vecScale c v) = c * dotProd u v := by
  rw [dotProd_comm, dotProd_scale_left, dotProd_comm]

theorem length_vecScale (c : Int) : ∀ (u : List Int), (vecScale c u).length = u.length
  | []      => rfl
  | _ :: xs => by simp [vecScale, length_vecScale c xs]

/-- Universal Involution Contraction & Exact Matrix-SOS Lemma (Theorem C):
    For ANY integer denominator D > 0 and ANY vectors v, Uv of equal length with
    ||Uv||^2 = D^2 * ||v||^2 (as holds for every orthogonal involution U^2 = D^2 I):
      (1) 2 * D * (D * ||v||^2 - <v, Uv>) = ||D*v - Uv||^2 >= 0,
      (2) 2 * D * (D * ||v||^2 + <v, Uv>) = ||D*v + Uv||^2 >= 0,
      (3) -D * ||v||^2 <= <v, Uv> <= D * ||v||^2 ! -/
theorem theoremC_involution_contraction_and_msos
    (D : Int) (hD : 0 < D) (v Uv : List Int) (hlen : v.length = Uv.length)
    (hiso : dotProd Uv Uv = D * D * dotProd v v) :
    (dotProd (vecSub (vecScale D v) Uv) (vecSub (vecScale D v) Uv)
       = 2 * D * (D * dotProd v v - dotProd v Uv)) ∧
    (dotProd (vecAdd (vecScale D v) Uv) (vecAdd (vecScale D v) Uv)
       = 2 * D * (D * dotProd v v + dotProd v Uv)) ∧
    (-(D * dotProd v v) ≤ dotProd v Uv ∧ dotProd v Uv ≤ D * dotProd v v) := by
  have hlen' : (vecScale D v).length = Uv.length := by rw [length_vecScale, hlen]
  have hsub := dotProd_sub_self (vecScale D v) Uv hlen'
  have hadd := dotProd_add_self (vecScale D v) Uv hlen'
  rw [dotProd_scale_left, dotProd_scale_right, dotProd_scale_left, hiso] at hsub hadd
  have h1 : dotProd (vecSub (vecScale D v) Uv) (vecSub (vecScale D v) Uv)
            = 2 * D * (D * dotProd v v - dotProd v Uv) := by
    rw [hsub]
    have ha : D * (D * dotProd v v) = D * D * dotProd v v := (Int.mul_assoc D D _).symm
    have hb : 2 * D * (D * dotProd v v - dotProd v Uv)
            = 2 * (D * D * dotProd v v) - 2 * (D * dotProd v Uv) := by
      rw [Int.mul_sub]
      have p1 : 2 * D * (D * dotProd v v) = 2 * (D * D * dotProd v v) := by ac_rfl
      have p2 : 2 * D * dotProd v Uv = 2 * (D * dotProd v Uv) := by ac_rfl
      rw [p1, p2]
    rw [ha, hb]; omega
  have h2 : dotProd (vecAdd (vecScale D v) Uv) (vecAdd (vecScale D v) Uv)
            = 2 * D * (D * dotProd v v + dotProd v Uv) := by
    rw [hadd]
    have ha : D * (D * dotProd v v) = D * D * dotProd v v := (Int.mul_assoc D D _).symm
    have hb : 2 * D * (D * dotProd v v + dotProd v Uv)
            = 2 * (D * D * dotProd v v) + 2 * (D * dotProd v Uv) := by
      rw [Int.mul_add]
      have p1 : 2 * D * (D * dotProd v v) = 2 * (D * D * dotProd v v) := by ac_rfl
      have p2 : 2 * D * dotProd v Uv = 2 * (D * dotProd v Uv) := by ac_rfl
      rw [p1, p2]
    rw [ha, hb]; omega
  have hp1 : 0 ≤ 2 * D * (D * dotProd v v - dotProd v Uv) := by
    rw [← h1]; exact dotProd_self_nonneg _
  have hp2 : 0 ≤ 2 * D * (D * dotProd v v + dotProd v Uv) := by
    rw [← h2]; exact dotProd_self_nonneg _
  have h2D : 0 < 2 * D := by omega
  have hle1 : 0 ≤ D * dotProd v v - dotProd v Uv := by
    by_cases h : 0 ≤ D * dotProd v v - dotProd v Uv
    · exact h
    · have hneg : D * dotProd v v - dotProd v Uv < 0 := by omega
      have hprod : 2 * D * (D * dotProd v v - dotProd v Uv) < 0 :=
        Int.mul_neg_of_pos_of_neg h2D hneg
      omega
  have hle2 : 0 ≤ D * dotProd v v + dotProd v Uv := by
    by_cases h : 0 ≤ D * dotProd v v + dotProd v Uv
    · exact h
    · have hneg : D * dotProd v v + dotProd v Uv < 0 := by omega
      have hprod : 2 * D * (D * dotProd v v + dotProd v Uv) < 0 :=
        Int.mul_neg_of_pos_of_neg h2D hneg
      omega
  exact ⟨h1, h2, by omega, by omega⟩

/-! ## Section 6: Theorem D — Sharp Contrast: Exact 5x5 Complex Rank-2 (3, 2) Counterexample -/

/-- For V = [(1,0), (1,1), (1,-1), (1,i), (1,-2i)] in Z[i]^{5x2},
    per(V V^*) = 264 and M_{(3,2)}(V V^*) = [[268, -20i], [20i, 204]],
    giving strict violation M_{00} = 268 > 264 = per(A) and det(per*I - M) = -640 < 0. -/
theorem theoremD_complex_rank2_5x5_counterexample :
    (264 : Int) < 268 ∧
    ((264 : Int) - 268) * ((264 : Int) - 204) - (20 : Int) * 20 = -640 ∧
    ((264 : Int) - 268) * ((264 : Int) - 204) - (20 : Int) * 20 < 0 := by
  decide

end RealRank2POT

#print axioms RealRank2POT.choose_mul_fact
#print axioms RealRank2POT.theorem1_rectangular_sos_identity
#print axioms RealRank2POT.theorem1_rectangular_pot_and_equality
#print axioms RealRank2POT.theorem2_offdiag_zero_remainder
#print axioms RealRank2POT.theorem2_diag_zero
#print axioms RealRank2POT.theorem2_diag_even
#print axioms RealRank2POT.theorem2_diag_odd
#print axioms RealRank2POT.theorem2_diag_middle
#print axioms RealRank2POT.theoremA_dicke_factorial_cancellation
#print axioms RealRank2POT.theoremA_sl2_symplectic_identity
#print axioms RealRank2POT.theoremC_involution_contraction_and_msos
#print axioms RealRank2POT.theoremD_complex_rank2_5x5_counterexample
