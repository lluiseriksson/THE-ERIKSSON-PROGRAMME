/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1YRXXBV6FP8XQS2K/
  Paper: The smallest limit point of the norms of idempotent Schur multipliers is 4/pi
  Source: papers/2026/12/1Y/ARR-2026-1YRXXBV6FP8XQS2K/src/lean/YM287.lean (2026-12-13)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM-287 Lean layer (Lean 4.36.0, Init only, no Mathlib).

  The smallest limit point of the norms of idempotent Schur multipliers is 4/pi
  (positive answer to Levene's Question 4.8, New York J. Math. 20 (2014)).

  Contents.
  (1) Exact certificates for the three excluded patterns of Proposition 2.4.  A test matrix
      X = Y/d with integer Y is checked to satisfy Y^T Y = d^2 I (so X has orthonormal
      columns) and the integer inequality 333^2 |(A o Y) y|^2 > 424^2 d^2 |y|^2, which says
      ||A||_S >= |(A o X) y| / |y| > 424/333.  (That 424/333 > 4/pi is the rational
      inequality pi > 1332/424, checked in layers (a) and (b).)
        * C6 = J3 - I3 with Y = 2J - 3I, d = 3, y = (1,1,1): value 16/9.
        * the spider [1; I7] with Y = [3 1^T; 8I - J], d = 8, y = 1: value 7/4;
          also n = 14 (d = 15).
        * the half graph T4 with the Cayley matrix Y, d = 21, y = (2,2,3,3).
  (2) The four homogeneous patterns of Lemma 3.1 (general theorems for all indices):
      pat b c i j = (if j < i then b else if i = j then !b else c) is the identity,
      J - I, the upper triangle or the strict lower triangle.
  (3) Lemma 3.2 (finite facts, kernel checked): J7 - I7 contains J3 - I3, T7 contains T4,
      the strict lower 7x7 triangle contains the transpose of T4, and an all-ones row over
      I7 is the spider [1; I7].
  (4) Counting lemmas used in Lemma 3.1 and Theorem 4.3 (general): the halving chain
      (if every step keeps at least half of the family then after i steps the family has at
      least N / 2^i members), pigeonhole for bits, and geometric domination of BFS layers.
-/

namespace YM287

/-! ## 1. Integer matrix helpers -/

def dotL : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

def col (M : List (List Int)) (j : Nat) : List Int := M.map (fun r => r.getD j 0)

def transposeL (M : List (List Int)) : List (List Int) :=
  (List.range ((M.headD []).length)).map (col M)

def matmulL (A B : List (List Int)) : List (List Int) :=
  A.map (fun r => (List.range ((B.headD []).length)).map (fun j => dotL r (col B j)))

def gram (Y : List (List Int)) : List (List Int) := matmulL (transposeL Y) Y

def scalarId (n : Nat) (s : Int) : List (List Int) :=
  (List.range n).map (fun i => (List.range n).map (fun j => if i = j then s else 0))

def schurL (A Y : List (List Int)) : List (List Int) :=
  List.zipWith (List.zipWith (· * ·)) A Y

def matvecL (A : List (List Int)) (y : List Int) : List Int := A.map (fun r => dotL r y)

def eqL : List Int → List Int → Bool
  | a :: as, b :: bs => decide (a = b) && eqL as bs
  | [], [] => true
  | _, _ => false

def eqLL : List (List Int) → List (List Int) → Bool
  | a :: as, b :: bs => eqL a b && eqLL as bs
  | [], [] => true
  | _, _ => false

/-- the certificate check: Y^T Y = d^2 I and 333^2 |(A o Y) y|^2 > 424^2 d^2 |y|^2 -/
def certOK (A Y : List (List Int)) (d : Int) (y : List Int) : Bool :=
  let n := (Y.headD []).length
  let z := matvecL (schurL A Y) y
  eqLL (gram Y) (scalarId n (d * d)) && decide (333 * 333 * dotL z z > 424 * 424 * (d * d) * dotL y y)

/-- exact value numerator and denominator: |(A o Y) y|^2 and d^2 |y|^2 -/
def certVal (A Y : List (List Int)) (d : Int) (y : List Int) : Int × Int :=
  let z := matvecL (schurL A Y) y
  (dotL z z, d * d * dotL y y)

/-! ## 2. Patterns -/

def ofBool (f : Nat → Nat → Bool) (m n : Nat) : List (List Int) :=
  (List.range m).map (fun i => (List.range n).map (fun j => if f i j then 1 else 0))

def jmiF (i j : Nat) : Bool := decide (i ≠ j)
def triF (i j : Nat) : Bool := decide (i ≤ j)
def slF (i j : Nat) : Bool := decide (j < i)
def idF (i j : Nat) : Bool := decide (i = j)
/-- spider [1; I_n]: row 0 is all ones, row i+1 is e_i -/
def spF (i j : Nat) : Bool := decide (i = 0 ∨ i = j + 1)

def C6 : List (List Int) := ofBool jmiF 3 3
def T4 : List (List Int) := ofBool triF 4 4
def spider (n : Nat) : List (List Int) := ofBool spF (n + 1) n

/-! ## 3. Certificates -/

def Y_C6 : List (List Int) := [[-1, 2, 2], [2, -1, 2], [2, 2, -1]]

/-- spider test matrix scaled by d = n + 1, with n + 2 = k^2: row 0 is k, block (n+1) I - J -/
def Y_spider (n k : Nat) : List (List Int) :=
  (List.range (n + 1)).map (fun i => (List.range n).map (fun j =>
    if i = 0 then (k : Int) else if i = j + 1 then (n : Int) else -1))

def Y_T4 : List (List Int) :=
  [[17, 6, 10, 4], [-10, 15, 4, 10], [-6, -12, 15, 6], [4, -6, -10, 17]]

theorem C6_cert : certOK C6 Y_C6 3 [1, 1, 1] = true := by decide
theorem C6_value : certVal C6 Y_C6 3 [1, 1, 1] = (48, 27) := by decide
theorem spider7_cert : certOK (spider 7) (Y_spider 7 3) 8 (List.replicate 7 1) = true := by
  decide
theorem spider7_value : certVal (spider 7) (Y_spider 7 3) 8 (List.replicate 7 1) = (784, 448) := by
  decide
theorem spider14_cert : certOK (spider 14) (Y_spider 14 4) 15 (List.replicate 14 1) = true := by
  decide
theorem T4_cert : certOK T4 Y_T4 21 [2, 2, 3, 3] = true := by decide
theorem T4_value : certVal T4 Y_T4 21 [2, 2, 3, 3] = (19498, 11466) := by decide

/-- negative control: the checker rejects a valid orthogonal test matrix whose value is
    below the threshold (half graph T3, Cayley matrix of K = (1/4)(skew ones), value
    1627/1083); the exact norm of T3 is (9 + 4 sqrt 6)/15 < 4/pi (layer (b)) -/
def T3 : List (List Int) := ofBool triF 3 3
def Y_T3 : List (List Int) := [[15, 6, 10], [-10, 15, 6], [-6, -10, 15]]
theorem T3_orthogonal : gram Y_T3 = scalarId 3 (19 * 19) := by decide
theorem T3_value : certVal T3 Y_T3 19 [1, 1, 1] = (1627, 1083) := by decide
theorem T3_below : certOK T3 Y_T3 19 [1, 1, 1] = false := by decide
/-- negative control: a non-orthogonal matrix is rejected (Y_C6 with the wrong scale) -/
theorem wrong_scale_rejected : certOK C6 Y_C6 2 [1, 1, 1] = false := by decide

/-! ## 4. The four homogeneous patterns of Lemma 3.1 -/

def pat (b c : Bool) (i j : Nat) : Bool := if j < i then b else if i = j then !b else c

theorem pat_identity (i j : Nat) : pat false false i j = idF i j := by
  unfold pat idF
  split
  · next h => exact (decide_eq_false (by omega)).symm
  · split
    · next h' => exact (decide_eq_true h').symm
    · next h' => exact (decide_eq_false h').symm

theorem pat_co_identity (i j : Nat) : pat true true i j = jmiF i j := by
  unfold pat jmiF
  split
  · next h => exact (decide_eq_true (by omega)).symm
  · split
    · next h' => exact (decide_eq_false (fun hn => hn h')).symm
    · next h' => exact (decide_eq_true h').symm

theorem pat_upper (i j : Nat) : pat false true i j = triF i j := by
  unfold pat triF
  split
  · next h => exact (decide_eq_false (by omega)).symm
  · split
    · next h' => exact (decide_eq_true (by omega)).symm
    · next h => exact (decide_eq_true (by omega)).symm

theorem pat_strict_lower (i j : Nat) : pat true false i j = slF i j := by
  unfold pat slF
  split
  · next h => exact (decide_eq_true h).symm
  · next h =>
    split
    · exact (decide_eq_false h).symm
    · exact (decide_eq_false h).symm

/-! ## 5. Lemma 3.2: finite facts (kernel checked) -/

def subM (f : Nat → Nat → Bool) (rs cs : List Nat) : List (List Int) :=
  rs.map (fun i => cs.map (fun j => if f i j then 1 else 0))

theorem JmI7_has_C6 : subM jmiF [0, 1, 2] [0, 1, 2] = C6 := by decide
theorem T7_has_T4 : subM triF [3, 4, 5, 6] [3, 4, 5, 6] = T4 := by decide
theorem SL7_has_T4t : subM slF [1, 2, 3, 4] [0, 1, 2, 3] = transposeL T4 := by decide
theorem spider_from_identity :
    subM (fun i j => decide (i = 0) || idF (i - 1) j) (List.range 8) (List.range 7) = spider 7 := by
  decide

/-! ## 6. Counting lemmas -/

/-- splitting a family of size p + q, the larger part keeps at least half -/
theorem larger_half (p q : Nat) : p + q ≤ 2 * max p q := by
  omega

/-- halving chain: if each step keeps at least half, then after i steps
    size_i * 2^i >= size_0 -/
theorem halving_chain (s : Nat → Nat) (h : ∀ i, s i ≤ 2 * s (i + 1)) :
    ∀ i, s 0 ≤ s i * 2 ^ i := by
  intro i
  induction i with
  | zero => simp
  | succ k ih =>
    have h1 : s k * 2 ^ k ≤ (2 * s (k + 1)) * 2 ^ k := Nat.mul_le_mul_right _ (h k)
    have h2 : (2 * s (k + 1)) * 2 ^ k = s (k + 1) * 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; rw [Nat.mul_comm 2 (s (k + 1)), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
    omega

/-- consequently a family of at least 2^k distinct rows yields a chain of length k:
    after i < k steps at least 2 rows remain -/
theorem chain_length (s : Nat → Nat) (k : Nat) (h0 : 2 ^ k ≤ s 0)
    (h : ∀ i, s i ≤ 2 * s (i + 1)) : ∀ i, i < k → 2 ≤ s i := by
  intro i hi
  have hc := halving_chain s h i
  have hk : 2 ^ k = 2 ^ (k - i - 1) * 2 * 2 ^ i := by
    rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  have h1 : 2 ^ (k - i - 1) * 2 * 2 ^ i ≤ s i * 2 ^ i := by omega
  have h2 : 2 ^ (k - i - 1) * 2 ≤ s i := Nat.le_of_mul_le_mul_right h1 hpos
  have h3 : 1 ≤ 2 ^ (k - i - 1) := Nat.one_le_two_pow
  omega

/-- pigeonhole for the bits B_i of the chain: one value occurs at least half the time -/
theorem count_split (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => cases b <;> simp <;> omega

theorem bits_pigeonhole (l : List Bool) :
    l.length ≤ 2 * l.count true ∨ l.length ≤ 2 * l.count false := by
  have := count_split l
  omega

/-- BFS layers in a graph of maximum degree D: L (i+1) <= D * L i and L 0 <= 1 give
    L i <= D^i, so a connected graph of diameter d has at most sum_{i <= d} D^i vertices -/
theorem layers_bound (L : Nat → Nat) (D : Nat) (h0 : L 0 ≤ 1) (h : ∀ i, L (i + 1) ≤ D * L i) :
    ∀ i, L i ≤ D ^ i := by
  intro i
  induction i with
  | zero => simpa using h0
  | succ k ih =>
    have := Nat.mul_le_mul_left D ih
    rw [Nat.pow_succ, Nat.mul_comm (D ^ k) D]
    exact Nat.le_trans (h k) this

end YM287
