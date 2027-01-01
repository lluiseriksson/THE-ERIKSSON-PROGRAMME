/-
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE:
  https://airr.science/papers/AIRR-2027-1PS4ATDHJ59C2R9J/
  Paper: A continuum of mixing thresholds for unitary Brownian motion and the Gross-Witten transition
  Source: papers/2027/01/1P/AIRR-2027-1PS4ATDHJ59C2R9J/src/lean/Unitary.lean (2027-01-01)
  First AIRR-2027-* record integrated into THE-ERIKSSON-PROGRAMME (2027 rollover compliant).
  Constructive pure-Init Lean 4.36.0 port (TEP-BUILDER v2 Sprint 19): replaces omega, grind,
  and Init.Rat (whose Rat.add/Rat.mul transitively pull Classical.choice in Lean 4.36.0) with
  explicit constructive Int/Nat proofs and a cleared-denominator rational type Q (num/den,
  den > 0) with exact cross-multiplied order/equality (0 sorry, 0 warnings, 0 Classical.choice,
  0 Lean.ofReduceBool, 0 custom axioms).
  Covers U(N)/SU(N) heat-kernel Casimir splits, column/row quadratic bounds, pairing counts,
  rate-derivative monotonicity across the Gross-Witten-Wadia third-order transition,
  scalar-quotient crossing order, and 20-digit exact rational endpoint certificates.
-/
import Init

namespace UnitaryHeatKernel

/-! ## Constructive `Int`/`Nat` helpers (0 `omega`, 0 `grind`, 0 `Classical.choice`) -/

private theorem int_neg_nonneg_of_not_nonneg {z : Int} (h : ¬ 0 ≤ z) : 0 ≤ -z := by
  cases z with
  | ofNat n => exact absurd (Int.natCast_nonneg n) h
  | negSucc n => exact Int.natCast_nonneg (n + 1)

private theorem int_pos_of_nonneg_ne {n : Int} (h0 : 0 ≤ n) (hne : n ≠ 0) : 0 < n := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact absurd rfl hne
    | succ m => exact Int.natCast_pos.mpr (Nat.zero_lt_succ m)
  | negSucc k => exact absurd h0 (by intro hc; cases hc)

private theorem int_two_pos : (0 : Int) < 2 := Int.add_pos Int.zero_lt_one Int.zero_lt_one

private theorem int_nonneg_of_two_mul_nonneg {x : Int} (h : 0 ≤ 2 * x) : 0 ≤ x :=
  Int.le_of_mul_le_mul_left (by rwa [Int.mul_zero]) int_two_pos

private theorem int_add_neg_self (x : Int) : x + -x = 0 := by
  rw [Int.add_comm]; exact Int.add_left_neg x

private theorem int_sub_eq_add_neg (a b : Int) : a - b = a + -b := Int.sub_eq_add_neg

/-- Tiny constructive ring normalizer on `Int` (0 `Classical.choice`, 0 `grind`). -/
private theorem int_sq_sub (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.two_mul, Int.add_mul]
  rw [int_sub_eq_add_neg (a * a) (a * b), int_sub_eq_add_neg (b * a) (b * b)]
  rw [int_sub_eq_add_neg (a * a + -(a * b)) (b * a + -(b * b))]
  rw [int_sub_eq_add_neg (a * a) (a * b + a * b)]
  rw [Int.neg_add, Int.neg_neg, Int.neg_add]
  have hcomm : b * a = a * b := Int.mul_comm b a
  rw [hcomm]
  ac_rfl

private theorem int_ring_dev_step (a b x s d l : Int) :
    (a * x - b) * (a * x - b) + (a * a * s - 2 * a * b * d + l * b * b) =
    a * a * (x * x + s) - 2 * a * b * (x + d) + (l + 1) * b * b := by
  rw [int_sq_sub (a * x) b]
  have h1 : a * x * (a * x) = a * a * (x * x) := by ac_rfl
  have h2 : 2 * (a * x) * b = 2 * a * b * x := by ac_rfl
  rw [h1, h2, Int.mul_add (a * a) (x * x) s, Int.mul_add (2 * a * b) x d,
      show (l + 1) * b * b = l * b * b + b * b by
        rw [Int.add_mul l 1 b, Int.one_mul, Int.add_mul (l * b) b b]]
  rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, Int.neg_add]
  ac_rfl

private theorem int_two_mul_rows_id (n l S Q D : Int)
    (hD : D = n * n * Q - 2 * n * (2 * S) * S + l * (2 * S) * (2 * S)) :
    2 * (n * (n * Q - 2 * S * S)) = 2 * D + (n - 2 * l) * ((2 * S) * (2 * S)) := by
  rw [hD]
  have e1 : 2 * (n * (n * Q - 2 * S * S)) = 2 * (n * n * Q) + -(4 * (n * S * S)) := by
    rw [Int.mul_sub, Int.mul_sub, int_sub_eq_add_neg]
    congr 1
    · ac_rfl
    · congr 1
      calc 2 * (n * (2 * S * S)) = (2 * 2) * (n * S * S) := by ac_rfl
        _ = 4 * (n * S * S) := rfl
  have e2 : 2 * (n * n * Q - 2 * n * (2 * S) * S + l * (2 * S) * (2 * S)) +
        (n - 2 * l) * ((2 * S) * (2 * S)) =
      2 * (n * n * Q) + -(4 * (n * S * S)) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_sub, int_sub_eq_add_neg, int_sub_eq_add_neg]
    have t1 : 2 * (2 * n * (2 * S) * S) = 8 * (n * S * S) := by
      calc 2 * (2 * n * (2 * S) * S) = (2 * 2 * 2) * (n * S * S) := by ac_rfl
        _ = 8 * (n * S * S) := rfl
    have t2 : n * ((2 * S) * (2 * S)) = 4 * (n * S * S) := by
      calc n * ((2 * S) * (2 * S)) = (2 * 2) * (n * S * S) := by ac_rfl
        _ = 4 * (n * S * S) := rfl
    have t3 : 2 * (l * (2 * S) * (2 * S)) = 2 * l * ((2 * S) * (2 * S)) := by ac_rfl
    rw [t1, t2, t3]
    have cancel_l : 2 * l * ((2 * S) * (2 * S)) + -(2 * l * ((2 * S) * (2 * S))) = 0 :=
      int_add_neg_self _
    have combine_n : -(8 * (n * S * S)) + 4 * (n * S * S) = -(4 * (n * S * S)) := by
      have : (8 : Int) = 4 + 4 := rfl
      rw [this, Int.add_mul, Int.neg_add, Int.add_assoc, Int.add_left_neg, Int.add_zero]
    calc (2 * (n * n * Q) + -(8 * (n * S * S)) + 2 * l * ((2 * S) * (2 * S))) +
            (4 * (n * S * S) + -(2 * l * ((2 * S) * (2 * S))))
        = 2 * (n * n * Q) + (-(8 * (n * S * S)) + 4 * (n * S * S)) +
            (2 * l * ((2 * S) * (2 * S)) + -(2 * l * ((2 * S) * (2 * S)))) := by ac_rfl
      _ = 2 * (n * n * Q) + -(4 * (n * S * S)) + 0 := by rw [combine_n, cancel_l]
      _ = 2 * (n * n * Q) + -(4 * (n * S * S)) := Int.add_zero _
  rw [e1, e2]

/-! ## 1. Quadratic row/column bounds & Casimir splitting -/

theorem square (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := int_neg_nonneg_of_not_nonneg h
    have p := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at p
    exact p

def sq : List Int → Int
  | [] => 0
  | x :: xs => x * x + sq xs

def dev (a b : Int) : List Int → Int
  | [] => 0
  | x :: xs => (a * x - b) * (a * x - b) + dev a b xs

theorem deviations (a b : Int) (xs : List Int) :
    0 ≤ dev a b xs ∧ dev a b xs =
      a * a * sq xs - 2 * a * b * xs.sum + (xs.length : Int) * b * b := by
  induction xs with
  | nil =>
    simp only [dev, sq, List.sum_nil, List.length_nil, Int.natCast_zero,
      Int.mul_zero, Int.zero_mul, Int.sub_self, Int.add_zero]
    exact ⟨Int.le_refl 0, trivial⟩
  | cons x xs ih =>
    simp only [dev, sq, List.sum_cons, List.length_cons, Int.natCast_add]
    constructor
    · exact Int.add_nonneg (square _) ih.1
    · rw [ih.2]
      exact int_ring_dev_step a b x (sq xs) xs.sum (xs.length : Int)

theorem rows_bound (n : Int) (xs : List Int) (hn : 2 * (xs.length : Int) ≤ n) :
    2 * xs.sum * xs.sum ≤ n * sq xs := by
  have hv := deviations n (2 * xs.sum) xs
  have hz : 0 ≤ (n - 2 * (xs.length : Int)) * ((2 * xs.sum) * (2 * xs.sum)) :=
    Int.mul_nonneg (Int.sub_nonneg_of_le hn) (square (2 * xs.sum))
  have hk : 0 ≤ n * (n * sq xs - 2 * xs.sum * xs.sum) := by
    have he := int_two_mul_rows_id n (xs.length : Int) xs.sum (sq xs) (dev n (2 * xs.sum) xs) hv.2
    have hsum : 0 ≤ 2 * dev n (2 * xs.sum) xs + (n - 2 * (xs.length : Int)) * ((2 * xs.sum) * (2 * xs.sum)) :=
      Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt int_two_pos) hv.1) hz
    rw [← he] at hsum
    exact int_nonneg_of_two_mul_nonneg hsum
  by_cases hn0 : n = 0
  · subst hn0
    have hl0 : xs.length = 0 := by
      cases hlen : xs.length with
      | zero => rfl
      | succ m =>
        rw [hlen] at hn
        have hpos : (0 : Int) < 2 * ((m + 1 : Nat) : Int) :=
          Int.mul_pos int_two_pos (Int.natCast_pos.mpr (Nat.zero_lt_succ m))
        exact absurd (Int.lt_of_lt_of_le hpos hn) (Int.lt_irrefl 0)
    have he : xs = [] := List.eq_nil_of_length_eq_zero hl0
    subst he; simp only [List.sum_nil, sq, Int.mul_zero, Int.le_refl]
  · have hn_nn : 0 ≤ n :=
      Int.le_trans (Int.mul_nonneg (Int.le_of_lt int_two_pos) (Int.natCast_nonneg xs.length)) hn
    have hn_pos : 0 < n := int_pos_of_nonneg_ne hn_nn hn0
    have hsub : 0 ≤ n * sq xs - 2 * xs.sum * xs.sum :=
      Int.le_of_mul_le_mul_left (by rwa [Int.mul_zero]) hn_pos
    exact Int.le_of_sub_nonneg hsub

theorem pos_sum (xs : List Int) (hx : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    rw [List.sum_cons]
    exact Int.add_nonneg (hx x (List.Mem.head xs))
      (ih (fun y hy => hx y (List.Mem.tail x hy)))

-- Odd row weights count squared column heights.
def oddRows : List Int → Int
  | [] => 0
  | x :: xs => x + 2 * xs.sum + oddRows xs

def addColumn : Nat → List Int → List Int
  | 0, xs => xs
  | _ + 1, [] => []
  | h + 1, x :: xs => (x + 1) :: addColumn h xs

theorem insert_column (xs : List Int) (h : Nat) (hh : h ≤ xs.length) :
    (addColumn h xs).sum = xs.sum + h ∧
    oddRows (addColumn h xs) = oddRows xs + (h : Int) * h ∧
    (addColumn h xs).length = xs.length := by
  induction h generalizing xs with
  | zero =>
    simp only [addColumn, Int.natCast_zero, Int.add_zero, Int.mul_zero, and_self]
  | succ h ih =>
    cases xs with
    | nil => exact absurd hh (Nat.not_succ_le_zero h)
    | cons x xs =>
      have hh' : h ≤ xs.length := Nat.le_of_succ_le_succ hh
      obtain ⟨a, b, c⟩ := ih xs hh'
      refine ⟨?_, ?_, ?_⟩
      · simp only [addColumn, List.sum_cons, a, Int.natCast_add, Int.natCast_one]
        ac_rfl
      · simp only [addColumn, oddRows, a, b, Int.natCast_add, Int.natCast_one]
        rw [Int.mul_add 2 xs.sum (h : Int)]
        have hsq : ((h : Int) + 1) * ((h : Int) + 1) = (h : Int) * h + 2 * (h : Int) + 1 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, Int.two_mul]
          ac_rfl
        rw [hsq]
        ac_rfl
      · simp only [addColumn, List.length_cons, c]

def buildRows (r : Nat) : List Nat → List Int
  | [] => List.replicate r 0
  | h :: hs => addColumn h (buildRows r hs)

theorem column_identity (r : Nat) (hs : List Nat) (h : ∀ k ∈ hs, k ≤ r) :
    (buildRows r hs).length = r ∧ (buildRows r hs).sum = (hs.map Int.ofNat).sum ∧
      oddRows (buildRows r hs) = sq (hs.map Int.ofNat) := by
  induction hs with
  | nil =>
    simp only [buildRows, List.map_nil, sq, List.sum_nil]
    clear h
    induction r with
    | zero => simp only [List.replicate_zero, List.length_nil, List.sum_nil, oddRows, and_self]
    | succ r ih =>
      simp only [List.replicate_succ, List.length_cons, List.sum_cons, oddRows,
        ih.1, ih.2.1, ih.2.2, Int.zero_add, Int.mul_zero, and_self]
  | cons k ks ih =>
    obtain ⟨l, s, o⟩ := ih (fun j hj => h j (List.Mem.tail k hj))
    obtain ⟨a, b, c⟩ := insert_column (buildRows r ks) k (by rw [l]; exact h k (List.Mem.head ks))
    refine ⟨?_, ?_, ?_⟩
    · simp only [buildRows, c, l]
    · simp only [buildRows, a, s, List.map_cons, List.sum_cons]
      rw [Int.add_comm]; rfl
    · simp only [buildRows, b, o, List.map_cons, sq]
      rw [Int.add_comm]; rfl

def charge (p q : List Int) := p.sum - q.sum
def cells (p q : List Int) := p.sum + q.sum
def rowSq (p q : List Int) := sq p + sq q
def colSq (p q : List Int) := oddRows p + oddRows q
def special (n : Int) (p q : List Int) :=
  n * n * cells p q + n * (rowSq p q - colSq p q) - charge p q * charge p q
def ordinary (n m : Int) (p q : List Int) :=
  n * n * cells p q + n * (rowSq p q - colSq p q + 2 * m * charge p q) + n * n * m * m

theorem central_split (n m : Int) (p q : List Int) :
    ordinary n m p q = special n p q + (n * m + charge p q) * (n * m + charge p q) := by
  unfold ordinary special
  have hexp : (n * m + charge p q) * (n * m + charge p q) =
      n * n * m * m + 2 * n * m * charge p q + charge p q * charge p q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.two_mul]
    rw [show n * m * (n * m) = n * n * m * m by ac_rfl,
        show charge p q * (n * m) = n * m * charge p q by ac_rfl,
        show (n + n) * m * charge p q = n * m * charge p q + n * m * charge p q by
          rw [Int.add_mul, Int.add_mul]]
    ac_rfl
  rw [hexp, Int.mul_add n (rowSq p q - colSq p q) (2 * m * charge p q)]
  rw [show n * (2 * m * charge p q) = 2 * n * m * charge p q by ac_rfl]
  rw [int_sub_eq_add_neg (n * n * cells p q + n * (rowSq p q - colSq p q)) (charge p q * charge p q)]
  calc n * n * cells p q + (n * (rowSq p q - colSq p q) + 2 * n * m * charge p q) + n * n * m * m
      = n * n * cells p q + n * (rowSq p q - colSq p q) + 2 * n * m * charge p q + n * n * m * m + 0 := by
          rw [Int.add_zero]; ac_rfl
    _ = n * n * cells p q + n * (rowSq p q - colSq p q) + 2 * n * m * charge p q + n * n * m * m +
          (-(charge p q * charge p q) + charge p q * charge p q) := by
          rw [Int.add_left_neg]
    _ = (n * n * cells p q + n * (rowSq p q - colSq p q) + -(charge p q * charge p q)) +
          (n * n * m * m + 2 * n * m * charge p q + charge p q * charge p q) := by ac_rfl

theorem casimir_bound (n : Int) (p q : List Int)
    (hp : ∀ x ∈ p, 0 ≤ x) (hq : ∀ x ∈ q, 0 ≤ x)
    (lp : 2 * (p.length : Int) ≤ n) (lq : 2 * (q.length : Int) ≤ n) :
    2 * n * n * cells p q + n * rowSq p q - 2 * n * colSq p q ≤ 2 * special n p q := by
  have a := rows_bound n p lp
  have b := rows_bound n q lq
  have d : 0 ≤ p.sum * q.sum := Int.mul_nonneg (pos_sum p hp) (pos_sum q hq)
  have hsum : 2 * (p.sum * p.sum + q.sum * q.sum) ≤ n * rowSq p q := by
    unfold rowSq
    have h1 := Int.add_le_add a b
    rw [Int.mul_add n (sq p) (sq q)]
    have h2 : 2 * (p.sum * p.sum + q.sum * q.sum) = 2 * p.sum * p.sum + 2 * q.sum * q.sum := by
      rw [Int.mul_add]; ac_rfl
    rwa [h2]
  have hch : 2 * (charge p q * charge p q) ≤ 2 * (p.sum * p.sum + q.sum * q.sum) := by
    unfold charge
    rw [int_sq_sub p.sum q.sum]
    have hle : p.sum * p.sum - 2 * p.sum * q.sum + q.sum * q.sum ≤ p.sum * p.sum + q.sum * q.sum :=
      Int.le_of_sub_nonneg (by
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_neg]
        have : p.sum * p.sum + q.sum * q.sum +
              (-(p.sum * p.sum) + 2 * p.sum * q.sum + -(q.sum * q.sum)) =
            2 * (p.sum * q.sum) := by
          calc _ = (p.sum * p.sum + -(p.sum * p.sum)) + (q.sum * q.sum + -(q.sum * q.sum)) +
                  2 * (p.sum * q.sum) := by ac_rfl
            _ = 0 + 0 + 2 * (p.sum * q.sum) := by
                  rw [int_add_neg_self, int_add_neg_self]
            _ = 2 * (p.sum * q.sum) := by rw [Int.zero_add, Int.zero_add]
        rw [this]; exact Int.mul_nonneg (Int.le_of_lt int_two_pos) d)
    exact Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt int_two_pos)
  have hmain : 2 * (charge p q * charge p q) ≤ n * rowSq p q := Int.le_trans hch hsum
  have hdiff : 0 ≤ 2 * special n p q - (2 * n * n * cells p q + n * rowSq p q - 2 * n * colSq p q) := by
    have heq : 2 * special n p q - (2 * n * n * cells p q + n * rowSq p q - 2 * n * colSq p q) =
        n * rowSq p q - 2 * (charge p q * charge p q) := by
      unfold special
      rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_sub,
          show 2 * (n * rowSq p q) = n * rowSq p q + n * rowSq p q from Int.two_mul (n * rowSq p q)]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      have c1 : 2 * (n * n * cells p q) + -(2 * n * n * cells p q) = 0 := by
        rw [show 2 * (n * n * cells p q) = 2 * n * n * cells p q by ac_rfl]
        exact int_add_neg_self _
      have c2 : -(2 * (n * colSq p q)) + 2 * n * colSq p q = 0 := by
        rw [show 2 * (n * colSq p q) = 2 * n * colSq p q by ac_rfl]
        exact Int.add_left_neg _
      have c3 : n * rowSq p q + -(n * rowSq p q) = 0 := int_add_neg_self _
      calc (2 * (n * n * cells p q) + (n * rowSq p q + n * rowSq p q + -(2 * (n * colSq p q))) +
              -(2 * (charge p q * charge p q))) +
            (-(2 * n * n * cells p q) + -(n * rowSq p q) + 2 * n * colSq p q)
          = (2 * (n * n * cells p q) + -(2 * n * n * cells p q)) +
              (-(2 * (n * colSq p q)) + 2 * n * colSq p q) +
              (n * rowSq p q + -(n * rowSq p q)) +
              (n * rowSq p q + -(2 * (charge p q * charge p q))) := by ac_rfl
        _ = 0 + 0 + 0 + (n * rowSq p q + -(2 * (charge p q * charge p q))) := by rw [c1, c2, c3]
        _ = n * rowSq p q + -(2 * (charge p q * charge p q)) := by
            rw [Int.zero_add, Int.zero_add, Int.zero_add]
    rw [heq]; exact Int.sub_nonneg_of_le hmain
  exact Int.le_of_sub_nonneg hdiff

theorem cost_bound (n L : Int) (p q : List Int)
    (hp : ∀ x ∈ p, 0 ≤ x) (hq : ∀ x ∈ q, 0 ≤ x)
    (lp : 2 * (p.length : Int) ≤ n) (lq : 2 * (q.length : Int) ≤ n) (hL : 2 ≤ L) :
    L * n * n * cells p q - L * n * colSq p q + n * rowSq p q ≤ L * special n p q := by
  have a := casimir_bound n p q hp hq lp lq
  have hL0 : 0 ≤ L := Int.le_trans (Int.le_of_lt int_two_pos) hL
  have hn0 : 0 ≤ n :=
    Int.le_trans (Int.mul_nonneg (Int.le_of_lt int_two_pos) (Int.natCast_nonneg p.length)) lp
  have b : L * (2 * n * n * cells p q + n * rowSq p q - 2 * n * colSq p q) ≤ L * (2 * special n p q) :=
    Int.mul_le_mul_of_nonneg_left a hL0
  have hs : 0 ≤ rowSq p q := by
    have h : ∀ xs : List Int, 0 ≤ sq xs := by
      intro xs; induction xs with
      | nil => exact Int.le_refl 0
      | cons x xs ih => exact Int.add_nonneg (square x) ih
    exact Int.add_nonneg (h p) (h q)
  have c : 0 ≤ (L - 2) * (n * rowSq p q) :=
    Int.mul_nonneg (Int.sub_nonneg_of_le hL) (Int.mul_nonneg hn0 hs)
  have h2 : 2 * (L * n * n * cells p q - L * n * colSq p q + n * rowSq p q) ≤
      2 * (L * special n p q) := by
    have hlhs : 2 * (L * n * n * cells p q - L * n * colSq p q + n * rowSq p q) =
        L * (2 * n * n * cells p q + n * rowSq p q - 2 * n * colSq p q) -
          (L - 2) * (n * rowSq p q) := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.sub_mul]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      have cc : L * (n * rowSq p q) + -(L * (n * rowSq p q)) = 0 := int_add_neg_self _
      have t1 : 2 * (L * n * n * cells p q) = L * (2 * n * n * cells p q) := by ac_rfl
      have t2 : 2 * (L * n * colSq p q) = L * (2 * n * colSq p q) := by ac_rfl
      rw [t1, t2]
      calc L * (2 * n * n * cells p q) + -(L * (2 * n * colSq p q)) + 2 * (n * rowSq p q)
          = L * (2 * n * n * cells p q) + -(L * (2 * n * colSq p q)) + 2 * (n * rowSq p q) + 0 :=
            (Int.add_zero _).symm
        _ = L * (2 * n * n * cells p q) + -(L * (2 * n * colSq p q)) + 2 * (n * rowSq p q) +
              (L * (n * rowSq p q) + -(L * (n * rowSq p q))) := by rw [cc]
        _ = (L * (2 * n * n * cells p q) + L * (n * rowSq p q) + -(L * (2 * n * colSq p q))) +
              (-(L * (n * rowSq p q)) + 2 * (n * rowSq p q)) := by ac_rfl
    have hstep : L * (2 * n * n * cells p q + n * rowSq p q - 2 * n * colSq p q) -
          (L - 2) * (n * rowSq p q) ≤ L * (2 * special n p q) := by
      have hsub : L * (2 * n * n * cells p q + n * rowSq p q - 2 * n * colSq p q) -
            (L - 2) * (n * rowSq p q) ≤
          L * (2 * n * n * cells p q + n * rowSq p q - 2 * n * colSq p q) :=
        Int.le_of_sub_nonneg (by
          rw [int_sub_eq_add_neg (L * _), int_sub_eq_add_neg (L * _), Int.neg_add, Int.neg_neg]
          have : L * (2 * n * n * cells p q + n * rowSq p q - 2 * n * colSq p q) +
                (-(L * (2 * n * n * cells p q + n * rowSq p q - 2 * n * colSq p q)) +
                  (L - 2) * (n * rowSq p q)) = (L - 2) * (n * rowSq p q) := by
            rw [← Int.add_assoc, int_add_neg_self, Int.zero_add]
          rwa [this])
      exact Int.le_trans hsub b
    rw [hlhs]
    rwa [show 2 * (L * special n p q) = L * (2 * special n p q) by ac_rfl]
  exact Int.le_of_mul_le_mul_left h2 int_two_pos

-- Small columns cost at most one unit per box if L*h ≤ n.
theorem short_columns (n L : Int) (xs : List Int)
    (hx : ∀ h ∈ xs, 0 ≤ h ∧ L * h ≤ n) :
    L * sq xs ≤ n * xs.sum := by
  induction xs with
  | nil => simp only [sq, List.sum_nil, Int.mul_zero, Int.le_refl]
  | cons h xs ih =>
    obtain ⟨a, b⟩ := hx h (List.Mem.head xs)
    have c : L * (h * h) ≤ n * h := by
      have := Int.mul_le_mul_of_nonneg_right b a
      rwa [Int.mul_assoc] at this
    have d := ih (fun x hh => hx x (List.Mem.tail h hh))
    simp only [sq, List.sum_cons, Int.mul_add]
    exact Int.add_le_add c d

/-! ## 2. Exact pairing count recursion -/

def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

theorem next_fac (a : Nat) : fac (a + 1) = (a + 1) * fac a := rfl

def pair : Nat → Nat → Nat → Nat
  | _, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, 0, _ + 1 => 0
  | a + 1, b + 1, j + 1 => pair a (b + 1) (j + 1) + (b + 1) * pair a b j

theorem pair_zero (a b j : Nat) (h : a < j ∨ b < j) : pair a b j = 0 := by
  induction a generalizing b j with
  | zero =>
    cases j with
    | zero =>
      rcases h with h | h <;> exact absurd h (Nat.not_lt_zero _)
    | succ j => rfl
  | succ a ih =>
    cases j with
    | zero =>
      rcases h with h | h <;> exact absurd h (Nat.not_lt_zero _)
    | succ j =>
      cases b with
      | zero => rfl
      | succ b =>
        have h1 : a < j + 1 ∨ b + 1 < j + 1 := by
          rcases h with ha | hb
          · exact Or.inl (Nat.lt_trans (Nat.lt_of_succ_lt_succ ha) (Nat.lt_succ_self j))
          · exact Or.inr hb
        have h2 : a < j ∨ b < j := by
          rcases h with ha | hb
          · exact Or.inl (Nat.lt_of_succ_lt_succ ha)
          · exact Or.inr (Nat.lt_of_succ_lt_succ hb)
        rw [pair, ih (b + 1) (j + 1) h1, ih b j h2, Nat.mul_zero, Nat.add_zero]

theorem pairing_formula (j a b : Nat) :
    pair (a + j) (b + j) j * fac j * fac a * fac b = fac (a + j) * fac (b + j) := by
  induction j generalizing a b with
  | zero => simp only [Nat.add_zero, pair, fac, Nat.one_mul, Nat.mul_one]
  | succ j ih =>
    induction a with
    | zero =>
      have hb : b + (j + 1) = (b + j) + 1 := (Nat.add_assoc b j 1).symm
      rw [Nat.zero_add, hb, pair]
      have h := ih 0 b
      simp only [Nat.zero_add] at h
      rw [pair_zero j (b + j + 1) (j + 1) (Or.inl (Nat.lt_succ_self j)),
          Nat.zero_add, next_fac j, next_fac (b + j)]
      rw [show (b + j + 1) * pair j (b + j) j * ((j + 1) * fac j) * fac 0 * fac b =
          (j + 1) * (b + j + 1) * (pair j (b + j) j * fac j * fac 0 * fac b) by ac_rfl, h]
      ac_rfl
    | succ a ha =>
      have hb : b + (j + 1) = (b + j) + 1 := (Nat.add_assoc b j 1).symm
      have ha1 : (a + 1) + (j + 1) = (a + (j + 1)) + 1 := by
        rw [Nat.add_right_comm a 1 (j + 1)]
      rw [hb] at ha
      rw [ha1, hb, pair, next_fac a, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      have h := ih (a + 1) b
      have ha2 : a + 1 + j = a + (j + 1) := by
        rw [Nat.add_assoc a 1 j, Nat.add_comm 1 j]
      rw [ha2] at h
      have u : pair (a + (j + 1)) (b + j + 1) (j + 1) * fac (j + 1) * ((a + 1) * fac a) * fac b =
          (a + 1) * (fac (a + (j + 1)) * fac (b + j + 1)) := by
        rw [← ha]; ac_rfl
      have v : (b + j + 1) * pair (a + (j + 1)) (b + j) j * fac (j + 1) * ((a + 1) * fac a) * fac b =
          (j + 1) * (fac (a + (j + 1)) * fac (b + j + 1)) := by
        rw [next_fac (b + j),
            show fac (a + (j + 1)) * ((b + j + 1) * fac (b + j)) =
              (b + j + 1) * (fac (a + (j + 1)) * fac (b + j)) by ac_rfl,
            ← h, next_fac a, next_fac j]
        ac_rfl
      rw [u, v, ← Nat.add_mul, next_fac (a + (j + 1)), Nat.mul_assoc]
      rw [show (a + 1) + (j + 1) = a + (j + 1) + 1 from Nat.add_right_comm a 1 (j + 1)]

/-! ## 3. Constructive rational type `Q` (0 `Classical.choice`, 0 `Quot.sound`) -/

/-- Constructive unnormalized rational `num / den` with `den > 0`.
    Avoids `Init.Rat` whose `Rat.add`/`Rat.mul` pull in `Classical.choice` in Lean 4.36.0. -/
structure Q where
  num : Int
  den : Int
  den_pos : 0 < den

def qOfInt (n : Int) : Q := ⟨n, 1, Int.zero_lt_one⟩
def qAdd (a b : Q) : Q := ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def qNeg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩
def qSub (a b : Q) : Q := qAdd a (qNeg b)
def qMul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def qPow (a : Q) : Nat → Q
  | 0 => qOfInt 1
  | n + 1 => qMul (qPow a n) a
def qEq (a b : Q) : Prop := a.num * b.den = b.num * a.den
def qLe (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def qLt (a b : Q) : Prop := a.num * b.den < b.num * a.den

instance instDecQLe (a b : Q) : Decidable (qLe a b) := inferInstanceAs (Decidable (_ ≤ _))
instance instDecQLt (a b : Q) : Decidable (qLt a b) := inferInstanceAs (Decidable (_ < _))

private theorem if_p {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases ‹Decidable c› with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem if_n {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases ‹Decidable c› with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

-- Cleared order for the two branches of the rate derivative.
def slopeN (x : Q) : Q := if qLe (qMul (qOfInt 2) x) (qOfInt 1) then qMul (qOfInt 2) x else qOfInt 1
def slopeD (x : Q) : Q := if qLe (qMul (qOfInt 2) x) (qOfInt 1) then qOfInt 1 else qMul (qOfInt 2) (qSub (qOfInt 1) x)

theorem slope_order (x y : Q) (h : qLt x y) (hy1 : qLt y (qOfInt 1)) :
    qLt (qMul (slopeN x) (slopeD y)) (qMul (slopeN y) (slopeD x)) := by
  unfold slopeN slopeD
  have hlt_xy : x.num * y.den < y.num * x.den := h
  have hy_lt1 : y.num < y.den := by
    have : y.num * 1 < 1 * y.den := hy1
    rwa [Int.mul_one, Int.one_mul] at this
  have hdy : 0 < y.den := y.den_pos
  have hdx : 0 < x.den := x.den_pos
  by_cases hx : qLe (qMul (qOfInt 2) x) (qOfInt 1)
  · rw [if_p hx, if_p hx]
    have hx2 : 2 * x.num ≤ x.den := by
      have : (2 * x.num) * 1 ≤ 1 * (1 * x.den) := hx
      rwa [Int.mul_one, Int.one_mul, Int.one_mul] at this
    by_cases hy : qLe (qMul (qOfInt 2) y) (qOfInt 1)
    · rw [if_p hy, if_p hy]
      change (2 * x.num * 1) * (1 * y.den * 1) < (2 * y.num * 1) * (1 * x.den * 1)
      simp only [Int.mul_one, Int.one_mul]
      rw [Int.mul_assoc, Int.mul_assoc]
      exact Int.mul_lt_mul_of_pos_left hlt_xy int_two_pos
    · rw [if_n hy, if_n hy]
      have hy_gt : y.den < 2 * y.num := by
        have : ¬ (2 * y.num ≤ y.den) := fun hc => hy (by
          change (2 * y.num) * 1 ≤ 1 * (1 * y.den)
          rwa [Int.mul_one, Int.one_mul, Int.one_mul])
        exact Int.lt_of_not_ge this
      have hpos_dy : 0 < y.den - y.num := Int.sub_pos_of_lt hy_lt1
      have h1 : (2 * x.num) * (2 * (y.den - y.num)) ≤ x.den * (2 * (y.den - y.num)) :=
        Int.mul_le_mul_of_nonneg_right hx2 (Int.mul_nonneg (Int.le_of_lt int_two_pos) (Int.le_of_lt hpos_dy))
      have h2 : 2 * (y.den - y.num) < y.den := by
        have hsub : 0 < y.den - 2 * (y.den - y.num) := by
          have : y.den - 2 * (y.den - y.num) = 2 * y.num - y.den := by
            rw [Int.mul_sub, Int.two_mul y.den, int_sub_eq_add_neg, int_sub_eq_add_neg,
                int_sub_eq_add_neg, Int.neg_add, Int.neg_neg]
            calc y.den + (-(y.den + y.den) + 2 * y.num)
                = (y.den + -y.den) + (2 * y.num + -y.den) := by rw [Int.neg_add]; ac_rfl
              _ = 0 + (2 * y.num + -y.den) := by rw [int_add_neg_self]
              _ = 2 * y.num + -y.den := Int.zero_add _
          rw [this]; exact Int.sub_pos_of_lt hy_gt
        exact Int.lt_of_sub_pos hsub
      have h3 : x.den * (2 * (y.den - y.num)) < x.den * y.den :=
        Int.mul_lt_mul_of_pos_left h2 hdx
      have hmain := Int.lt_of_le_of_lt h1 h3
      change (2 * x.num * (2 * (1 * y.den + -y.num * 1))) * (1 * 1) <
        (1 * 1) * (1 * x.den * (1 * (1 * y.den)))
      have hl : (2 * x.num * (2 * (1 * y.den + -y.num * 1))) * (1 * 1) =
          (2 * x.num) * (2 * (y.den - y.num)) := by
        simp only [Int.mul_one, Int.one_mul, int_sub_eq_add_neg]
      have hr : (1 * 1) * (1 * x.den * (1 * (1 * y.den))) = x.den * y.den := by
        simp only [Int.mul_one, Int.one_mul]
      rwa [hl, hr]
  · rw [if_n hx, if_n hx]
    have hx_gt : x.den < 2 * x.num := by
      have : ¬ (2 * x.num ≤ x.den) := fun hc => hx (by
        change (2 * x.num) * 1 ≤ 1 * (1 * x.den)
        rwa [Int.mul_one, Int.one_mul, Int.one_mul])
      exact Int.lt_of_not_ge this
    have hy : ¬ qLe (qMul (qOfInt 2) y) (qOfInt 1) := by
      intro hyl
      have hy2 : 2 * y.num ≤ y.den := by
        have : (2 * y.num) * 1 ≤ 1 * (1 * y.den) := hyl
        rwa [Int.mul_one, Int.one_mul, Int.one_mul] at this
      have c1 : x.den * y.den < (2 * x.num) * y.den := Int.mul_lt_mul_of_pos_right hx_gt hdy
      have c2 : (2 * x.num) * y.den < (2 * y.num) * x.den := by
        rw [Int.mul_assoc, Int.mul_assoc]
        exact Int.mul_lt_mul_of_pos_left hlt_xy int_two_pos
      have c3 : (2 * y.num) * x.den ≤ y.den * x.den :=
        Int.mul_le_mul_of_nonneg_right hy2 (Int.le_of_lt hdx)
      rw [Int.mul_comm y.den x.den] at c3
      exact Int.lt_irrefl _ (Int.lt_of_lt_of_le (Int.lt_trans c1 c2) c3)
    rw [if_n hy, if_n hy]
    change (1 * (2 * (1 * y.den + -y.num * 1))) * (1 * (1 * (1 * x.den))) <
      (1 * (2 * (1 * x.den + -x.num * 1))) * (1 * (1 * (1 * y.den)))
    have hl : (1 * (2 * (1 * y.den + -y.num * 1))) * (1 * (1 * (1 * x.den))) =
        2 * (x.den * y.den - y.num * x.den) := by
      simp only [Int.mul_one, Int.one_mul, int_sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.add_mul, Int.neg_mul]
      ac_rfl
    have hr : (1 * (2 * (1 * x.den + -x.num * 1))) * (1 * (1 * (1 * y.den))) =
        2 * (x.den * y.den - x.num * y.den) := by
      simp only [Int.mul_one, Int.one_mul, int_sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.add_mul, Int.neg_mul]
      ac_rfl
    rw [hl, hr]
    refine Int.mul_lt_mul_of_pos_left ?_ int_two_pos
    have hdiff : (x.den * y.den - x.num * y.den) - (x.den * y.den - y.num * x.den) =
        y.num * x.den - x.num * y.den := by
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      calc (x.den * y.den + -(x.num * y.den)) + (-(x.den * y.den) + y.num * x.den)
          = (x.den * y.den + -(x.den * y.den)) + (y.num * x.den + -(x.num * y.den)) := by ac_rfl
        _ = 0 + (y.num * x.den + -(x.num * y.den)) := by rw [int_add_neg_self]
        _ = y.num * x.den + -(x.num * y.den) := Int.zero_add _
    exact Int.lt_of_sub_pos (by rw [hdiff]; exact Int.sub_pos_of_lt hlt_xy)

-- Common ratio cross difference for subgroup orders three and two (exact integer identity).
theorem three_two (z : Int) :
    (z ^ 3 - 1) * (z ^ 2 - 1) - (z ^ 2 + 1) * (z ^ 3 - 3 * z + 2) = (z - 1) ^ 3 := by
  have h2 : z ^ 2 = z * z := by
    rw [show (2 : Nat) = 1 + 1 from rfl, Int.pow_succ, Int.pow_one]
  have h3 : z ^ 3 = z * z * z := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Int.pow_succ, h2]
  have hc : (z - 1) ^ 3 = (z - 1) * (z - 1) * (z - 1) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Int.pow_succ,
        show (2 : Nat) = 1 + 1 from rfl, Int.pow_succ, Int.pow_one]
  rw [h2, h3, hc]
  have hr : (z - 1) * (z - 1) * (z - 1) = z * z * z - 3 * (z * z) + 3 * z - 1 := by
    rw [int_sq_sub z 1]
    simp only [Int.mul_one, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.one_mul]
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_neg]
    have k1 : -(2 * z * z) + -(z * z) = -(3 * (z * z)) := by
      rw [show (3 : Int) = 2 + 1 from rfl, Int.add_mul, Int.one_mul, Int.neg_add, Int.mul_assoc]
    have k2 : z + 2 * z = 3 * z := by
      rw [show (3 : Int) = 1 + 2 from rfl, Int.add_mul, Int.one_mul]
    calc (z * z * z + -(2 * z * z) + z) + (-(z * z) + 2 * z + -1)
        = z * z * z + (-(2 * z * z) + -(z * z)) + (z + 2 * z) + -1 := by ac_rfl
      _ = z * z * z + -(3 * (z * z)) + 3 * z + -1 := by rw [k1, k2]
  have hl : (z * z * z - 1) * (z * z - 1) - (z * z + 1) * (z * z * z - 3 * z + 2) =
      z * z * z - 3 * (z * z) + 3 * z - 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_sub,
        Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one]
    simp only [Int.mul_one, Int.one_mul, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have c5 : z * z * z * (z * z) + -(z * z * (z * z * z)) = 0 := by
      rw [show z * z * (z * z * z) = z * z * z * (z * z) by ac_rfl]
      exact int_add_neg_self _
    have c3 : -(z * z * z) + z * z * (3 * z) + -(z * z * z) = z * z * z := by
      rw [show z * z * (3 * z) = 3 * (z * z * z) by ac_rfl]
      have : (3 : Int) = 1 + 1 + 1 := rfl
      rw [this, Int.add_mul, Int.add_mul, Int.one_mul]
      calc -(z * z * z) + (z * z * z + z * z * z + z * z * z) + -(z * z * z)
          = (-(z * z * z) + z * z * z) + (z * z * z + -(z * z * z)) + z * z * z := by ac_rfl
        _ = 0 + 0 + z * z * z := by rw [Int.add_left_neg, int_add_neg_self]
        _ = z * z * z := by rw [Int.zero_add, Int.zero_add]
    have c2 : -(z * z) + -(z * z * 2) = -(3 * (z * z)) := by
      rw [show z * z * 2 = 2 * (z * z) by ac_rfl,
          show (3 : Int) = 1 + 2 from rfl, Int.add_mul, Int.one_mul, Int.neg_add]
    have c0 : (1 : Int) + -2 = -1 := rfl
    calc (z * z * z * (z * z) + -(z * z * z) + (-(z * z) + 1)) +
            (-(z * z * (z * z * z)) + z * z * (3 * z) + -(z * z * 2) +
              (-(z * z * z) + 3 * z + -2))
        = (z * z * z * (z * z) + -(z * z * (z * z * z))) +
            (-(z * z * z) + z * z * (3 * z) + -(z * z * z)) +
            (-(z * z) + -(z * z * 2)) + 3 * z + (1 + -2) := by ac_rfl
      _ = 0 + z * z * z + -(3 * (z * z)) + 3 * z + -1 := by rw [c5, c3, c2, c0]
      _ = z * z * z + -(3 * (z * z)) + 3 * z + -1 := by rw [Int.zero_add]
  rw [hl, hr]

-- E is the limiting logarithmic derivative, B the nonconstant
-- zero-frequency mass, and D,T and d,t the respective excesses.
theorem order_step (E B D T d t : Q)
    (hE : qLe (qOfInt 0) E) (he : qLe (qMul (qOfInt 2) E) (qOfInt 5))
    (hB : qLt (qOfInt 0) B) (hD : qLe (qOfInt 0) D) (hDB : qLe D B)
    (hT : qLt (qOfInt 0) T) (hDT : qLe (qMul (qOfInt 4) D) T)
    (hd : qLe (qOfInt 0) d) (ht : qLe (qMul (qOfInt 8) t) T) :
    qLt (qMul (qSub t (qMul E d)) (qAdd B D)) (qMul (qSub T (qMul E D)) (qAdd B d)) := by
  have nE : 0 ≤ E.num := by have : 0 * E.den ≤ E.num * 1 := hE; rwa [Int.zero_mul, Int.mul_one] at this
  have ne : 2 * E.num ≤ 5 * E.den := by
    have : (2 * E.num) * 1 ≤ 5 * (1 * E.den) := he
    rwa [Int.mul_one, Int.one_mul] at this
  have pB : 0 < B.num := by have : 0 * B.den < B.num * 1 := hB; rwa [Int.zero_mul, Int.mul_one] at this
  have nD : 0 ≤ D.num := by have : 0 * D.den ≤ D.num * 1 := hD; rwa [Int.zero_mul, Int.mul_one] at this
  have lDB : D.num * B.den ≤ B.num * D.den := hDB
  have pT : 0 < T.num := by have : 0 * T.den < T.num * 1 := hT; rwa [Int.zero_mul, Int.mul_one] at this
  have lDT : 4 * D.num * T.den ≤ T.num * D.den := by
    have : (4 * D.num) * T.den ≤ T.num * (1 * D.den) := hDT
    rwa [Int.one_mul] at this
  have nd : 0 ≤ d.num := by have : 0 * d.den ≤ d.num * 1 := hd; rwa [Int.zero_mul, Int.mul_one] at this
  have lt8 : 8 * t.num * T.den ≤ T.num * t.den := by
    have : (8 * t.num) * T.den ≤ T.num * (1 * t.den) := ht
    rwa [Int.one_mul] at this
  -- Work over the common positive denominator M = E.den * B.den * D.den * T.den * d.den * t.den
  let cE := B.den * D.den * T.den * d.den * t.den
  let cB := E.den * D.den * T.den * d.den * t.den
  let cD := E.den * B.den * T.den * d.den * t.den
  let cT := E.den * B.den * D.den * d.den * t.den
  let cd := E.den * B.den * D.den * T.den * t.den
  let ct := E.den * B.den * D.den * T.den * d.den
  have h1 : 8 * (E.num * D.num * T.den) ≤ 5 * (T.num * E.den * D.den) := by
    have a := Int.mul_le_mul_of_nonneg_right ne (Int.mul_nonneg nD (Int.le_of_lt T.den_pos))
    have b := Int.mul_le_mul_of_nonneg_left lDT (Int.mul_nonneg (by decide : (0 : Int) ≤ 5) (Int.le_of_lt E.den_pos))
    have a' : 8 * (E.num * D.num * T.den) ≤ 5 * E.den * (4 * D.num * T.den) := by
      have := Int.mul_le_mul_of_nonneg_left a (by decide : (0 : Int) ≤ 4)
      rw [show 4 * (2 * E.num * (D.num * T.den)) = 8 * (E.num * D.num * T.den) by
            calc _ = (4 * 2) * (E.num * D.num * T.den) := by ac_rfl
              _ = 8 * (E.num * D.num * T.den) := rfl,
          show 4 * (5 * E.den * (D.num * T.den)) = 5 * E.den * (4 * D.num * T.den) by ac_rfl] at this
      exact this
    exact Int.le_trans a' (by rwa [show 5 * E.den * (T.num * D.den) = 5 * (T.num * E.den * D.den) by ac_rfl] at b)
  have h_pos_denom : 0 < (E.den * D.den * T.den) * (B.den * d.den * t.den) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos E.den_pos D.den_pos) T.den_pos)
                (Int.mul_pos (Int.mul_pos B.den_pos d.den_pos) t.den_pos)
  -- Direct cross-multiplication: 8 * LHS < 8 * RHS using
  --   8*(t - E*d) <= T,  3*T <= 8*(T - E*D),  T*(B+D) <= 2*T*B < 3*T*B <= 3*T*(B+d).
  have hl_bound : 8 * ((t.num * (E.den * d.den) - E.num * d.num * t.den) * (T.den)) ≤
      T.num * (E.den * d.den * t.den) := by
    have hED_nn : 0 ≤ E.num * d.num * t.den * T.den :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg nE nd) (Int.le_of_lt t.den_pos)) (Int.le_of_lt T.den_pos)
    have hsub : 8 * ((t.num * (E.den * d.den) - E.num * d.num * t.den) * T.den) ≤
        8 * (t.num * T.den) * (E.den * d.den) := by
      rw [Int.sub_mul, Int.mul_sub]
      exact Int.le_of_sub_nonneg (by
        rw [show 8 * (t.num * (E.den * d.den) * T.den) = 8 * (t.num * T.den) * (E.den * d.den) by ac_rfl]
        rw [int_sub_eq_add_neg (8 * (t.num * T.den) * (E.den * d.den)),
            int_sub_eq_add_neg (8 * (t.num * T.den) * (E.den * d.den)),
            Int.neg_add, Int.neg_neg]
        rw [← Int.add_assoc, int_add_neg_self, Int.zero_add]
        exact Int.mul_nonneg (by decide : (0 : Int) ≤ 8) hED_nn)
    have htop := Int.mul_le_mul_of_nonneg_right lt8 (Int.mul_nonneg (Int.le_of_lt E.den_pos) (Int.le_of_lt d.den_pos))
    exact Int.le_trans hsub (by
      rw [show 8 * (t.num * T.den) = 8 * t.num * T.den by ac_rfl]
      rwa [show T.num * t.den * (E.den * d.den) = T.num * (E.den * d.den * t.den) by ac_rfl] at htop)
  have hr_bound : 3 * (T.num * E.den * D.den) ≤
      8 * (T.num * (E.den * D.den) - E.num * D.num * T.den) := by
    rw [Int.mul_sub]
    have h8T : 8 * (T.num * (E.den * D.den)) = 3 * (T.num * E.den * D.den) + 5 * (T.num * E.den * D.den) := by
      rw [show T.num * (E.den * D.den) = T.num * E.den * D.den by ac_rfl, ← Int.add_mul]
      rfl
    rw [h8T]
    have hdiff : (3 * (T.num * E.den * D.den) + 5 * (T.num * E.den * D.den) - 8 * (E.num * D.num * T.den)) -
          3 * (T.num * E.den * D.den) =
        5 * (T.num * E.den * D.den) - 8 * (E.num * D.num * T.den) := by
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg]
      calc (3 * (T.num * E.den * D.den) + 5 * (T.num * E.den * D.den) + -(8 * (E.num * D.num * T.den))) +
              -(3 * (T.num * E.den * D.den))
          = (3 * (T.num * E.den * D.den) + -(3 * (T.num * E.den * D.den))) +
              (5 * (T.num * E.den * D.den) + -(8 * (E.num * D.num * T.den))) := by ac_rfl
        _ = 0 + (5 * (T.num * E.den * D.den) + -(8 * (E.num * D.num * T.den))) := by rw [int_add_neg_self]
        _ = 5 * (T.num * E.den * D.den) + -(8 * (E.num * D.num * T.den)) := Int.zero_add _
    exact Int.le_of_sub_nonneg (by rw [hdiff]; exact Int.sub_nonneg_of_le h1)
  have hBD_nn : 0 ≤ B.num * D.den + D.num * B.den :=
    Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt pB) (Int.le_of_lt D.den_pos))
                   (Int.mul_nonneg nD (Int.le_of_lt B.den_pos))
  have hBd_nn : 0 ≤ B.num * d.den + d.num * B.den :=
    Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt pB) (Int.le_of_lt d.den_pos))
                   (Int.mul_nonneg nd (Int.le_of_lt B.den_pos))
  have hpos_m1 : 0 ≤ (E.den * D.den) * (B.den * d.den) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt E.den_pos) (Int.le_of_lt D.den_pos))
                   (Int.mul_nonneg (Int.le_of_lt B.den_pos) (Int.le_of_lt d.den_pos))
  have step1 := Int.mul_le_mul_of_nonneg_right hl_bound
    (Int.mul_nonneg hBD_nn (Int.le_of_lt E.den_pos))
  have step1' := Int.mul_le_mul_of_nonneg_left
    (show B.num * D.den + D.num * B.den ≤ 2 * (B.num * D.den) by
      have := Int.add_le_add_left lDB (B.num * D.den)
      rwa [show B.num * D.den + B.num * D.den = 2 * (B.num * D.den) by rw [← Int.two_mul]] at this)
    (Int.mul_nonneg (Int.le_of_lt pT) (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt E.den_pos) (Int.le_of_lt d.den_pos))
      (Int.mul_nonneg (Int.le_of_lt t.den_pos) (Int.le_of_lt E.den_pos))))
  have step2 : 2 * (T.num * B.num * E.den * D.den * d.den * t.den * E.den) <
      3 * (T.num * B.num * E.den * D.den * d.den * t.den * E.den) := by
    have hpos_all : 0 < T.num * B.num * E.den * D.den * d.den * t.den * E.den :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos pT pB) E.den_pos) D.den_pos) d.den_pos) t.den_pos) E.den_pos
    exact Int.mul_lt_mul_of_pos_right (by decide : (2 : Int) < 3) hpos_all
  have step3 : 3 * (T.num * B.num * E.den * D.den * d.den * t.den * E.den) ≤
      3 * (T.num * E.den * D.den) * ((B.num * d.den + d.num * B.den) * (E.den * t.den)) := by
    have hBd : B.num * d.den ≤ B.num * d.den + d.num * B.den :=
      Int.le_add_of_nonneg_right (Int.mul_nonneg nd (Int.le_of_lt B.den_pos))
    have := Int.mul_le_mul_of_nonneg_left hBd
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 3) (Int.mul_nonneg (Int.le_of_lt pT) (Int.mul_nonneg (Int.le_of_lt E.den_pos) (Int.le_of_lt D.den_pos))))
                      (Int.mul_nonneg (Int.le_of_lt E.den_pos) (Int.le_of_lt t.den_pos)))
    have hl : 3 * (T.num * B.num * E.den * D.den * d.den * t.den * E.den) =
        3 * (T.num * (E.den * D.den)) * (E.den * t.den) * (B.num * d.den) := by ac_rfl
    have hr : 3 * (T.num * E.den * D.den) * ((B.num * d.den + d.num * B.den) * (E.den * t.den)) =
        3 * (T.num * (E.den * D.den)) * (E.den * t.den) * (B.num * d.den + d.num * B.den) := by ac_rfl
    rw [hl, hr]
    exact this
  have step4 := Int.mul_le_mul_of_nonneg_right hr_bound
    (Int.mul_nonneg hBd_nn (Int.mul_nonneg (Int.le_of_lt E.den_pos) (Int.le_of_lt t.den_pos)))
  have hchain :
      8 * ((t.num * (E.den * d.den) - E.num * d.num * t.den) * T.den) * ((B.num * D.den + D.num * B.den) * E.den) <
      8 * (T.num * (E.den * D.den) - E.num * D.num * T.den) * ((B.num * d.den + d.num * B.den) * (E.den * t.den)) := by
    have s1' : T.num * (E.den * d.den * t.den) * ((B.num * D.den + D.num * B.den) * E.den) ≤
        2 * (T.num * B.num * E.den * D.den * d.den * t.den * E.den) := by
      have hl : T.num * (E.den * d.den * t.den) * ((B.num * D.den + D.num * B.den) * E.den) =
          T.num * (E.den * d.den * (t.den * E.den)) * (B.num * D.den + D.num * B.den) := by ac_rfl
      have hr : 2 * (T.num * B.num * E.den * D.den * d.den * t.den * E.den) =
          T.num * (E.den * d.den * (t.den * E.den)) * (2 * (B.num * D.den)) := by ac_rfl
      rw [hl, hr]; exact step1'
    exact Int.lt_of_le_of_lt (Int.le_trans step1 s1') (Int.lt_of_lt_of_le step2 (Int.le_trans step3 step4))
  -- Cancel common factor > 0 after scaling both sides to match qLt
  have hscale := Int.mul_lt_mul_of_pos_right hchain (Int.mul_pos (Int.mul_pos B.den_pos D.den_pos) d.den_pos)
  have h8 : (0 : Int) < 8 := by decide
  have hl_eq :
      8 * ((t.num * (E.den * d.den) - E.num * d.num * t.den) * T.den) * ((B.num * D.den + D.num * B.den) * E.den) * (B.den * D.den * d.den) =
      8 * ((qMul (qSub t (qMul E d)) (qAdd B D)).num * (qMul (qSub T (qMul E D)) (qAdd B d)).den) := by
    change _ = 8 * (((t.num * (E.den * d.den) + -(E.num * d.num) * t.den) * (B.num * D.den + D.num * B.den)) *
      (T.den * (E.den * D.den) * (B.den * d.den)))
    simp only [int_sub_eq_add_neg, Int.neg_mul]
    ac_rfl
  have hr_eq :
      8 * (T.num * (E.den * D.den) - E.num * D.num * T.den) * ((B.num * d.den + d.num * B.den) * (E.den * t.den)) * (B.den * D.den * d.den) =
      8 * ((qMul (qSub T (qMul E D)) (qAdd B d)).num * (qMul (qSub t (qMul E d)) (qAdd B D)).den) := by
    change _ = 8 * (((T.num * (E.den * D.den) + -(E.num * D.num) * T.den) * (B.num * d.den + d.num * B.den)) *
      (t.den * (E.den * d.den) * (B.den * D.den)))
    simp only [int_sub_eq_add_neg, Int.neg_mul]
    ac_rfl
  rw [hl_eq, hr_eq] at hscale
  exact Int.lt_of_mul_lt_mul_left hscale (Int.le_of_lt h8)

/-! ## 4. Exact 20-digit rational endpoint certificates (kernel reduction) -/

def alt : Nat → Int
  | 0 => 1
  | j + 1 => (j + 1 : Int) * alt j + (-1 : Int) ^ (j + 1)
def denom (j : Nat) := (fac j : Int)
def numerator (j : Nat) := denom j - alt j

def scale : Int := 1000000000000000000
def g : Int := 316060279414278839
def jump : Int := 25311627309909222790

theorem endpoints :
    0 < numerator 20 ∧ 0 < numerator 21 ∧
    2 * g * denom 20 < scale * numerator 20 ∧ scale * numerator 21 < 2 * (g + 1) * denom 21 ∧
    jump * numerator 21 < 16 * scale * denom 21 ∧
    16 * scale * denom 20 < (jump + 1) * numerator 20 := by
  decide +kernel

end UnitaryHeatKernel
