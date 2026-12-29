-- Vendored pure-Init Lean 4.36.0 (TEP-BUILDER v2 Sprint 8) from ARR-2026-2VJFPWV34X97TB30 (papers/2026/12/2V/ARR-2026-2VJFPWV34X97TB30/src/lean/NonAbelianGriffiths.lean).

/-!
# Character Griffiths inequalities on small 2-complexes: pure-`Init` arithmetic kernel

This module has no Mathlib imports and no unproved goals. Every theorem is
checked by the Lean 4.36.0 kernel using at most `{propext, Quot.sound}`.

What is NOT formalized here: Haar measure, compact groups, representation
theory, Peter-Weyl expansions, 6j-symbols as recoupling coefficients, Bessel
functions, heat kernels, asymptotics, Burnside's lemma, and continuity in the
coupling. None of the analytic theorems of the paper is proved in Lean.

What is checked:
1. The integer-scaled polynomial identity `4 * I_j = n*(n + 2) - 4`, `n = 2j >= 1`.
2. Telescoping step identities and the symmetrized Abel kernel identity
   (the infinite-series rearrangement is proved in prose).
3. Five finite Abel-summation instances.
4. The arithmetic `2*(-1/3) + 2*1 = 4/3`.
5. The integer sign equivalences `g*(k - g) < 0 <-> k < g` and `= 0 <-> k = g`.
6. Finite sums over the multiplication tables of `S_3`, `D_4`, `Q_8`, `Z_2 x Z_2`.
7. The one-plaquette `S_3` covariance polynomial identity for arbitrary
   integer class weights, and two constant-term computations with explicit
   Laurent polynomials (that these constant terms equal Haar integrals on
   `U(1)` and `SU(2)` is the Weyl integration formula, used in prose).
8. A rational Taylor partial sum `> 4`, a two-term rational sum equal to
   `-11/60`, threshold identities, and comparisons between rational numbers
   produced by `verify_zero_float.py` (the enclosures are not proved here).
-/

namespace NonAbelianGriffiths

-- ---------------------------------------------------------------------------
-- 1. Universal SU(2) adjoint polynomial sum identity (all n = 2j >= 1)
-- ---------------------------------------------------------------------------

/-- Integer-scaled sum `4 * sum_{idx=0}^{m-1} (-n/2 + idx) * (-n/2 + idx + 1)`
    expressed with `x = 2*m_val = 2*idx - n`. -/
def s1Scaled (n : Nat) : Nat -> Int
  | 0 => 0
  | k + 1 =>
    let x : Int := 2 * (k : Int) - (n : Int)
    s1Scaled n k + x * (x + 2)

/-- Integer-scaled sum `4 * sum_{idx=0}^{m-1} (-n/2 + idx) * (-n/2 + idx + 2)`. -/
def s2Scaled (n : Nat) : Nat -> Int
  | 0 => 0
  | k + 1 =>
    let x : Int := 2 * (k : Int) - (n : Int)
    s2Scaled n k + x * (x + 4)

/-- Sum of scaled weights `sum_{idx=0}^{k-1} (2*idx - n)`. -/
def wSumScaled (n : Nat) : Nat -> Int
  | 0 => 0
  | k + 1 => wSumScaled n k + (2 * (k : Int) - (n : Int))

/-- Closed form for `wSumScaled n k = k * (k - 1 - n)`. -/
theorem wSumScaled_closed (n k : Nat) :
    wSumScaled n k = (k : Int) * ((k : Int) - 1 - (n : Int)) := by
  induction k with
  | zero => simp [wSumScaled]
  | succ k ih =>
    simp only [wSumScaled, ih]
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1]
    have h2 : ((k : Int) + 1) * ((k : Int) + 1 - 1 - (n : Int))
            = (k : Int) * ((k : Int) - (n : Int)) + ((k : Int) - (n : Int)) := by
      have : (k : Int) + 1 - 1 - (n : Int) = (k : Int) - (n : Int) := by omega
      rw [this, Int.add_mul, Int.one_mul]
    have h3 : (k : Int) * ((k : Int) - (n : Int))
            = (k : Int) * ((k : Int) - 1 - (n : Int)) + (k : Int) := by
      have : (k : Int) - (n : Int) = ((k : Int) - 1 - (n : Int)) + 1 := by omega
      rw [this, Int.mul_add, Int.mul_one]
    rw [h2, h3]
    omega

/-- Pointwise relation: `s1Scaled n k - s2Scaled n k = -2 * wSumScaled n k`. -/
theorem s1_sub_s2_eq (n k : Nat) :
    s1Scaled n k - s2Scaled n k = -2 * wSumScaled n k := by
  induction k with
  | zero => simp [s1Scaled, s2Scaled, wSumScaled]
  | succ k ih =>
    simp only [s1Scaled, s2Scaled, wSumScaled]
    have hpt : ∀ x : Int, x * (x + 2) - x * (x + 4) = -2 * x := fun x => by
      rw [Int.mul_add, Int.mul_add]
      rw [Int.mul_comm x 2, Int.mul_comm x 4]
      omega
    have h := hpt (2 * (k : Int) - (n : Int))
    omega

/-- Universal all-`n` theorem (`n = 2j >= 1`):
    `4 * I_j = s1Scaled n n - s2Scaled n (n - 1) = n * (n + 2) - 4`. -/
theorem su2_adj_sum_identity (n : Nat) (hn : n >= 1) :
    s1Scaled n n - s2Scaled n (n - 1) = (n : Int) * ((n : Int) + 2) - 4 := by
  cases n with
  | zero => contradiction
  | succ m =>
    have hsub : (m + 1) - 1 = m := rfl
    rw [hsub]
    simp only [s1Scaled]
    have hdiff := s1_sub_s2_eq (m + 1) m
    have hw := wSumScaled_closed (m + 1) m
    have hlast : (2 * (m : Int) - ((m + 1 : Nat) : Int)) *
                 (2 * (m : Int) - ((m + 1 : Nat) : Int) + 2)
                 = ((m : Int) - 1) * ((m : Int) + 1) := by
      have h1 : 2 * (m : Int) - ((m + 1 : Nat) : Int) = (m : Int) - 1 := by omega
      have h2 : (m : Int) - 1 + 2 = (m : Int) + 1 := by omega
      rw [h1, h2]
    have hterm : ((m : Int) - 1) * ((m : Int) + 1) - 2 * ((m : Int) * ((m : Int) - 1 - ((m + 1 : Nat) : Int)))
                 = ((m + 1 : Nat) : Int) * (((m + 1 : Nat) : Int) + 2) - 4 := by
      have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hm1]
      have ha : ((m : Int) - 1) * ((m : Int) + 1) = (m : Int) * (m : Int) - 1 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]
        omega
      have hb : (m : Int) * ((m : Int) - 1 - ((m : Int) + 1)) = -2 * (m : Int) := by
        have : (m : Int) - 1 - ((m : Int) + 1) = -2 := by omega
        rw [this, Int.mul_comm]
      have hc : ((m : Int) + 1) * (((m : Int) + 1) + 2) = (m : Int) * (m : Int) + 4 * (m : Int) + 3 := by
        have : (m : Int) + 1 + 2 = (m : Int) + 3 := by omega
        rw [this, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_comm (m : Int) 3]
        omega
      rw [ha, hb, hc]
      omega
    omega

/-- Strict positivity of `4 * I_j` for all `j >= 1` (`n = 2j >= 2`). -/
theorem su2_adj_sum_pos_ge1 (n : Nat) (hn : n >= 2) :
    s1Scaled n n - s2Scaled n (n - 1) > 0 := by
  rw [su2_adj_sum_identity n (by omega)]
  have h1 : (n : Int) >= 2 := by omega
  have h2 : (n : Int) + 2 >= 4 := by omega
  have hmul : (n : Int) * ((n : Int) + 2) >= 2 * 4 := Int.mul_le_mul h1 h2 (by omega) (by omega)
  omega

/-- Negative value at `j = 1/2` (`n = 1`): `4 * I_{1/2} = -1`. -/
theorem su2_adj_sum_half : s1Scaled 1 1 - s2Scaled 1 0 = -1 := by
  rw [su2_adj_sum_identity 1 (by omega)]
  decide

-- ---------------------------------------------------------------------------
-- 2. Universal SO(3) Abel-summation kernel identity & telescoping sums
-- ---------------------------------------------------------------------------

/-- Exact rational representation `(num, den)` with `den > 0`. -/
structure Q where
  num : Int
  den : Nat
  pos : den > 0
  deriving Repr

def qAdd (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.pos b.pos⟩

def qSub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.pos b.pos⟩

def qMul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.pos b.pos⟩

def qEq (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def qLe (a b : Q) : Prop :=
  a.num * (b.den : Int) <= b.num * (a.den : Int)

def qLt (a b : Q) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

/-- Exact rational equality `K/(K+1) + 1/((K+1)(K+2)) = (K+1)/(K+2)` for all `K`. -/
theorem so3_partial_sum_step (K : Nat) :
    (K : Int) * ((K : Int) + 2) + 1 = ((K : Int) + 1) * ((K : Int) + 1) := by
  rw [Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_comm (K : Int) 2]
  omega

/-- Exact SU(2) telescoping step (cleared denominators):
    `K(3K+5)(K+3) + 4(K+2) = (K+1)^2 (3K+8)` for all `K : Int`,
    encoding `K(3K+5)/((K+1)(K+2)) + 4/((K+1)(K+3)) = (K+1)(3K+8)/((K+2)(K+3))`. -/
theorem su2_partial_sum_step (k : Nat) :
    (k : Int) * (3 * (k : Int) + 5) * ((k : Int) + 3) + 4 * ((k : Int) + 2)
      = ((k : Int) + 1) * ((k : Int) + 1) * (3 * (k : Int) + 8) := by
  generalize (k : Int) = x
  have h1 : x * (3 * x + 5) * (x + 3) = 3 * (x * (x * x)) + 14 * (x * x) + 15 * x := by
    rw [Int.mul_add x (3 * x) 5, Int.add_mul, Int.mul_add (x * (3 * x)), Int.mul_add (x * 5)]
    have e1 : x * (3 * x) * x = 3 * (x * (x * x)) := by
      rw [Int.mul_comm x (3 * x), Int.mul_assoc, Int.mul_assoc, Int.mul_comm x (x * x)]
    have e2 : x * (3 * x) * 3 = 9 * (x * x) := by
      calc x * (3 * x) * 3 = (3 * x) * x * 3 := by rw [Int.mul_comm x (3 * x)]
        _ = 3 * (x * x) * 3 := by rw [Int.mul_assoc 3 x x]
        _ = 3 * (3 * (x * x)) := by rw [Int.mul_comm (3 * (x * x)) 3]
        _ = (3 * 3) * (x * x) := by rw [← Int.mul_assoc]
        _ = 9 * (x * x) := rfl
    have e3 : x * 5 * x = 5 * (x * x) := by
      rw [Int.mul_comm x 5, Int.mul_assoc]
    have e4 : x * 5 * 3 = 15 * x := by
      rw [Int.mul_comm x 5, Int.mul_assoc, Int.mul_comm x 3, ← Int.mul_assoc]
      have : (5 : Int) * 3 = 15 := rfl
      rw [this]
    omega
  have h2 : 4 * (x + 2) = 4 * x + 8 := by
    rw [Int.mul_add]
    have : (4 : Int) * 2 = 8 := rfl
    rw [this]
  have h3 : (x + 1) * (x + 1) * (3 * x + 8) = 3 * (x * (x * x)) + 14 * (x * x) + 19 * x + 8 := by
    have p : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
      omega
    rw [p, Int.add_mul, Int.add_mul, Int.mul_add (x * x), Int.mul_add (2 * x), Int.one_mul]
    have e1 : x * x * (3 * x) = 3 * (x * (x * x)) := by
      rw [Int.mul_comm (x * x) (3 * x), Int.mul_assoc]
    have e2 : x * x * 8 = 8 * (x * x) := Int.mul_comm _ _
    have e3 : 2 * x * (3 * x) = 6 * (x * x) := by
      rw [Int.mul_assoc, Int.mul_comm x (3 * x), Int.mul_assoc, ← Int.mul_assoc]
      have : (2 : Int) * 3 = 6 := rfl
      rw [this]
    have e4 : 2 * x * 8 = 16 * x := by
      rw [Int.mul_assoc, Int.mul_comm x 8, ← Int.mul_assoc]
      have : (2 : Int) * 8 = 16 := rfl
      rw [this]
    omega
  rw [h1, h2, h3]
  omega

/-- Universal SO(3) Abel-summation symmetrized kernel identity (cleared denominators):
    `(m*(m-k)/(m+1)) + (k*(k-m)/(k+1)) = (m-k)^2 / ((m+1)(k+1))` for all integers `k, m`. -/
theorem so3_abel_sym_kernel (k m : Int) :
    m * (m - k) * (k + 1) + k * (k - m) * (m + 1) = (m - k) * (m - k) := by
  have h1 : k - m = -(m - k) := by omega
  rw [h1]
  have h2 : k * -(m - k) * (m + 1) = -(k * (m + 1) * (m - k)) := by
    rw [Int.mul_neg, Int.neg_mul, Int.mul_assoc, Int.mul_comm (m - k) (m + 1), ← Int.mul_assoc]
  have h3 : m * (m - k) * (k + 1) = m * (k + 1) * (m - k) := by
    rw [Int.mul_assoc, Int.mul_comm (m - k) (k + 1), ← Int.mul_assoc]
  rw [h2, h3]
  have h4 : m * (k + 1) * (m - k) + -(k * (m + 1) * (m - k))
      = (m * (k + 1) - k * (m + 1)) * (m - k) := by
    rw [Int.sub_mul]
    omega
  rw [h4]
  have h5 : m * (k + 1) - k * (m + 1) = m - k := by
    rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one, Int.mul_comm k m]
    omega
  rw [h5]

/-- Non-negativity of the SO(3) Abel-summation symmetrized kernel for all integers `k, m`. -/
theorem so3_abel_sym_kernel_nonneg (k m : Int) :
    m * (m - k) * (k + 1) + k * (k - m) * (m + 1) >= 0 := by
  rw [so3_abel_sym_kernel k m]
  have h : 0 <= (m - k) * (m - k) := by
    cases Int.le_total 0 (m - k) with
    | inl hp => exact Int.mul_nonneg hp hp
    | inr hn =>
      have hneg : 0 <= -(m - k) := by omega
      have hsq : (-(m - k)) * (-(m - k)) = (m - k) * (m - k) := Int.neg_mul_neg _ _
      rw [← hsq]
      exact Int.mul_nonneg hneg hneg
  omega

/-- Exact equality characterization: the SO(3) kernel vanishes iff `m = k`. -/
theorem so3_abel_sym_kernel_eq_zero_iff (k m : Int) :
    m * (m - k) * (k + 1) + k * (k - m) * (m + 1) = 0 ↔ m = k := by
  rw [so3_abel_sym_kernel k m]
  constructor
  · intro h
    cases Int.mul_eq_zero.mp h with
    | inl h1 => omega
    | inr h2 => omega
  · intro h
    subst h
    simp

/-- Structural list lookup with default value. -/
def getAt {α : Type} (xs : List α) (i : Nat) (dflt : α) : α :=
  match xs, i with
  | [], _ => dflt
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getAt rest k dflt

/-- Product of `(i+1)*(i+2)` for `i in 0..n-1` skipping `skipIdx` (division-free). -/
def prodExcept (n : Nat) (pred : Nat -> Bool) : Nat :=
  (List.range n).foldl (fun (acc : Nat) (i : Nat) =>
    if pred i then acc * ((i + 1) * (i + 2)) else acc) 1

/-- Pattern-matched non-negativity on `Int` (zero axioms). -/
def isNonnegInt : Int -> Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

/-- Pattern-matched equality on `Int` (zero axioms). -/
def eqInt (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => m == n
  | Int.negSucc m, Int.negSucc n => m == n
  | _, _ => false

/-- Exact division-free SO(3) Abel check on a finite non-increasing sequence. -/
def so3Check (cs : List Nat) : Bool :=
  let n := cs.length - 1
  if n == 0 then true else
  let c0 : Int := Int.ofNat (getAt cs 0 0)
  let s : Int := (List.range n).foldl (fun (acc : Int) (i : Nat) => acc + Int.ofNat (getAt cs (i + 1) 0)) 0
  let scaleN : Nat := prodExcept n (fun _ => true)
  let scale : Int := Int.ofNat scaleN
  let tScaled : Int := (List.range n).foldl (fun (acc : Int) (i : Nat) =>
    let j : Nat := i + 1
    let mult : Nat := prodExcept n (fun r => r != i)
    acc + Int.ofNat (getAt cs j 0) * Int.ofNat mult) 0
  let lhsScaled : Int := c0 * s * scale - (c0 + s) * tScaled
  let deltas : List Int := (List.range (n + 1)).map (fun (k : Nat) =>
    Int.ofNat (getAt cs k 0) - (if k < n then Int.ofNat (getAt cs (k + 1) 0) else 0))
  let noninc := deltas.all isNonnegInt
  let t1Scaled : Int := (getAt deltas 0 0) * (List.range n).foldl (fun (acc : Int) (i : Nat) =>
    let k : Nat := i + 1
    let mult : Nat := k * prodExcept n (fun r => r != i)
    acc + (getAt deltas k 0) * ((k * k : Nat) : Int) * (mult : Int)) 0
  let t2Double : Int := (List.range n).foldl (fun (acc1 : Int) (i1 : Nat) =>
    let k : Nat := i1 + 1
    (List.range n).foldl (fun (acc2 : Int) (i2 : Nat) =>
      let m : Nat := i2 + 1
      let d : Int := (m : Int) - (k : Int)
      let mult : Nat :=
        if i1 == i2 then
          0
        else
          k * m * prodExcept n (fun r => (r != i1) && (r != i2))
      acc2 + (getAt deltas k 0) * (getAt deltas m 0) * (d * d) * (mult : Int)) acc1) 0
  noninc && eqInt (2 * lhsScaled) (2 * t1Scaled + t2Double) && isNonnegInt lhsScaled

theorem so3_uniform_witness_k1 : so3Check [1, 1] = true := by decide
theorem so3_uniform_witness_k2 : so3Check [1, 1, 1] = true := by decide
theorem so3_uniform_witness_k3 : so3Check [1, 1, 1, 1] = true := by decide
theorem so3_strict_witness_1 : so3Check [4, 2, 1] = true := by decide
theorem so3_strict_witness_2 : so3Check [8, 6, 4, 1] = true := by decide

-- ---------------------------------------------------------------------------
-- 3. Semisimple SO(4) arithmetic decomposition
-- ---------------------------------------------------------------------------

/-- Arithmetic check for semisimple `SO(4) = (SU(2) x SU(2))/Z_2`:
    `2 * (-1/3) + 2 * 1 = 4/3`. -/
theorem so4_four_thirds_arith :
    qEq (qAdd (qMul ⟨2, 1, by omega⟩ ⟨-1, 3, by omega⟩)
              (qMul ⟨2, 1, by omega⟩ ⟨1, 1, by omega⟩))
        ⟨4, 3, by omega⟩ := by
  simp [qEq, qAdd, qMul]

-- ---------------------------------------------------------------------------
-- 4. Integer sign equivalences used with the commuting-pair sum rule
-- ---------------------------------------------------------------------------

/-- Integer arithmetic only: `g * (k - g) < 0` iff `k < g` for `g >= 1`.
    (The paper applies it with `g = |G|` and `k` the number of classes.) -/
theorem int_mul_sub_neg_iff (g k : Nat) (hg : g >= 1) :
    (g : Int) * ((k : Int) - (g : Int)) < 0 ↔ k < g := by
  constructor
  · intro h
    by_cases hkg : k < g
    · exact hkg
    · have hge : (k : Int) - (g : Int) >= 0 := by omega
      have hmul : (g : Int) * ((k : Int) - (g : Int)) >= 0 :=
        Int.mul_nonneg (by omega) hge
      omega
  · intro h
    have hlt : (k : Int) - (g : Int) < 0 := by omega
    exact Int.mul_neg_of_pos_of_neg (by omega) hlt

/-- Integer arithmetic only: `g * (k - g) = 0` iff `k = g` for `g >= 1`. -/
theorem int_mul_sub_zero_iff (g k : Nat) (hg : g >= 1) :
    (g : Int) * ((k : Int) - (g : Int)) = 0 ↔ k = g := by
  constructor
  · intro h
    cases Int.mul_eq_zero.mp h with
    | inl h1 => omega
    | inr h2 => omega
  · intro h
    subst h
    simp

-- ---------------------------------------------------------------------------
-- 5. Kernel-verified finite groups: S_3, D_4, Q_8 (A_4 verified in Python)
-- ---------------------------------------------------------------------------

/-- Count commuting pairs of a finite group given by its multiplication table. -/
def countComm (n : Nat) (mul : Nat -> Nat -> Nat) : Nat :=
  (List.range n).foldl (fun acc a =>
    (List.range n).foldl (fun acc2 b =>
      if mul a b == mul b a then acc2 + 1 else acc2) acc) 0

/-- Exact integer-scaled covariance numerator:
    `n_comm^2 * Cov(f, g) = n_comm * sum_{comm} f(a)g(b) - (sum f(a))*(sum g(b))`. -/
def commCovNum (n : Nat) (mul : Nat -> Nat -> Nat) (f g : Nat -> Int) : Int :=
  let nc : Int := (countComm n mul : Int)
  let s1 : Int := (List.range n).foldl (fun acc a =>
    (List.range n).foldl (fun acc2 b =>
      if mul a b == mul b a then acc2 + f a else acc2) acc) 0
  let s2 : Int := (List.range n).foldl (fun acc a =>
    (List.range n).foldl (fun acc2 b =>
      if mul a b == mul b a then acc2 + g b else acc2) acc) 0
  let s12 : Int := (List.range n).foldl (fun acc a =>
    (List.range n).foldl (fun acc2 b =>
      if mul a b == mul b a then acc2 + f a * g b else acc2) acc) 0
  nc * s12 - s1 * s2

/-- Exact planar R^2 2-plaquette covariance numerator (i.i.d. weights `w`). -/
def planarCovNum (n : Nat) (w f g : Nat -> Nat -> Int) : Int :=
  let z : Int := (List.range n).foldl (fun acc a =>
    (List.range n).foldl (fun acc2 b => acc2 + w a b) acc) 0
  let s1 : Int := (List.range n).foldl (fun acc a =>
    (List.range n).foldl (fun acc2 b => acc2 + w a b * f a b) acc) 0
  let s2 : Int := (List.range n).foldl (fun acc a =>
    (List.range n).foldl (fun acc2 b => acc2 + w a b * g a b) acc) 0
  let s12 : Int := (List.range n).foldl (fun acc a =>
    (List.range n).foldl (fun acc2 b => acc2 + w a b * f a b * g a b) acc) 0
  z * s12 - s1 * s2

/-- Evaluate a word over `{0='a', 1='a^-1', 2='b', 3='b^-1'}` in a finite group. -/
def evalWord (mul : Nat -> Nat -> Nat) (inv : Nat -> Nat) (a b : Nat) (wd : List Nat) : Nat :=
  wd.foldl (fun r tok =>
    match tok with
    | 0 => mul r a
    | 1 => mul r (inv a)
    | 2 => mul r b
    | _ => mul r (inv b)) 0

-- S_3 with left-to-right permutation composition (the opposite group convention
-- to Python's right-to-left composition; since the weight is inversion-invariant
-- and characters are real, all group-averaged covariances agree identically):
-- 0=(0,1,2), 1=(0,2,1), 2=(1,0,2), 3=(1,2,0), 4=(2,0,1), 5=(2,1,0)
def s3Mul (a b : Nat) : Nat :=
  match a, b with
  | 0, x => x
  | x, 0 => x
  | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4
  | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 5 | 2, 4 => 1 | 2, 5 => 3
  | 3, 1 => 5 | 3, 2 => 1 | 3, 3 => 4 | 3, 4 => 0 | 3, 5 => 2
  | 4, 1 => 2 | 4, 2 => 5 | 4, 3 => 0 | 4, 4 => 3 | 4, 5 => 1
  | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0
  | _, _ => 0

def s3Inv (a : Nat) : Nat :=
  match a with | 3 => 4 | 4 => 3 | x => x

def s3Sgn (a : Nat) : Int :=
  match a with | 0 => 1 | 3 => 1 | 4 => 1 | _ => -1

def s3Std (a : Nat) : Int :=
  match a with | 0 => 2 | 3 => -1 | 4 => -1 | _ => 0

theorem s3_comm_count : countComm 6 s3Mul = 18 := by decide
theorem s3_t2_cov_std_std :
    commCovNum 6 s3Mul s3Std s3Std = -36 := by decide  -- -36 / 18^2 = -1/9
theorem s3_t2_cov_sgn_std :
    commCovNum 6 s3Mul s3Sgn s3Std = -144 := by decide -- -144 / 18^2 = -4/9

-- S_3 planar R^2 counterexample: w(g) = 1 + chi_std(g), words abAB and ababaB
theorem s3_planar_counterex :
    planarCovNum 6
      (fun a b => (1 + s3Std a) * (1 + s3Std b))
      (fun a b => s3Std (evalWord s3Mul s3Inv a b [0, 2, 1, 3]))
      (fun a b => s3Std (evalWord s3Mul s3Inv a b [0, 2, 0, 2, 0, 3]))
    = -648 := by decide  -- -648 / 36^2 = -1/2

-- Q_8: 0=1, 1=-1, 2=i, 3=-i, 4=j, 5=-j, 6=k, 7=-k
def q8Mul (a b : Nat) : Nat :=
  let sa := a % 2
  let ba := a / 2
  let sb := b % 2
  let bb := b / 2
  let (sc, bc) :=
    match ba, bb with
    | 0, x => (0, x)
    | x, 0 => (0, x)
    | 1, 1 => (1, 0) | 1, 2 => (0, 3) | 1, 3 => (1, 2)
    | 2, 1 => (1, 3) | 2, 2 => (1, 0) | 2, 3 => (0, 1)
    | 3, 1 => (0, 2) | 3, 2 => (1, 1) | 3, 3 => (1, 0)
    | _, _ => (0, 0)
  bc * 2 + ((sa + sb + sc) % 2)

def q8Inv (a : Nat) : Nat :=
  if a < 2 then a else if a % 2 == 0 then a + 1 else a - 1

def q8ChiI (a : Nat) : Int := if a / 2 == 0 || a / 2 == 1 then 1 else -1
def q8ChiJ (a : Nat) : Int := if a / 2 == 0 || a / 2 == 2 then 1 else -1
def q8ChiK (a : Nat) : Int := if a / 2 == 0 || a / 2 == 3 then 1 else -1
def q8Chi2 (a : Nat) : Int := if a == 0 then 2 else if a == 1 then -2 else 0

theorem q8_comm_count : countComm 8 q8Mul = 40 := by decide
-- Distinct 1-dimensional characters of Q_8 have negative covariance on commuting pairs:
theorem q8_t2_cov_i_j : commCovNum 8 q8Mul q8ChiI q8ChiJ = -384 := by decide -- -384/1600 = -6/25
theorem q8_t2_cov_i_k : commCovNum 8 q8Mul q8ChiI q8ChiK = -384 := by decide
theorem q8_t2_cov_j_k : commCovNum 8 q8Mul q8ChiJ q8ChiK = -384 := by decide

-- Q_8 RP^2 Frobenius-Schur indicator at beta = 0 (w = 1): E[chi_2(g^2)] = -1
theorem q8_rp2_fs_sum :
    (List.range 8).foldl (fun acc g => acc + q8Chi2 (q8Mul g g)) 0 = -8 := by decide

-- Q_8 RP^2 under CORRECT weight w(g^2) with w = 1 + (1/2)*chi_2 (scaled by 2: w2 = 2 + chi_2):
-- sum_g w2(g^2) * chi_2(g^2) = 16, sum_g w2(g^2) = 8 => E_RP2[chi_2(g^2)] = +2
theorem q8_rp2_w_pos_num :
    (List.range 8).foldl (fun acc g =>
      let g2 := q8Mul g g
      acc + (2 + q8Chi2 g2) * q8Chi2 g2) 0 = 16 := by decide

theorem q8_rp2_w_pos_den :
    (List.range 8).foldl (fun acc g => acc + (2 + q8Chi2 (q8Mul g g))) 0 = 8 := by decide

-- Q_8 planar R^2 counterexamples under w = 1 + (1/2)*chi_2 (scaled by 2: w2 = 2 + chi_2)
theorem q8_planar_a_a2b2 :
    planarCovNum 8
      (fun a b => (2 + q8Chi2 a) * (2 + q8Chi2 b))
      (fun a _ => q8Chi2 a)
      (fun a b => q8Chi2 (evalWord q8Mul q8Inv a b [0, 0, 2, 2]))
    = -49152 := by decide  -- -49152 / 256^2 = -3/4

theorem q8_planar_ab_aB :
    planarCovNum 8
      (fun a b => (2 + q8Chi2 a) * (2 + q8Chi2 b))
      (fun a b => q8Chi2 (evalWord q8Mul q8Inv a b [0, 2]))
      (fun a b => q8Chi2 (evalWord q8Mul q8Inv a b [0, 3]))
    = -33792 := by decide  -- -33792 / 256^2 = -33/64

-- D_4: idx = 2*k + f (k in 0..3, f in 0..1)
def d4Mul (a b : Nat) : Nat :=
  let k1 := a / 2
  let f1 := a % 2
  let k2 := b / 2
  let f2 := b % 2
  let k := if f1 == 0 then (k1 + k2) % 4 else (k1 + 4 - k2) % 4
  let f := (f1 + f2) % 2
  k * 2 + f

def d4ChiR (a : Nat) : Int := if a % 2 == 0 then 1 else -1
def d4ChiS (a : Nat) : Int := if (a / 2) % 2 == 0 then 1 else -1

theorem d4_comm_count : countComm 8 d4Mul = 40 := by decide
theorem d4_t2_cov_r_s : commCovNum 8 d4Mul d4ChiR d4ChiS = -384 := by decide -- -6/25

-- ---------------------------------------------------------------------------
-- 6. Kernel-computed Taylor/Racah checks and endpoint arithmetic checks
-- ---------------------------------------------------------------------------

/-- Exact factorial on `Nat`. -/
def factNat : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- Degree-6 Taylor partial sum of `exp(3/2)` computed inside the Lean kernel:
    `sum_{k=0}^6 (3/2)^k / k! = 4585/1024 > 4`. -/
def exp32Deg6 : Q :=
  qAdd (qAdd (qAdd ⟨1, 1, by omega⟩ ⟨3, 2, by omega⟩)
             (qAdd ⟨9, 8, by omega⟩ ⟨9, 16, by omega⟩))
       (qAdd (qAdd ⟨27, 128, by omega⟩ ⟨81, 1280, by omega⟩)
             ⟨81, 5120, by omega⟩)

theorem exp_3_2_taylor_gt_4 : qLt ⟨4, 1, by omega⟩ exp32Deg6 := by
  simp [exp32Deg6, qAdd, qLt]

/-- `SU(2)` heat-kernel small-`A` threshold: `34/15 - 4*(19/60) = 1`. -/
theorem su2_hk_small_threshold :
    qEq (qSub ⟨34, 15, by omega⟩ (qMul ⟨4, 1, by omega⟩ ⟨19, 60, by omega⟩))
        ⟨1, 1, by omega⟩ := by
  simp [qEq, qSub, qMul]

/-- Arithmetic check on the four pre-computed `SU(2)` heat-kernel rational
    endpoints from `verify_zero_float.py` covering `[3/10, 6/5]`. -/
theorem su2_hk_bracket_endpoints_ok :
    qLt ⟨660919, 1000000, by omega⟩ ⟨1217877, 1000000, by omega⟩ ∧
    qLt ⟨116573, 200000, by omega⟩ ⟨982241, 1000000, by omega⟩ ∧
    qLt ⟨499539, 1000000, by omega⟩ ⟨192861, 250000, by omega⟩ ∧
    qLt ⟨208217, 500000, by omega⟩ ⟨590539, 1000000, by omega⟩ := by
  simp [qLt]

/-- Arithmetic identity for the `SU(2)` Wilson strong-coupling ratio at `x = 5/4`:
    `3 * (1/4) * (4/3) = 1` (corresponding to `3 * ((x/5)/(1 - x/5)) = 1`). -/
theorem su2_wilson_strong_ratio_eq :
    qEq (qMul ⟨3, 1, by omega⟩ (qMul ⟨1, 4, by omega⟩ ⟨4, 3, by omega⟩))
        ⟨1, 1, by omega⟩ := by
  simp [qEq, qMul]

/-- `SU(2)` Wilson weak-coupling threshold: `34/15 - 8/(120/19) = 1`. -/
theorem su2_wilson_weak_threshold :
    qEq (qSub ⟨34, 15, by omega⟩ (qMul ⟨8, 1, by omega⟩ ⟨19, 120, by omega⟩))
        ⟨1, 1, by omega⟩ := by
  simp [qEq, qSub, qMul]

/-- Arithmetic check on the five pre-computed `SU(2)` Wilson rational
    endpoints from `verify_zero_float.py` covering `x = 2*beta in [5/4, 32/5]`. -/
theorem su2_wilson_bracket_endpoints_ok :
    qLt ⟨5487, 15625, by omega⟩ ⟨106059, 250000, by omega⟩ ∧
    qLt ⟨433983, 1000000, by omega⟩ ⟨59603, 100000, by omega⟩ ∧
    qLt ⟨127691, 250000, by omega⟩ ⟨393819, 500000, by omega⟩ ∧
    qLt ⟨117031, 200000, by omega⟩ ⟨988487, 1000000, by omega⟩ ∧
    qLt ⟨647341, 1000000, by omega⟩ ⟨603, 500, by omega⟩ := by
  simp [qLt]

/-- Arithmetic sign check on the pre-computed `SU(2)` `T^2` two-loop
    Griffiths-I failure upper bounds at `A = 1` and `beta = 1`. -/
theorem su2_two_loop_gi_endpoint_signs_ok :
    qLt ⟨-70329, 1000000, by omega⟩ ⟨0, 1, by omega⟩ ∧
    qLt ⟨-38119, 500000, by omega⟩ ⟨0, 1, by omega⟩ := by
  simp [qLt]

/-- Arithmetic sign check on the pre-computed `SU(2)` `RP^2` (correct `w(U^2)`
    measure) crossing endpoints `beta in (309/400, 3863/5000)`. -/
theorem su2_rp2_endpoint_signs_ok :
    qLt ⟨-89, 1000000, by omega⟩ ⟨0, 1, by omega⟩ ∧
    qLt ⟨0, 1, by omega⟩ ⟨51, 1000000, by omega⟩ := by
  simp [qLt]

/-- Arithmetic sign check on the pre-computed `Q_8` `RP^2` (correct `w(g^2)`
    measure) crossing endpoints `beta in (1373/5000, 2747/10000)`. -/
theorem q8_rp2_endpoint_signs_ok :
    qLt ⟨749841, 250000, by omega⟩ ⟨3, 1, by omega⟩ ∧
    qLt ⟨3, 1, by omega⟩ ⟨3000563, 1000000, by omega⟩ := by
  simp [qLt]

/-- Arithmetic verification of the two nonzero Racah-sum terms for
    `{3/2, 3/2, 1; 3/2, 3/2, 1}` (hardcoded from the Racah formula with
    `2j = (3,3,2; 3,3,2)`, `s1=s2=s3=s4=4`, `q1=6`, `q2=q3=5`):
    triangle factor `Delta(3/2,3/2,1)^2 = (1! * 1! * 2!) / 5! = 1/60`,
    and Racah sum `5!/(0!^4 * 2! * 1!^2) - 6!/(1!^4 * 1! * 0!^2) = (120 - 2*720)/2 = -660`.
    Hence `(1/60)^2 * (-660) = -11/60 < 0`. -/
def racah332Num : Int :=
  let t4 : Int := Int.ofNat (factNat 5)
  let t5 : Int := -Int.ofNat (factNat 6)
  -- common denominator 2! = 2: t4 has den 2, t5 has den 1
  t4 + 2 * t5

theorem racah_332_two_term_arith :
    let triSq : Q := ⟨factNat 1 * factNat 1 * factNat 2, factNat 5, by decide⟩
    qEq triSq ⟨1, 60, by omega⟩ ∧
    qEq (qMul (qMul triSq triSq) ⟨racah332Num, 2, by omega⟩) ⟨-11, 60, by omega⟩ ∧
    qLt ⟨-11, 60, by omega⟩ ⟨0, 1, by omega⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [factNat, qEq]
  · simp [factNat, racah332Num, qMul, qEq]
  · simp [qLt]

-- ---------------------------------------------------------------------------
-- 7. One-plaquette checks: abelian positive-character examples, S_3, SU(2)
-- ---------------------------------------------------------------------------

/-- Covariance numerator `Z * sum w f g - (sum w f) * (sum w g)` over `0..n-1`. -/
def onePlaqCovNum (n : Nat) (w f g : Nat -> Int) : Int :=
  let z : Int := (List.range n).foldl (fun acc a => acc + w a) 0
  let s1 : Int := (List.range n).foldl (fun acc a => acc + w a * f a) 0
  let s2 : Int := (List.range n).foldl (fun acc a => acc + w a * g a) 0
  let s12 : Int := (List.range n).foldl (fun acc a => acc + w a * f a * g a) 0
  z * s12 - s1 * s2

/-- The two coordinate characters of `Z_2 x Z_2`, element `a = 2*x + y`. -/
def z22Chi1 (a : Nat) : Int := if a / 2 == 0 then 1 else -1
def z22Chi2 (a : Nat) : Int := if a % 2 == 0 then 1 else -1

/-- Abelian `Z_2 x Z_2`, weight `2w = 2 + chi_1 + chi_2` (values 4, 2, 2, 0). -/
theorem z22_weight_nonneg :
    (List.range 4).all (fun a => isNonnegInt (2 + z22Chi1 a + z22Chi2 a)) = true := by decide

theorem z22_poschar_cov :
    onePlaqCovNum 4 (fun a => 2 + z22Chi1 a + z22Chi2 a) z22Chi1 z22Chi2 = -16 := by
  decide  -- -16 / 8^2 = -1/4

/-- `S_3` one-plaquette covariance of `sgn(a)` and `chi_std(a^2)` for arbitrary
    integer class weights: `e` at the identity, `t` on the three transpositions,
    `c` on the two 3-cycles. Numerator `-36*t*c`, denominator `(e + 3t + 2c)^2`. -/
theorem s3_one_plaquette_cov (e t c : Int) :
    (e + 3 * t + 2 * c) * (2 * e - 6 * t - 2 * c)
      - (e - 3 * t + 2 * c) * (2 * e + 6 * t - 2 * c) = -36 * (t * c) := by
  have k (m n x y : Int) : (m * x) * (n * y) = (m * n) * (x * y) := by
    rw [Int.mul_assoc, ← Int.mul_assoc x n y, Int.mul_comm x n, Int.mul_assoc n x y,
      ← Int.mul_assoc]
  have k1 (n x y : Int) : x * (n * y) = n * (x * y) := by
    rw [← Int.mul_assoc, Int.mul_comm x n, Int.mul_assoc]
  have a1 := k1 2 e e
  have a2 := k1 6 e t
  have a3 := k1 2 e c
  have b1 := k 3 2 t e
  have b2 := k 3 6 t t
  have b3 := k 3 2 t c
  have c1 := k 2 2 c e
  have c2 := k 2 6 c t
  have c3 := k 2 2 c c
  have d1 := Int.mul_comm t e
  have d2 := Int.mul_comm c e
  have d3 := Int.mul_comm c t
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
  omega

/-- The table sums behind `s3_one_plaquette_cov` at the uniform weight:
    numerator `-36`, denominator `6^2`, so the Haar covariance is `-1`. -/
theorem s3_one_plaquette_table :
    onePlaqCovNum 6 (fun _ => 1) s3Sgn (fun a => s3Std (s3Mul a a)) = -36 := by decide

/-- Laurent polynomials as lists of `(exponent, coefficient)`. -/
def lMul (p q : List (Int × Int)) : List (Int × Int) :=
  p.flatMap (fun a => q.map (fun b => (a.1 + b.1, a.2 * b.2)))

/-- Constant term of a Laurent polynomial. -/
def lCT (p : List (Int × Int)) : Int :=
  p.foldl (fun acc a => if eqInt a.1 0 then acc + a.2 else acc) 0

/-- `U(1)` with `4w = 4 + z + z^-1 + z^3 + z^-3`, observables `z + z^-1` and
    `z^3 + z^-3`: numerator `-4`, i.e. `Cov(cos t, cos 3t) = -4/(4*4^2) = -1/16`. -/
def u1W : List (Int × Int) := [(0, 4), (1, 1), (-1, 1), (3, 1), (-3, 1)]
def u1C1 : List (Int × Int) := [(1, 1), (-1, 1)]
def u1C3 : List (Int × Int) := [(3, 1), (-3, 1)]
theorem u1_poschar_cov :
    lCT u1W * lCT (lMul u1W (lMul u1C1 u1C3))
      - lCT (lMul u1W u1C1) * lCT (lMul u1W u1C3) = -4 := by decide

/-- `SU(2)`: constant terms against the Weyl factor `1 - z^2` for
    `chi_1(a) = z^2 + 1 + z^-2` and `chi_1(a^2) = z^4 + 1 + z^-4`:
    total mass 1 and covariance `-1`. -/
def su2Weyl : List (Int × Int) := [(0, 1), (2, -1)]
def su2Chi1 : List (Int × Int) := [(2, 1), (0, 1), (-2, 1)]
def su2Chi1Sq : List (Int × Int) := [(4, 1), (0, 1), (-4, 1)]
theorem su2_one_plaquette_ct :
    lCT su2Weyl = 1 ∧
    lCT (lMul su2Weyl (lMul su2Chi1 su2Chi1Sq))
      - lCT (lMul su2Weyl su2Chi1) * lCT (lMul su2Weyl su2Chi1Sq) = -1 := by decide

end NonAbelianGriffiths
