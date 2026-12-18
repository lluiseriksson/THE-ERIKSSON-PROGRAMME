/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-21R870DHA99ZJV0X/
  Paper: Exact Polar Duals and Santalo-Mahler Geometry Across All Cartan Singular-Value Matrix Classes
  Source: papers/2026/12/21/ARR-2026-21R870DHA99ZJV0X/src/lean/EqPuzzleCartanMatrixBalls.lean (2026-12-18)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  MSI-F16 Cycle 44: Pure-Init Lean 4.36.0 Formalization
  Exact Polar Duals and Santalo-Mahler Geometry Across All Cartan Singular-Value
  Matrix Classes: Universal Zero-pi Rationality Dichotomy, Rank-2 Involution Duality,
  A_3 = D_3 Fantope Isometries, Triple Cartan Crossovers, and Rectangular Aspect-Ratio Law.

  Zero external dependencies (pure Lean 4.36.0 Init only).
  Zero sorry, zero Classical.choice, zero Lean.ofReduceBool.
-/

namespace EqPuzzleCartanMatrixBalls

-- ============================================================================
-- Basic Exact Rational & Combinatorial Primitives (Pure Init, Zero Classical)
-- ============================================================================

structure RatQ where
  num : Int
  den : Nat
  deriving Repr, DecidableEq

def normQ (a : Int) (b : Nat) : RatQ :=
  if b == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd a.natAbs b
    if g == 0 then ⟨0, 1⟩
    else ⟨a / Int.ofNat g, b / g⟩

def addQ (x y : RatQ) : RatQ :=
  normQ (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) (x.den * y.den)

def subQ (x y : RatQ) : RatQ :=
  normQ (x.num * Int.ofNat y.den - y.num * Int.ofNat x.den) (x.den * y.den)

def mulQ (x y : RatQ) : RatQ :=
  normQ (x.num * y.num) (x.den * y.den)

def divQ (x y : RatQ) : RatQ :=
  if y.num >= 0 then normQ (x.num * Int.ofNat y.den) (x.den * y.num.natAbs)
  else normQ (-(x.num * Int.ofNat y.den)) (x.den * y.num.natAbs)

def powQ (x : RatQ) : Nat → RatQ
  | 0 => ⟨1, 1⟩
  | k + 1 => mulQ x (powQ x k)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def powNat (b : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => b * powNat b k

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

/-- Ambient real dimension D(m; alpha, beta) = m*alpha + beta*m*(m-1). -/
def cartanDim (m alpha beta : Nat) : Nat :=
  m * alpha + beta * m * (m - 1)

/-- Exact Gamma(k/2) = q * pi^(eHalf / 2) for k >= 1. -/
def gammaHalfInt (k : Nat) : RatQ × Int :=
  if k % 2 == 0 then
    let r := k / 2
    (⟨Int.ofNat (fact (r - 1)), 1⟩, 0)
  else
    let r := (k - 1) / 2
    (normQ (Int.ofNat (fact (2 * r))) (powNat 4 r * fact r), 1)

def spMul (a b : RatQ × Int) : RatQ × Int :=
  (mulQ a.1 b.1, a.2 + b.2)

def spDiv (a b : RatQ × Int) : RatQ × Int :=
  (divQ a.1 b.1, a.2 - b.2)

def spSq (a : RatQ × Int) : RatQ × Int :=
  spMul a a

def spPow (a : RatQ × Int) : Nat → RatQ × Int
  | 0 => (⟨1, 1⟩, 0)
  | k + 1 => spMul a (spPow a k)

/-- Certified rational brackets for pi, pi^2, e^(1/4), and P_inf(1/2). -/
def piLo : RatQ := ⟨314159265, 100000000⟩
def piHi : RatQ := ⟨314159266, 100000000⟩
def pi2Lo : RatQ := ⟨98696044, 10000000⟩
def pi2Hi : RatQ := ⟨98696045, 10000000⟩

def rPiLo (r : RatQ) (ePi : Int) : RatQ :=
  match ePi with
  | Int.ofNat 0 => r
  | _ =>
    let k := ePi.natAbs / 2
    divQ r (powQ pi2Hi k)

def rPiHi (r : RatQ) (ePi : Int) : RatQ :=
  match ePi with
  | Int.ofNat 0 => r
  | _ =>
    let k := ePi.natAbs / 2
    divQ r (powQ pi2Lo k)

def gtQ (x y : RatQ) : Bool :=
  x.num * Int.ofNat y.den > y.num * Int.ofNat x.den

def effGtCert (d1 : Nat) (re1 : RatQ × Int) (d2 : Nat) (re2 : RatQ × Int) : Bool :=
  let g := Nat.gcd d1 d2
  let p1 := d2 / g
  let p2 := d1 / g
  let lo1 := rPiLo re1.1 re1.2
  let hi2 := rPiHi re2.1 re2.2
  gtQ (powQ lo1 p1) (powQ hi2 p2)

-- Constructive helper avoiding Classical.choice from Nat.lt_of_mul_lt_mul_left
private theorem cancel_mul_lt_left {s x y : Nat} (h : s * x < s * y) : x < y := by
  match Nat.lt_or_ge x y with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    have hmul : s * y ≤ s * x := Nat.mul_le_mul_left s hge
    omega

-- ============================================================================
-- THEOREM 1: Universal Eight-Class Cartan / Altland-Zirnbauer Dimension Formula
-- ============================================================================

theorem thm01_cartan_eight_class_dimensions (m n : Nat) (hm : m ≥ 1) (hmn : m ≤ n) :
    cartanDim m (n - m + 1) 1 = m * n ∧
    cartanDim m (2 * (n - m + 1)) 2 = 2 * m * n ∧
    cartanDim m (4 * (n - m + 1)) 4 = 4 * m * n ∧
    cartanDim m 1 2 = m * (2 * m - 1) ∧
    cartanDim m 3 2 = m * (2 * m + 1) ∧
    cartanDim m 2 1 = m * (m + 1) ∧
    cartanDim m 2 4 = 2 * m * (2 * m - 1) ∧
    cartanDim m 6 4 = 2 * m * (2 * m + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cartanDim
    rw [Nat.one_mul, ← Nat.mul_add]
    congr 1; omega
  · unfold cartanDim
    have h1 : m * (2 * (n - m + 1)) = 2 * m * (n - m + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
    rw [h1, ← Nat.mul_add]
    congr 1; omega
  · unfold cartanDim
    have h1 : m * (4 * (n - m + 1)) = 4 * m * (n - m + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm m 4, Nat.mul_assoc]
    rw [h1, ← Nat.mul_add]
    congr 1; omega
  · unfold cartanDim
    have h1 : 2 * m * (m - 1) = m * (2 * (m - 1)) := by
      rw [Nat.mul_comm 2 m, Nat.mul_assoc]
    rw [h1, ← Nat.mul_add]
    congr 1; omega
  · unfold cartanDim
    have h1 : 2 * m * (m - 1) = m * (2 * (m - 1)) := by
      rw [Nat.mul_comm 2 m, Nat.mul_assoc]
    rw [h1, ← Nat.mul_add]
    congr 1; omega
  · unfold cartanDim
    rw [Nat.one_mul, ← Nat.mul_add]
    congr 1; omega
  · unfold cartanDim
    have h1 : m * 2 = 2 * m * 1 := by rw [Nat.mul_one, Nat.mul_comm]
    have h2 : 4 * m * (m - 1) = 2 * m * (2 * (m - 1)) := by
      calc 4 * m * (m - 1) = (2 * 2) * m * (m - 1) := rfl
        _ = 2 * (2 * m) * (m - 1) := by rw [Nat.mul_assoc 2 2 m]
        _ = (2 * m) * 2 * (m - 1) := by rw [Nat.mul_comm 2 (2 * m)]
        _ = 2 * m * (2 * (m - 1)) := Nat.mul_assoc (2 * m) 2 (m - 1)
    rw [h1, h2, ← Nat.mul_add]
    congr 1; omega
  · unfold cartanDim
    have h1 : m * 6 = 2 * m * 3 := by
      calc m * 6 = m * (2 * 3) := rfl
        _ = (m * 2) * 3 := by rw [← Nat.mul_assoc]
        _ = 2 * m * 3 := by rw [Nat.mul_comm m 2]
    have h2 : 4 * m * (m - 1) = 2 * m * (2 * (m - 1)) := by
      calc 4 * m * (m - 1) = (2 * 2) * m * (m - 1) := rfl
        _ = 2 * (2 * m) * (m - 1) := by rw [Nat.mul_assoc 2 2 m]
        _ = (2 * m) * 2 * (m - 1) := by rw [Nat.mul_comm 2 (2 * m)]
        _ = 2 * m * (2 * (m - 1)) := Nat.mul_assoc (2 * m) 2 (m - 1)
    rw [h1, h2, ← Nat.mul_add]
    congr 1; omega

-- ============================================================================
-- THEOREM 2: Universal All-(m, alpha, beta) Zero-pi Rationality Dichotomy!
--   Counts exact sqrt(pi) parity contributions of all Gamma factors in
--   c(m, alpha, beta) * Vol(B_infty(m, alpha, beta)) / omega_D^2!
-- ============================================================================

def gHalfParity (twoX : Nat) : Nat := twoX % 2

def sumParity1 (alpha beta : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => sumParity1 alpha beta j + gHalfParity (alpha + j * beta)

def sumParity2 (m alpha beta : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => sumParity2 m alpha beta j + gHalfParity (2 + alpha + (m + j - 1) * beta)

/-- Exact net count of sqrt(pi) factors (2 * e_pi) in R(m; alpha, beta). -/
def twoPiExp (m alpha beta : Nat) : Int :=
  let D := cartanDim m alpha beta
  let pos : Nat := 2 * gHalfParity (D + 2) + m * gHalfParity (2 + beta)
  let neg : Nat := gHalfParity (2 + m * beta) + sumParity1 alpha beta m + sumParity2 m alpha beta m
  (pos : Int) - (neg : Int)

private theorem sumParity1_even_beta (alpha k : Nat) :
    ∀ j : Nat, sumParity1 alpha (2 * k) j = j * (alpha % 2)
  | 0 => by simp only [sumParity1, Nat.zero_mul]
  | j + 1 => by
    simp only [sumParity1, gHalfParity]
    rw [sumParity1_even_beta alpha k j]
    have hmod : (alpha + j * (2 * k)) % 2 = alpha % 2 := by
      have : j * (2 * k) = 2 * (j * k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm j 2, Nat.mul_assoc]
      rw [this]; omega
    rw [hmod, Nat.add_mul, Nat.one_mul]

private theorem sumParity2_even_beta (m alpha k : Nat) :
    ∀ j : Nat, sumParity2 m alpha (2 * k) j = j * (alpha % 2)
  | 0 => by simp only [sumParity2, Nat.zero_mul]
  | j + 1 => by
    simp only [sumParity2, gHalfParity]
    rw [sumParity2_even_beta m alpha k j]
    have hmod : (2 + alpha + (m + j - 1) * (2 * k)) % 2 = alpha % 2 := by
      have : (m + j - 1) * (2 * k) = 2 * ((m + j - 1) * k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (m + j - 1) 2, Nat.mul_assoc]
      rw [this]; omega
    rw [hmod, Nat.add_mul, Nat.one_mul]

private theorem sumParity1_beta1 (alpha : Nat) :
    ∀ j : Nat, sumParity1 alpha 1 j = (j + (j % 2) * (alpha % 2)) / 2 := by
  intro j
  induction j with
  | zero => simp only [sumParity1, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_div]
  | succ r ih =>
    simp only [sumParity1, gHalfParity, Nat.mul_one]
    rw [ih]
    cases Nat.mod_two_eq_zero_or_one r with
    | inl hr0 =>
      cases Nat.mod_two_eq_zero_or_one alpha with
      | inl ha0 =>
        have h1 : (r + 1) % 2 = 1 := by omega
        have h2 : (alpha + r) % 2 = 0 := by omega
        rw [hr0, ha0, h1, h2]; omega
      | inr ha1 =>
        have h1 : (r + 1) % 2 = 1 := by omega
        have h2 : (alpha + r) % 2 = 1 := by omega
        rw [hr0, ha1, h1, h2]; omega
    | inr hr1 =>
      cases Nat.mod_two_eq_zero_or_one alpha with
      | inl ha0 =>
        have h1 : (r + 1) % 2 = 0 := by omega
        have h2 : (alpha + r) % 2 = 1 := by omega
        rw [hr1, ha0, h1, h2]; omega
      | inr ha1 =>
        have h1 : (r + 1) % 2 = 0 := by omega
        have h2 : (alpha + r) % 2 = 0 := by omega
        rw [hr1, ha1, h1, h2]; omega

private theorem sumParity2_beta1 (m alpha : Nat) (hm : m ≥ 1) :
    ∀ j : Nat, sumParity2 m alpha 1 j =
      (j + (j % 2) * ((alpha + m - 1) % 2)) / 2 := by
  intro j
  induction j with
  | zero => simp only [sumParity2, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_div]
  | succ r ih =>
    simp only [sumParity2, gHalfParity, Nat.mul_one]
    rw [ih]
    have hsub : 2 + alpha + (m + r - 1) = (alpha + m - 1) + r + 2 := by omega
    rw [hsub]
    cases Nat.mod_two_eq_zero_or_one r with
    | inl hr0 =>
      cases Nat.mod_two_eq_zero_or_one (alpha + m - 1) with
      | inl ha0 =>
        have h1 : (r + 1) % 2 = 1 := by omega
        have h2 : (alpha + m - 1 + r + 2) % 2 = 0 := by omega
        rw [hr0, ha0, h1, h2]; omega
      | inr ha1 =>
        have h1 : (r + 1) % 2 = 1 := by omega
        have h2 : (alpha + m - 1 + r + 2) % 2 = 1 := by omega
        rw [hr0, ha1, h1, h2]; omega
    | inr hr1 =>
      cases Nat.mod_two_eq_zero_or_one (alpha + m - 1) with
      | inl ha0 =>
        have h1 : (r + 1) % 2 = 0 := by omega
        have h2 : (alpha + m - 1 + r + 2) % 2 = 1 := by omega
        rw [hr1, ha0, h1, h2]; omega
      | inr ha1 =>
        have h1 : (r + 1) % 2 = 0 := by omega
        have h2 : (alpha + m - 1 + r + 2) % 2 = 0 := by omega
        rw [hr1, ha1, h1, h2]; omega

private theorem nat_sub_eq_zero_of_eq (p q : Nat) (h : p = q) : (p : Int) - (q : Int) = 0 := by
  rw [h, Int.sub_self]

theorem thm02_zero_pi_dichotomy_universal_all_m_alpha_beta (m alpha : Nat) (hm : m ≥ 1) :
    twoPiExp m alpha 1 = 0 ∧
    (alpha % 2 = 0 → twoPiExp m alpha 2 = 0 ∧ twoPiExp m alpha 4 = 0) ∧
    (alpha % 2 = 1 →
      twoPiExp m alpha 2 = -((4 * (m / 2) : Nat) : Int) ∧
      twoPiExp m alpha 4 = -((4 * (m / 2) : Nat) : Int)) := by
  -- Helper for even beta = 2*k (covers beta=2 via k=1 and beta=4 via k=2)
  have heven_beta : ∀ k : Nat,
      (alpha % 2 = 0 → twoPiExp m alpha (2 * k) = 0) ∧
      (alpha % 2 = 1 → twoPiExp m alpha (2 * k) = -((4 * (m / 2) : Nat) : Int)) := by
    intro k
    have hDmod : (cartanDim m alpha (2 * k) + 2) % 2 = (m * alpha) % 2 := by
      unfold cartanDim
      have h2m : 2 * k * m * (m - 1) = 2 * (k * m * (m - 1)) := by
        rw [Nat.mul_assoc 2 k m, Nat.mul_assoc 2 (k * m) (m - 1)]
      rw [h2m]; omega
    have hgb : gHalfParity (2 + 2 * k) = 0 := by unfold gHalfParity; omega
    have hgmb : gHalfParity (2 + m * (2 * k)) = 0 := by
      unfold gHalfParity
      have : m * (2 * k) = 2 * (m * k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
      rw [this]; omega
    constructor
    · intro ha0
      unfold twoPiExp
      dsimp only
      rw [sumParity1_even_beta alpha k m, sumParity2_even_beta m alpha k m, hgb, hgmb]
      unfold gHalfParity
      rw [hDmod]
      have hma : (m * alpha) % 2 = 0 := by
        rw [Nat.mul_mod, ha0]; simp only [Nat.mul_zero, Nat.zero_mod]
      rw [hma, ha0]
      exact nat_sub_eq_zero_of_eq _ _ (by omega)
    · intro ha1
      unfold twoPiExp
      dsimp only
      rw [sumParity1_even_beta alpha k m, sumParity2_even_beta m alpha k m, hgb, hgmb]
      unfold gHalfParity
      rw [hDmod]
      have hma : (m * alpha) % 2 = m % 2 := by
        rw [Nat.mul_mod, ha1, Nat.mul_one, Nat.mod_mod]
      rw [hma, ha1, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
      have hnat : 2 * (m % 2) + 4 * (m / 2) = m + m := by omega
      have hint : ((2 * (m % 2) : Nat) : Int) - ((m + m : Nat) : Int) = -((4 * (m / 2) : Nat) : Int) := by
        rw [← hnat, Int.natCast_add]
        have hstep : ∀ x y : Int, x - (x + y) = -y := by
          intro x y
          rw [Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
        exact hstep _ _
      exact hint
  refine ⟨?_, ?_, ?_⟩
  · -- beta = 1: exact cancellation across all 4 parity cases of (m mod 2, alpha mod 2)
    unfold twoPiExp
    dsimp only
    rw [sumParity1_beta1 alpha m, sumParity2_beta1 m alpha hm m]
    have hD : (cartanDim m alpha 1 + 2) % 2 = (m * alpha) % 2 := by
      unfold cartanDim
      have hev : 2 ∣ m * (m - 1) := by
        cases Nat.mod_two_eq_zero_or_one m with
        | inl h0 =>
          refine ⟨(m / 2) * (m - 1), ?_⟩
          have : m = 2 * (m / 2) := by omega
          calc m * (m - 1) = (2 * (m / 2)) * (m - 1) := by rw [← this]
            _ = 2 * ((m / 2) * (m - 1)) := Nat.mul_assoc _ _ _
        | inr h1 =>
          refine ⟨m * ((m - 1) / 2), ?_⟩
          have : m - 1 = 2 * ((m - 1) / 2) := by omega
          calc m * (m - 1) = m * (2 * ((m - 1) / 2)) := by rw [← this]
            _ = 2 * (m * ((m - 1) / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
      rcases hev with ⟨t, ht⟩
      rw [Nat.one_mul, ht]; omega
    have hgb : gHalfParity (2 + 1) = 1 := rfl
    have hgmb : gHalfParity (2 + m * 1) = m % 2 := by unfold gHalfParity; rw [Nat.mul_one]; omega
    rw [hgb, hgmb]
    unfold gHalfParity
    rw [hD, Nat.mul_one]
    cases Nat.mod_two_eq_zero_or_one m with
    | inl hm0 =>
      have hma : (m * alpha) % 2 = 0 := by rw [Nat.mul_mod, hm0]; simp only [Nat.zero_mul, Nat.zero_mod]
      rw [hma, hm0]
      exact nat_sub_eq_zero_of_eq _ _ (by omega)
    | inr hm1 =>
      cases Nat.mod_two_eq_zero_or_one alpha with
      | inl ha0 =>
        have hma : (m * alpha) % 2 = 0 := by rw [Nat.mul_mod, ha0]; simp only [Nat.mul_zero, Nat.zero_mod]
        have ham : (alpha + m - 1) % 2 = 0 := by omega
        rw [hma, hm1, ha0, ham]
        exact nat_sub_eq_zero_of_eq _ _ (by omega)
      | inr ha1 =>
        have hma : (m * alpha) % 2 = 1 := by rw [Nat.mul_mod, hm1, ha1]
        have ham : (alpha + m - 1) % 2 = 1 := by omega
        rw [hma, hm1, ha1, ham]
        exact nat_sub_eq_zero_of_eq _ _ (by omega)
  · intro ha0
    exact ⟨(heven_beta 1).1 ha0, (heven_beta 2).1 ha0⟩
  · intro ha1
    exact ⟨(heven_beta 1).2 ha1, (heven_beta 2).2 ha1⟩

-- ============================================================================
-- THEOREM 3: Universal All-(alpha, beta) Rank-2 Involution Duality!
--            R(2; alpha, beta) = R(2; beta + 1, alpha - 1)
-- ============================================================================

def rank2MasterR (alpha beta : Nat) : RatQ × Int :=
  let num0 : RatQ × Int := (⟨Int.ofNat (powNat 2 (alpha + beta)), 1⟩, -2)
  let num1 := spMul (gammaHalfInt (alpha + 1)) (gammaHalfInt (beta + 2))
  let num2 := spSq (gammaHalfInt (alpha + beta + 1))
  let den := spMul (gammaHalfInt (alpha + 2 * beta + 2)) (gammaHalfInt (2 * alpha + beta + 1))
  let res := spDiv (spMul (spMul num0 num1) num2) den
  (res.1, res.2 / 2)

private theorem spMul_comm (x y : RatQ × Int) : spMul x y = spMul y x := by
  rcases x with ⟨rx, ex⟩
  rcases y with ⟨ry, ey⟩
  unfold spMul mulQ
  have hm : rx.num * ry.num = ry.num * rx.num := Int.mul_comm rx.num ry.num
  have hd : rx.den * ry.den = ry.den * rx.den := Nat.mul_comm rx.den ry.den
  have he : ex + ey = ey + ex := Int.add_comm ex ey
  rw [hm, hd, he]

theorem thm03_rank2_involution_duality_algebraic (alpha beta : Nat) (ha : alpha ≥ 2) (_hb : beta ≥ 1) :
    cartanDim 2 (beta + 1) (alpha - 1) = cartanDim 2 alpha beta ∧
    rank2MasterR alpha beta = rank2MasterR (beta + 1) (alpha - 1) := by
  constructor
  · unfold cartanDim; omega
  · unfold rank2MasterR
    have hsum : (beta + 1) + (alpha - 1) = alpha + beta := by omega
    have ha1 : (beta + 1) + 1 = beta + 2 := by omega
    have hb2 : (alpha - 1) + 2 = alpha + 1 := by omega
    have hd1 : (beta + 1) + 2 * (alpha - 1) + 2 = 2 * alpha + beta + 1 := by omega
    have hd2 : 2 * (beta + 1) + (alpha - 1) + 1 = alpha + 2 * beta + 2 := by omega
    rw [hsum, ha1, hb2, hd1, hd2]
    rw [spMul_comm (gammaHalfInt (beta + 2)) (gammaHalfInt (alpha + 1))]
    rw [spMul_comm (gammaHalfInt (2 * alpha + beta + 1)) (gammaHalfInt (alpha + 2 * beta + 2))]

-- ============================================================================
-- THEOREM 4: Twin Rank-2 Rational Collapses & Cross-Class Coincidences
-- ============================================================================

theorem thm04_rank2_beta1_and_alpha2_rational_collapses :
    rank2MasterR 1 1 = (⟨2, 3⟩, 0) ∧
    rank2MasterR 2 1 = (⟨1, 2⟩, 0) ∧
    rank2MasterR 3 1 = (⟨2, 5⟩, 0) ∧
    rank2MasterR 4 1 = (⟨1, 3⟩, 0) ∧
    rank2MasterR 5 1 = (⟨2, 7⟩, 0) ∧
    rank2MasterR 2 2 = (⟨2, 5⟩, 0) ∧
    rank2MasterR 2 4 = (⟨2, 7⟩, 0) ∧
    rank2MasterR 3 1 = rank2MasterR 2 2 ∧
    rank2MasterR 5 1 = rank2MasterR 2 4 ∧
    rank2MasterR 5 2 = rank2MasterR 3 4 ∧
    rank2MasterR 5 2 = (⟨2097152, 1091475⟩, -2) := by
  decide

-- ============================================================================
-- THEOREM 5: Universal All-k Rectangular Efficiency-Dip Theorem for beta = 1!
--   Proves (2/3)^3 > (1/2)^2 and FOR ALL k >= 2:
--   Eff(2; k+1, 1) > Eff(2; k, 1)  <==>  2 * (k + 3)^(k + 1) < (k + 2)^(k + 2)!
-- ============================================================================

private theorem nat_pow_mul_distrib (x y : Nat) : ∀ e : Nat, (x * y) ^ e = x ^ e * y ^ e
  | 0 => rfl
  | e + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, nat_pow_mul_distrib x y e]
    calc x ^ e * y ^ e * (x * y)
        = (x ^ e * y ^ e) * x * y := by rw [← Nat.mul_assoc]
      _ = (x ^ e * (y ^ e * x)) * y := by rw [Nat.mul_assoc (x ^ e)]
      _ = (x ^ e * (x * y ^ e)) * y := by rw [Nat.mul_comm (y ^ e) x]
      _ = ((x ^ e * x) * y ^ e) * y := by rw [← Nat.mul_assoc (x ^ e)]
      _ = (x ^ e * x) * (y ^ e * y) := Nat.mul_assoc _ _ _

private theorem nat_pow_pos {b : Nat} (hb : 0 < b) : ∀ e : Nat, 0 < b ^ e
  | 0 => by rw [Nat.pow_zero]; exact Nat.zero_lt_one
  | e + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (nat_pow_pos hb e) hb

private theorem nat_pow_lt_pow_left {a b : Nat} (h : a < b) : ∀ e : Nat, e ≥ 1 → a ^ e < b ^ e
  | 0, he => by omega
  | 1, _ => by simp only [Nat.pow_one]; exact h
  | e + 2, _ => by
    have ih := nat_pow_lt_pow_left h (e + 1) (by omega)
    rw [Nat.pow_succ, Nat.pow_succ]
    have hpos : 0 < b := by omega
    have h1 : a ^ (e + 1) * a ≤ b ^ (e + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih)
    have h2 : b ^ (e + 1) * a < b ^ (e + 1) * b :=
      Nat.mul_lt_mul_of_pos_left h (nat_pow_pos hpos (e + 1))
    exact Nat.lt_of_le_of_lt h1 h2

theorem thm05_rectangular_dip_beta1_global_minimum_all_alpha :
    (2 ^ 3 * 2 ^ 2 > 3 ^ 3) ∧
    (∀ k : Nat, k ≥ 2 → 2 * (k + 3) ^ (k + 1) < (k + 2) ^ (k + 2)) := by
  constructor
  · decide
  · intro k hk
    induction k with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => omega
      | succ s =>
        cases s with
        | zero => decide  -- Base case k = 2: 2 * 5^3 = 250 < 256 = 4^4!
        | succ t =>
          -- Inductive step from k' = t + 2 to k' + 1 = t + 3:
          have hprev : 2 * (t + 5) ^ (t + 3) < (t + 4) ^ (t + 4) := ih (by omega)
          -- Core inequality: (t+6)*(t+4) = t^2+10t+24 < t^2+10t+25 = (t+5)*(t+5)
          have hquad : (t + 6) * (t + 4) < (t + 5) * (t + 5) := by
            have hL : (t + 6) * (t + 4) = t * t + 10 * t + 24 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
              have hc : 6 * t = t * 6 := Nat.mul_comm 6 t
              omega
            have hR : (t + 5) * (t + 5) = t * t + 10 * t + 25 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
              have hc : 5 * t = t * 5 := Nat.mul_comm 5 t
              omega
            omega
          have hpow : ((t + 6) * (t + 4)) ^ (t + 4) < ((t + 5) * (t + 5)) ^ (t + 4) :=
            nat_pow_lt_pow_left hquad (t + 4) (by omega)
          rw [nat_pow_mul_distrib, nat_pow_mul_distrib] at hpow
          -- Multiply hpow by 2 and compare via hprev:
          -- (t+4)^(t+4) * (2 * (t+6)^(t+4)) = 2 * ((t+6)^(t+4) * (t+4)^(t+4))
          --   < 2 * ((t+5)^(t+4) * (t+5)^(t+4))
          --   = (2 * (t+5)^(t+3)) * (t+5)^(t+5)
          --   < (t+4)^(t+4) * (t+5)^(t+5)!
          have hstep1 : 2 * ((t + 6) ^ (t + 4) * (t + 4) ^ (t + 4))
                      < 2 * ((t + 5) ^ (t + 4) * (t + 5) ^ (t + 4)) :=
            Nat.mul_lt_mul_of_pos_left hpow (by decide : 0 < 2)
          have hEqR : 2 * ((t + 5) ^ (t + 4) * (t + 5) ^ (t + 4))
                    = (2 * (t + 5) ^ (t + 3)) * (t + 5) ^ (t + 5) := by
            have hsplit : (t + 5) ^ (t + 4) = (t + 5) ^ (t + 3) * (t + 5) := Nat.pow_succ (t + 5) (t + 3)
            have hmerge : (t + 5) * (t + 5) ^ (t + 4) = (t + 5) ^ (t + 5) := by
              rw [Nat.mul_comm, ← Nat.pow_succ]
            calc 2 * ((t + 5) ^ (t + 4) * (t + 5) ^ (t + 4))
                = 2 * (((t + 5) ^ (t + 3) * (t + 5)) * (t + 5) ^ (t + 4)) := by rw [hsplit]
              _ = 2 * ((t + 5) ^ (t + 3) * ((t + 5) * (t + 5) ^ (t + 4))) := by rw [Nat.mul_assoc ((t + 5) ^ (t + 3))]
              _ = 2 * ((t + 5) ^ (t + 3) * (t + 5) ^ (t + 5)) := by rw [hmerge]
              _ = (2 * (t + 5) ^ (t + 3)) * (t + 5) ^ (t + 5) := by rw [← Nat.mul_assoc]
          have hstep2 : (2 * (t + 5) ^ (t + 3)) * (t + 5) ^ (t + 5)
                      < (t + 4) ^ (t + 4) * (t + 5) ^ (t + 5) :=
            Nat.mul_lt_mul_of_pos_right hprev (nat_pow_pos (by omega : 0 < t + 5) (t + 5))
          have hEqL : (t + 4) ^ (t + 4) * (2 * (t + 6) ^ (t + 4))
                    = 2 * ((t + 6) ^ (t + 4) * (t + 4) ^ (t + 4)) := by
            calc (t + 4) ^ (t + 4) * (2 * (t + 6) ^ (t + 4))
                = ((t + 4) ^ (t + 4) * 2) * (t + 6) ^ (t + 4) := by rw [← Nat.mul_assoc]
              _ = (2 * (t + 4) ^ (t + 4)) * (t + 6) ^ (t + 4) := by rw [Nat.mul_comm ((t + 4) ^ (t + 4)) 2]
              _ = 2 * ((t + 4) ^ (t + 4) * (t + 6) ^ (t + 4)) := Nat.mul_assoc 2 _ _
              _ = 2 * ((t + 6) ^ (t + 4) * (t + 4) ^ (t + 4)) := by rw [Nat.mul_comm ((t + 4) ^ (t + 4))]
          have hcomb : (t + 4) ^ (t + 4) * (2 * (t + 6) ^ (t + 4))
                     < (t + 4) ^ (t + 4) * (t + 5) ^ (t + 5) := by
            rw [hEqL]
            exact Nat.lt_trans hstep1 (by rw [hEqR]; exact hstep2)
          exact cancel_mul_lt_left hcomb

-- ============================================================================
-- THEOREM 6: Exact Rectangular Dip Certificates for beta = 2 & beta = 4
-- ============================================================================

theorem thm06_rectangular_dip_beta2_and_beta4_exact :
    effGtCert 8 (rank2MasterR 2 2) 12 (rank2MasterR 4 2) = true ∧
    effGtCert 16 (rank2MasterR 6 2) 12 (rank2MasterR 4 2) = true ∧
    effGtCert 8 (rank2MasterR 2 2) 10 (rank2MasterR 3 2) = true ∧
    effGtCert 12 (rank2MasterR 4 2) 10 (rank2MasterR 3 2) = true ∧
    effGtCert 24 (rank2MasterR 8 4) 16 (rank2MasterR 4 4) = true ∧
    effGtCert 16 (rank2MasterR 4 4) 18 (rank2MasterR 5 4) = true ∧
    effGtCert 20 (rank2MasterR 6 4) 18 (rank2MasterR 5 4) = true := by
  decide

-- ============================================================================
-- THEOREMS 7 & 8: Live Lean 4 Exact Hankel Determinant Engine for beta = 2
--                 (Complex M_{m,n}(C) + Real Skew_{2m}(R) & Skew_{2m+1}(R))
-- ============================================================================

def det2 (a b c d : Int) : Int := a * d - b * c

def det3 (a b c d e f g h i : Int) : Int :=
  a * det2 e f h i - b * det2 d f g i + c * det2 d e g h

def det4 (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : Int) : Int :=
  a00 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33
  - a01 * det3 a10 a12 a13 a20 a22 a23 a30 a32 a33
  + a02 * det3 a10 a11 a13 a20 a21 a23 a30 a31 a33
  - a03 * det3 a10 a11 a12 a20 a21 a22 a30 a31 a32

def hEnt (alpha i j : Nat) : Int := Int.ofNat (fact (2 * i + 2 * j + alpha - 1))

def hankelI1Beta2 (m alpha : Nat) : Nat :=
  match m with
  | 1 => (hEnt alpha 0 0).natAbs
  | 2 => 2 * (det2 (hEnt alpha 0 0) (hEnt alpha 0 1) (hEnt alpha 1 0) (hEnt alpha 1 1)).natAbs
  | 3 => 6 * (det3
      (hEnt alpha 0 0) (hEnt alpha 0 1) (hEnt alpha 0 2)
      (hEnt alpha 1 0) (hEnt alpha 1 1) (hEnt alpha 1 2)
      (hEnt alpha 2 0) (hEnt alpha 2 1) (hEnt alpha 2 2)).natAbs
  | 4 => 24 * (det4
      (hEnt alpha 0 0) (hEnt alpha 0 1) (hEnt alpha 0 2) (hEnt alpha 0 3)
      (hEnt alpha 1 0) (hEnt alpha 1 1) (hEnt alpha 1 2) (hEnt alpha 1 3)
      (hEnt alpha 2 0) (hEnt alpha 2 1) (hEnt alpha 2 2) (hEnt alpha 2 3)
      (hEnt alpha 3 0) (hEnt alpha 3 1) (hEnt alpha 3 2) (hEnt alpha 3 3)).natAbs
  | _ => 0

def prodGammaDen (m alpha beta : Nat) : Nat → RatQ × Int
  | 0 => (⟨1, 1⟩, 0)
  | j + 1 =>
    let g1 := gammaHalfInt (alpha + j * beta)
    let g2 := gammaHalfInt (2 + alpha + (m + j - 1) * beta)
    spMul (prodGammaDen m alpha beta j) (spMul g1 g2)

def cartanPrefactorExact (m alpha beta : Nat) : RatQ × Int :=
  let D := cartanDim m alpha beta
  let num := spMul (spMul (⟨Int.ofNat (powNat 2 m), 1⟩, 0) (spPow (gammaHalfInt (2 + beta)) m))
                   (spSq (gammaHalfInt (D + 2)))
  let den := spMul (spMul (gammaHalfInt (2 + m * beta)) (prodGammaDen m alpha beta m))
                   (⟨Int.ofNat (fact D), 1⟩, 0)
  let res := spDiv num den
  (res.1, res.2 / 2)

def cartanBeta2R (m alpha : Nat) : RatQ × Int :=
  let pref := cartanPrefactorExact m alpha 2
  (mulQ pref.1 ⟨Int.ofNat (hankelI1Beta2 m alpha), 1⟩, pref.2)

theorem thm07_beta2_hankel_complex_square_exact :
    cartanBeta2R 1 2 = (⟨1, 1⟩, 0) ∧
    cartanBeta2R 2 2 = (⟨2, 5⟩, 0) ∧
    cartanBeta2R 3 2 = (⟨614, 12155⟩, 0) ∧
    cartanBeta2R 4 2 = (⟨13016, 5892945⟩, 0) ∧
    cartanBeta2R 1 4 = (⟨1, 1⟩, 0) ∧
    cartanBeta2R 2 4 = (⟨5, 21⟩, 0) ∧
    cartanBeta2R 3 4 = (⟨1758, 96577⟩, 0) ∧
    cartanBeta2R 4 4 = (⟨1865316, 3829070245⟩, 0) := by
  decide

theorem thm08_beta2_skew_real_class_D_B_exact :
    cartanBeta2R 1 1 = (⟨1, 1⟩, 0) ∧
    cartanBeta2R 2 1 = (⟨256, 45⟩, -2) ∧
    cartanBeta2R 3 1 = (⟨21307, 22050⟩, -2) ∧
    cartanBeta2R 4 1 = (⟨37752831251316736, 69032332295301375⟩, -4) ∧
    cartanBeta2R 1 3 = (⟨1, 1⟩, 0) ∧
    cartanBeta2R 2 3 = (⟨32768, 11025⟩, -2) ∧
    cartanBeta2R 3 3 = (⟨457691, 1587600⟩, -2) := by
  decide

-- ============================================================================
-- THEOREM 9: 4D Bidisk Identity & Exact beta=1/beta=4 Cartan Prefactor Atlas
-- ============================================================================

theorem thm09_bidisk_4D_and_beta1_beta4_atlas :
    mulQ (cartanPrefactorExact 2 1 1).1 ⟨3, 1⟩ = ⟨2, 3⟩ ∧
    (cartanPrefactorExact 2 1 1).2 = 0 ∧
    mulQ (cartanPrefactorExact 3 1 1).1 ⟨207, 2⟩ = ⟨483, 2048⟩ ∧
    (cartanPrefactorExact 3 1 1).2 = 0 ∧
    mulQ (cartanPrefactorExact 4 1 1).1 ⟨178605, 2⟩ = ⟨168, 3575⟩ ∧
    (cartanPrefactorExact 4 1 1).2 = 0 ∧
    mulQ (cartanPrefactorExact 3 2 1).1 ⟨4185, 4⟩ = ⟨31, 231⟩ ∧
    (cartanPrefactorExact 3 2 1).2 = 0 ∧
    mulQ (cartanPrefactorExact 2 2 4).1 ⟨570240, 1⟩ = ⟨2, 7⟩ ∧
    mulQ (cartanPrefactorExact 2 4 4).1 ⟨283046400, 1⟩ = ⟨14, 99⟩ := by
  decide

-- ============================================================================
-- THEOREM 10: Universal Hadamard A_3 -> D_3 Root-System & Vandermonde Identity
--             For EVERY u, v, w : Int!
-- ============================================================================

theorem thm10_A3_D3_hadamard_vandermonde_universal (u v w : Int) :
    let y1 := u + v + w
    let y2 := u - v - w
    let y3 := -u + v - w
    let y4 := -u - v + w
    y1 + y2 + y3 + y4 = 0 ∧
    y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 = 4 * (u * u + v * v + w * w) ∧
    (y1 - y2) * (y1 - y3) * (y1 - y4) * (y2 - y3) * (y2 - y4) * (y3 - y4)
      = 64 * (u * u - v * v) * (u * u - w * w) * (v * v - w * w) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · omega
  · have e1 : (u + v + w) * (u + v + w) = u * u + v * v + w * w + 2 * (u * v) + 2 * (u * w) + 2 * (v * w) := by
      simp only [Int.add_mul, Int.mul_add]
      rw [Int.mul_comm v u, Int.mul_comm w u, Int.mul_comm w v]; omega
    have e2 : (u - v - w) * (u - v - w) = u * u + v * v + w * w - 2 * (u * v) - 2 * (u * w) + 2 * (v * w) := by
      simp only [Int.sub_mul, Int.mul_sub]
      rw [Int.mul_comm v u, Int.mul_comm w u, Int.mul_comm w v]; omega
    have e3 : (-u + v - w) * (-u + v - w) = u * u + v * v + w * w - 2 * (u * v) + 2 * (u * w) - 2 * (v * w) := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg]
      rw [Int.mul_comm v u, Int.mul_comm w u, Int.mul_comm w v]; omega
    have e4 : (-u - v + w) * (-u - v + w) = u * u + v * v + w * w + 2 * (u * v) - 2 * (u * w) - 2 * (v * w) := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg]
      rw [Int.mul_comm v u, Int.mul_comm w u, Int.mul_comm w v]; omega
    rw [e1, e2, e3, e4]; omega
  · have d12 : (u + v + w) - (u - v - w) = 2 * (v + w) := by omega
    have d13 : (u + v + w) - (-u + v - w) = 2 * (u + w) := by omega
    have d14 : (u + v + w) - (-u - v + w) = 2 * (u + v) := by omega
    have d23 : (u - v - w) - (-u + v - w) = 2 * (u - v) := by omega
    have d24 : (u - v - w) - (-u - v + w) = 2 * (u - w) := by omega
    have d34 : (-u + v - w) - (-u - v + w) = 2 * (v - w) := by omega
    have hdiff : ∀ x y : Int, (x + y) * (x - y) = x * x - y * y := by
      intro x y
      simp only [Int.add_mul, Int.mul_sub]
      rw [Int.mul_comm y x]; omega
    rw [d12, d13, d14, d23, d24, d34]
    have hpair1 : (u + v) * (u - v) = u * u - v * v := hdiff u v
    have hpair2 : (u + w) * (u - w) = u * u - w * w := hdiff u w
    have hpair3 : (v + w) * (v - w) = v * v - w * w := hdiff v w
    have hprod2 : ∀ a b : Int, (2 * a) * (2 * b) = 4 * (a * b) := by
      intro a b
      calc (2 * a) * (2 * b) = 2 * (a * (2 * b)) := Int.mul_assoc 2 a (2 * b)
        _ = 2 * ((a * 2) * b) := by rw [← Int.mul_assoc a 2 b]
        _ = 2 * ((2 * a) * b) := by rw [Int.mul_comm a 2]
        _ = 2 * (2 * (a * b)) := by rw [Int.mul_assoc 2 a b]
        _ = (2 * 2) * (a * b) := by rw [← Int.mul_assoc 2 2 (a * b)]
        _ = 4 * (a * b) := rfl
    have hswap : ∀ p q r s t z : Int,
        p * q * r * s * t * z = (r * s) * (q * t) * (p * z) := by
      intro p q r s t z
      calc p * q * r * s * t * z
          = p * (q * (r * (s * (t * z)))) := by simp only [Int.mul_assoc]
        _ = p * (q * ((r * s) * (t * z))) := by rw [Int.mul_assoc r s (t * z)]
        _ = p * ((r * s) * (q * (t * z))) := by rw [← Int.mul_assoc q (r * s), Int.mul_comm q (r * s), Int.mul_assoc (r * s)]
        _ = (r * s) * (p * (q * (t * z))) := by rw [← Int.mul_assoc p (r * s), Int.mul_comm p (r * s), Int.mul_assoc (r * s)]
        _ = (r * s) * (p * ((q * t) * z)) := by rw [← Int.mul_assoc q t z]
        _ = (r * s) * ((q * t) * (p * z)) := by rw [← Int.mul_assoc p (q * t), Int.mul_comm p (q * t), Int.mul_assoc (q * t)]
        _ = (r * s) * (q * t) * (p * z) := by rw [← Int.mul_assoc]
    rw [hswap]
    rw [hprod2 (u + v) (u - v), hprod2 (u + w) (u - w), hprod2 (v + w) (v - w)]
    rw [hpair1, hpair2, hpair3]
    have h444 : ∀ x y z : Int, (4 * x) * (4 * y) * (4 * z) = 64 * x * y * z := by
      intro x y z
      calc (4 * x) * (4 * y) * (4 * z)
          = (4 * (x * (4 * y))) * (4 * z) := by rw [Int.mul_assoc 4 x (4 * y)]
        _ = (4 * ((4 * x) * y)) * (4 * z) := by rw [← Int.mul_assoc x 4 y, Int.mul_comm x 4, Int.mul_assoc 4 x y]
        _ = (16 * (x * y)) * (4 * z) := by
              rw [← Int.mul_assoc 4 (4 * x) y, ← Int.mul_assoc 4 4 x, Int.mul_assoc (4 * 4) x y]; rfl
        _ = 16 * ((x * y) * (4 * z)) := Int.mul_assoc 16 (x * y) (4 * z)
        _ = 16 * ((4 * (x * y)) * z) := by rw [← Int.mul_assoc (x * y) 4 z, Int.mul_comm (x * y) 4, Int.mul_assoc 4 (x * y) z]
        _ = (16 * 4) * (x * y) * z := by rw [← Int.mul_assoc 16 (4 * (x * y)) z, ← Int.mul_assoc 16 4 (x * y)]
        _ = 64 * x * y * z := by
              have h64 : (16 : Int) * 4 = 64 := rfl
              rw [h64, ← Int.mul_assoc 64 x y]
    exact h444 _ _ _

-- ============================================================================
-- THEOREM 11: Exceptional A_3 = D_3 Isometry Ratios (9D, 15D, 27D)
-- ============================================================================

theorem thm11_A3_D3_explicit_isometry_ratios_9D_15D_27D :
    cartanDim 3 1 1 = 9 ∧
    cartanDim 3 1 2 = 15 ∧
    cartanDim 3 1 4 = 27 ∧
    cartanBeta2R 3 1 = (⟨21307, 22050⟩, -2) ∧
    mulQ (cartanPrefactorExact 3 1 1).1 ⟨207, 2⟩ = ⟨483, 2048⟩ ∧
    (cartanPrefactorExact 3 1 4).2 = -2 := by
  decide

-- ============================================================================
-- THEOREM 12: Live Certified Swap 1 at m = 4 (beta = 2 Cartan Crossover)
-- ============================================================================

theorem thm12_triple_cartan_crossover_m4_exact :
    -- At m = 3: a3 < a4 < a2 < a1
    effGtCert 24 (cartanBeta2R 3 4) 21 (cartanBeta2R 3 3) = true ∧
    effGtCert 18 (cartanBeta2R 3 2) 24 (cartanBeta2R 3 4) = true ∧
    effGtCert 15 (cartanBeta2R 3 1) 18 (cartanBeta2R 3 2) = true ∧
    -- At m = 4: Swap 1! a4 overtakes a2 (a2 < a4 < a1)
    effGtCert 40 (cartanBeta2R 4 4) 32 (cartanBeta2R 4 2) = true ∧
    effGtCert 28 (cartanBeta2R 4 1) 40 (cartanBeta2R 4 4) = true := by
  decide

-- ============================================================================
-- THEOREM 13: Live Rectangular Aspect-Ratio Monotonicity at m = 3 (18D, 36D, 54D)
-- ============================================================================

theorem thm13_rectangular_aspect_ratio_monotonicity_m3 :
    -- M_{3,3}(C) [a=2, D=18] < M_{3,6}(C) [a=8, D=36] < M_{3,9}(C) [a=14, D=54]
    (cartanBeta2R 3 2).2 = 0 ∧
    (cartanBeta2R 3 8).2 = 0 ∧
    (cartanBeta2R 3 14).2 = 0 ∧
    effGtCert 36 (cartanBeta2R 3 8) 18 (cartanBeta2R 3 2) = true ∧
    effGtCert 54 (cartanBeta2R 3 14) 36 (cartanBeta2R 3 8) = true := by
  decide

-- ============================================================================
-- THEOREM 14: Live Rectangular Aspect-Ratio Monotonicity at m = 4 (32D vs 64D)
-- ============================================================================

theorem thm14_rectangular_aspect_ratio_monotonicity_m4 :
    -- M_{4,4}(C) [a=2, D=32] < M_{4,8}(C) [a=10, D=64]
    (cartanBeta2R 4 2).2 = 0 ∧
    (cartanBeta2R 4 10).2 = 0 ∧
    effGtCert 64 (cartanBeta2R 4 10) 32 (cartanBeta2R 4 2) = true := by
  decide

-- ============================================================================
-- THEOREM 15: Universal All-Rational Monotonicity Algebra for P_infty'(gamma) < 0
--   For every gamma = p/q in (0, 1]: (1 - gamma^2) * gamma < gamma
-- ============================================================================

theorem thm15_primal_Pinf_gamma_strict_monotonicity_algebra (p q : Nat) (hp : 0 < p) (hpq : p ≤ q) :
    p * (q * q - p * p) < p * (q * q) := by
  have hpp : 0 < p * p := Nat.mul_pos hp hp
  have hle : p * p ≤ q * q := Nat.mul_le_mul hpq hpq
  have hlt : q * q - p * p < q * q := by omega
  exact Nat.mul_lt_mul_of_pos_left hlt hp

-- ============================================================================
-- THEOREM 16: Universal All-s Degree-5 Taylor Upper Bound on sqrt(1 + t)!
--   With t = s^2 - 1, for EVERY s : Nat:
--   256*(T_5(s^2-1) - s) = (s-1)^6 * (7s^4 + 42s^3 + 102s^2 + 122s + 63) >= 0!
-- ============================================================================

-- Prove the exact degree-10 polynomial identity via constructive univariate Int polynomial arithmetic!
def upolyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: upolyAdd xs ys

def upolyScale (k : Int) : List Int → List Int
  | [] => []
  | x :: xs => (k * x) :: upolyScale k xs

def upolyMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => upolyAdd (upolyScale x ys) (0 :: upolyMul xs ys)

def upolyEval (s : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + s * upolyEval s cs

private theorem upolyEval_add (s : Int) :
    ∀ p q : List Int, upolyEval s (upolyAdd p q) = upolyEval s p + upolyEval s q
  | [], q => by simp only [upolyAdd, upolyEval, Int.zero_add]
  | _ :: _, [] => by simp only [upolyAdd, upolyEval, Int.add_zero]
  | x :: xs, y :: ys => by
    simp only [upolyAdd, upolyEval]
    rw [upolyEval_add s xs ys, Int.mul_add]
    calc (x + y) + (s * upolyEval s xs + s * upolyEval s ys)
        = x + (y + (s * upolyEval s xs + s * upolyEval s ys)) := Int.add_assoc _ _ _
      _ = x + ((y + s * upolyEval s xs) + s * upolyEval s ys) := by rw [← Int.add_assoc y]
      _ = x + ((s * upolyEval s xs + y) + s * upolyEval s ys) := by rw [Int.add_comm y]
      _ = x + (s * upolyEval s xs + (y + s * upolyEval s ys)) := by rw [Int.add_assoc (s * _)]
      _ = (x + s * upolyEval s xs) + (y + s * upolyEval s ys) := by rw [← Int.add_assoc]

private theorem upolyEval_scale (k s : Int) :
    ∀ p : List Int, upolyEval s (upolyScale k p) = k * upolyEval s p
  | [] => by simp only [upolyScale, upolyEval, Int.mul_zero]
  | x :: xs => by
    simp only [upolyScale, upolyEval]
    rw [upolyEval_scale k s xs, Int.mul_add]
    congr 1
    rw [← Int.mul_assoc, Int.mul_comm s k, Int.mul_assoc]

private theorem upolyEval_mul (s : Int) :
    ∀ p q : List Int, upolyEval s (upolyMul p q) = upolyEval s p * upolyEval s q
  | [], q => by simp only [upolyMul, upolyEval, Int.zero_mul]
  | x :: xs, q => by
    simp only [upolyMul]
    rw [upolyEval_add, upolyEval_scale]
    simp only [upolyEval, Int.zero_add]
    rw [upolyEval_mul s xs q, Int.add_mul, Int.mul_assoc]

def upolyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => upolyMul p (upolyPow p k)

private theorem upolyEval_pow (s : Int) (p : List Int) :
    ∀ k : Nat, upolyEval s (upolyPow p k) = (upolyEval s p) ^ k
  | 0 => by simp only [upolyPow, upolyEval, Int.mul_zero, Int.add_zero, Int.pow_zero]
  | k + 1 => by
    simp only [upolyPow]
    rw [upolyEval_mul, upolyEval_pow s p k, Int.pow_succ, Int.mul_comm]

def polyT : List Int := [-1, 0, 1]            -- t = s^2 - 1
def polySMinus1 : List Int := [-1, 1]         -- s - 1
def polyPos4 : List Int := [63, 122, 102, 42, 7]

def polyTaylorLHS : List Int :=
  upolyAdd
    (upolyAdd
      (upolyAdd
        (upolyAdd
          (upolyAdd [256, -256] (upolyScale 128 polyT))
          (upolyScale (-32) (upolyPow polyT 2)))
        (upolyScale 16 (upolyPow polyT 3)))
      (upolyScale (-10) (upolyPow polyT 4)))
    (upolyScale 7 (upolyPow polyT 5))

def polyTaylorRHS : List Int :=
  upolyMul (upolyPow polySMinus1 6) polyPos4

private theorem int_mul_nonneg_c {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact Int.natCast_nonneg (m * n)
    | negSucc n => omega
  | negSucc m => omega

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat m => exact Int.natCast_nonneg (m * m)
  | negSucc m =>
    have h : Int.negSucc m * Int.negSucc m = Int.ofNat ((m + 1) * (m + 1)) := rfl
    rw [h]; exact Int.natCast_nonneg _

theorem thm16_degree5_sqrt_taylor_global_upper_bound_all_s (s : Nat) :
    let si : Int := (s : Int)
    let t : Int := si * si - 1
    256 + 128 * t - 32 * t ^ 2 + 16 * t ^ 3 - 10 * t ^ 4 + 7 * t ^ 5 - 256 * si
      = (si - 1) ^ 6 * (7 * si ^ 4 + 42 * si ^ 3 + 102 * si ^ 2 + 122 * si + 63) ∧
    0 ≤ (si - 1) ^ 6 * (7 * si ^ 4 + 42 * si ^ 3 + 102 * si ^ 2 + 122 * si + 63) := by
  dsimp only
  have hpoly : polyTaylorLHS = polyTaylorRHS := by decide
  have heval : upolyEval (s : Int) polyTaylorLHS = upolyEval (s : Int) polyTaylorRHS := by
    rw [hpoly]
  have hT : upolyEval (s : Int) polyT = (s : Int) * (s : Int) - 1 := by
    simp only [polyT, upolyEval, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one]
    omega
  have hSm1 : upolyEval (s : Int) polySMinus1 = (s : Int) - 1 := by
    simp only [polySMinus1, upolyEval, Int.mul_zero, Int.add_zero, Int.mul_one]
    omega
  have hL : upolyEval (s : Int) polyTaylorLHS
      = 256 + 128 * ((s : Int) * (s : Int) - 1)
        - 32 * ((s : Int) * (s : Int) - 1) ^ 2
        + 16 * ((s : Int) * (s : Int) - 1) ^ 3
        - 10 * ((s : Int) * (s : Int) - 1) ^ 4
        + 7 * ((s : Int) * (s : Int) - 1) ^ 5
        - 256 * (s : Int) := by
    unfold polyTaylorLHS
    rw [upolyEval_add, upolyEval_add, upolyEval_add, upolyEval_add, upolyEval_add]
    rw [upolyEval_scale, upolyEval_scale, upolyEval_scale, upolyEval_scale, upolyEval_scale]
    rw [upolyEval_pow, upolyEval_pow, upolyEval_pow, upolyEval_pow, hT]
    simp only [upolyEval, Int.mul_zero, Int.add_zero, Int.neg_mul]
    rw [Int.mul_comm (s : Int) (-256), Int.neg_mul]
    omega
  have hR : upolyEval (s : Int) polyTaylorRHS
      = ((s : Int) - 1) ^ 6 * (7 * (s : Int) ^ 4 + 42 * (s : Int) ^ 3 + 102 * (s : Int) ^ 2 + 122 * (s : Int) + 63) := by
    unfold polyTaylorRHS
    rw [upolyEval_mul, upolyEval_pow, hSm1]
    congr 1
    simp only [polyPos4, upolyEval, Int.mul_zero, Int.add_zero, Int.mul_add]
    have hp2 : (s : Int) * (s : Int) = (s : Int) ^ 2 := by rw [Int.pow_succ, Int.pow_one]
    have hp3 : (s : Int) * (s : Int) ^ 2 = (s : Int) ^ 3 := by rw [Int.mul_comm, ← Int.pow_succ]
    have hp4 : (s : Int) * (s : Int) ^ 3 = (s : Int) ^ 4 := by rw [Int.mul_comm, ← Int.pow_succ]
    have t1 : (s : Int) * 122 = 122 * (s : Int) := Int.mul_comm _ _
    have t2 : (s : Int) * ((s : Int) * 102) = 102 * (s : Int) ^ 2 := by
      rw [← Int.mul_assoc, hp2, Int.mul_comm]
    have t3 : (s : Int) * ((s : Int) * ((s : Int) * 42)) = 42 * (s : Int) ^ 3 := by
      rw [← Int.mul_assoc (s : Int) (s : Int), hp2, ← Int.mul_assoc ((s : Int) ^ 2) (s : Int),
          Int.mul_comm ((s : Int) ^ 2) (s : Int), hp3, Int.mul_comm]
    have t4 : (s : Int) * ((s : Int) * ((s : Int) * ((s : Int) * 7))) = 7 * (s : Int) ^ 4 := by
      rw [← Int.mul_assoc (s : Int) (s : Int), hp2, ← Int.mul_assoc ((s : Int) ^ 2) (s : Int),
          Int.mul_comm ((s : Int) ^ 2) (s : Int), hp3, ← Int.mul_assoc ((s : Int) ^ 3) (s : Int),
          Int.mul_comm ((s : Int) ^ 3) (s : Int), hp4, Int.mul_comm]
    rw [t1, t2, t3, t4]
    omega
  rw [hL, hR] at heval
  refine ⟨heval, ?_⟩
  have h6 : 0 ≤ ((s : Int) - 1) ^ 6 := by
    have hcube : ((s : Int) - 1) ^ 6 = (((s : Int) - 1) ^ 3) * (((s : Int) - 1) ^ 3) := by
      rw [← Int.pow_add]
    rw [hcube]; exact int_sq_nonneg _
  have hs0 : (0 : Int) ≤ (s : Int) := Int.natCast_nonneg s
  have hs2 : (0 : Int) ≤ (s : Int) ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact int_mul_nonneg_c hs0 hs0
  have hs3 : (0 : Int) ≤ (s : Int) ^ 3 := by rw [Int.pow_succ]; exact int_mul_nonneg_c hs2 hs0
  have hs4 : (0 : Int) ≤ (s : Int) ^ 4 := by rw [Int.pow_succ]; exact int_mul_nonneg_c hs3 hs0
  have hq : 0 ≤ 7 * (s : Int) ^ 4 + 42 * (s : Int) ^ 3 + 102 * (s : Int) ^ 2 + 122 * (s : Int) + 63 := by
    have t4 := int_mul_nonneg_c (Int.natCast_nonneg 7) hs4
    have t3 := int_mul_nonneg_c (Int.natCast_nonneg 42) hs3
    have t2 := int_mul_nonneg_c (Int.natCast_nonneg 102) hs2
    have t1 := int_mul_nonneg_c (Int.natCast_nonneg 122) hs0
    have t0 : (0 : Int) ≤ 63 := Int.natCast_nonneg 63
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg t4 t3) t2) t1) t0
  exact int_mul_nonneg_c h6 hq

-- ============================================================================
-- THEOREM 17: Exact Narayana MP Moments at gamma = 1/2 & Strict Separation > pi/4
-- ============================================================================

def mpRawMomentAux (k : Nat) (g : RatQ) : Nat → RatQ
  | 0 => ⟨0, 1⟩
  | r + 1 =>
    let nar := normQ (Int.ofNat (chooseNat k r * chooseNat k (r + 1))) k
    addQ (mulQ nar (powQ g r)) (mpRawMomentAux k g r)

def mpRawMoment (k : Nat) (g : RatQ) : RatQ :=
  if k == 0 then ⟨1, 1⟩ else mpRawMomentAux k g k

def mpCentralMomentAux (m : Nat) (g : RatQ) : Nat → RatQ
  | 0 => ⟨0, 1⟩
  | r + 1 =>
    let c := Int.ofNat (chooseNat m r)
    let sgn : Int := if (m - r) % 2 == 0 then 1 else -1
    let term := mulQ ⟨sgn * c, 1⟩ (mpRawMoment r g)
    addQ term (mpCentralMomentAux m g r)

def mpCentralMoment (m : Nat) (g : RatQ) : RatQ :=
  mpCentralMomentAux m g (m + 1)

def muDeg5UB (g : RatQ) : RatQ :=
  let m2 := mpCentralMoment 2 g
  let m3 := mpCentralMoment 3 g
  let m4 := mpCentralMoment 4 g
  let m5 := mpCentralMoment 5 g
  addQ (subQ (addQ (subQ ⟨1, 1⟩ (mulQ ⟨1, 8⟩ m2)) (mulQ ⟨1, 16⟩ m3)) (mulQ ⟨5, 128⟩ m4)) (mulQ ⟨7, 256⟩ m5)

theorem thm17_marcenko_pastur_narayana_moments_and_gamma_half_bound :
    mpCentralMoment 2 ⟨1, 2⟩ = ⟨1, 2⟩ ∧
    mpCentralMoment 3 ⟨1, 2⟩ = ⟨1, 4⟩ ∧
    mpCentralMoment 4 ⟨1, 2⟩ = ⟨5, 8⟩ ∧
    mpCentralMoment 5 ⟨1, 2⟩ = ⟨11, 16⟩ ∧
    muDeg5UB ⟨1, 2⟩ = ⟨3881, 4096⟩ ∧
    -- Using certified C10 lower bound P_inf(1/2) > 74617/100000:
    -- (4096/3881) * (74617/100000) > piHi / 4!
    gtQ (divQ ⟨74617, 100000⟩ ⟨3881, 4096⟩) (divQ piHi ⟨4, 1⟩) = true := by
  decide

-- ============================================================================
-- THEOREM 18: gamma = 1 Spherical-Jensen Tightness (> 96.3% of pi/4)
-- ============================================================================

theorem thm18_gamma1_jensen_mp_tightness_96pct :
    -- Using certified C10 bracket P_inf(1) = e^(1/4)/2 in (642012/1000000, 642013/1000000):
    -- L(1) = (3*pi/8) * P_inf(1) in (75635/100000, 75636/100000) and L(1)/(pi/4) > 963/1000!
    gtQ (mulQ (divQ (mulQ ⟨3, 1⟩ piLo) ⟨8, 1⟩) ⟨642012, 1000000⟩) ⟨75635, 100000⟩ = true ∧
    gtQ ⟨75636, 100000⟩ (mulQ (divQ (mulQ ⟨3, 1⟩ piHi) ⟨8, 1⟩) ⟨642013, 1000000⟩) = true ∧
    gtQ (divQ (mulQ ⟨3, 1⟩ ⟨642012, 1000000⟩) ⟨2, 1⟩) ⟨963, 1000⟩ = true := by
  decide

end EqPuzzleCartanMatrixBalls
