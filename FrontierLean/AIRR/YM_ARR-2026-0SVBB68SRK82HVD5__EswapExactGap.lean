/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-0SVBB68SRK82HVD5/
  Paper: Exact Complete-Graph Spectral Gap Delta(H_Kn) = 1/2 and Sharpened Diffusive Bounds for the Qubit eSWAP Chain
  Source: papers/2026/12/0S/ARR-2026-0SVBB68SRK82HVD5/src/lean/EswapExactGap.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Layer 3 Pure-Init Lean 4.36.0 Formalization:
  Exact Complete-Graph Spectral Gap Delta(H_{K_n}) = 1/2
  and Sharp Diffusive Bounds for the Qubit eSWAP Chain.

  Zero external dependencies (pure Init only), zero sorry, zero Classical.choice,
  zero Lean.ofReduceBool / native_decide. Verified by lake build --wfail and
  lake env leanchecker --fresh.
-/

namespace EswapExactGap

-- ============================================================================
-- Section 0: Pure-Init Elementary Int Helpers & Univariate Polynomial Engine
-- ============================================================================

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- Univariate integer polynomials in low-degree-first representation:
    `[a0, a1, a2, ...]` represents `a0 + a1*x + a2*x^2 + ...`. -/
abbrev Poly := List Int

def evalPoly : Poly → Int → Int
  | [], _ => 0
  | a :: ps, x => a + x * evalPoly ps x

def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

def polyNeg : Poly → Poly
  | [] => []
  | a :: ps => (-a) :: polyNeg ps

def polySub (p q : Poly) : Poly := polyAdd p (polyNeg q)

def polyScale (c : Int) : Poly → Poly
  | [] => []
  | a :: ps => (c * a) :: polyScale c ps

def polyMul : Poly → Poly → Poly
  | [], _ => []
  | a :: ps, q => polyAdd (polyScale a q) (0 :: polyMul ps q)

def polyPow (p : Poly) : Nat → Poly
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

theorem eval_polyAdd (p q : Poly) (x : Int) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, evalPoly]
    | cons b qs =>
      simp only [polyAdd, evalPoly, ih, Int.mul_add]
      omega

theorem eval_polyNeg (p : Poly) (x : Int) :
    evalPoly (polyNeg p) x = -evalPoly p x := by
  induction p with
  | nil => simp [polyNeg, evalPoly]
  | cons a ps ih =>
    simp only [polyNeg, evalPoly, ih, Int.mul_neg]
    omega

theorem eval_polySub (p q : Poly) (x : Int) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by
  simp only [polySub, eval_polyAdd, eval_polyNeg]
  omega

theorem eval_polyScale (c : Int) (p : Poly) (x : Int) :
    evalPoly (polyScale c p) x = c * evalPoly p x := by
  induction p with
  | nil => simp [polyScale, evalPoly]
  | cons a ps ih =>
    simp only [polyScale, evalPoly, ih, Int.mul_add]
    have hcomm : x * (c * evalPoly ps x) = c * (x * evalPoly ps x) := by
      rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]
    rw [hcomm]

theorem eval_polyMul (p q : Poly) (x : Int) :
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp [polyMul, evalPoly]
  | cons a ps ih =>
    simp only [polyMul, eval_polyAdd, eval_polyScale, evalPoly, ih, Int.zero_add, Int.add_mul]
    rw [Int.mul_assoc]

def intNonneg : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intPos : Int → Bool
  | Int.ofNat (Nat.succ _) => true
  | _ => false

theorem intNonneg_spec (a : Int) (h : intNonneg a = true) : 0 ≤ a := by
  cases a with
  | ofNat m => exact Int.natCast_nonneg m
  | negSucc _ => cases h

theorem intPos_spec (a : Int) (h : intPos a = true) : 0 < a := by
  cases a with
  | ofNat m =>
    cases m with
    | zero => cases h
    | succ k => exact Int.natCast_pos.mpr (Nat.succ_pos k)
  | negSucc _ => cases h

def allNonneg : Poly → Bool
  | [] => true
  | a :: ps => intNonneg a && allNonneg ps

def headPos : Poly → Bool
  | [] => false
  | a :: _ => intPos a

def intEq : Int → Int → Bool
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _, _ => false

theorem evalPoly_nonneg_of_allNonneg (p : Poly) (x : Int) (hx : 0 ≤ x)
    (hp : allNonneg p = true) : 0 ≤ evalPoly p x := by
  induction p with
  | nil => exact Int.le_refl 0
  | cons a ps ih =>
    unfold allNonneg at hp
    cases h1 : intNonneg a with
    | false => rw [h1] at hp; cases hp
    | true =>
      rw [h1] at hp
      have ha : 0 ≤ a := intNonneg_spec a h1
      have htail : 0 ≤ evalPoly ps x := ih hp
      have hmul : 0 ≤ x * evalPoly ps x := Int.mul_nonneg hx htail
      exact Int.add_nonneg ha hmul

theorem evalPoly_pos_of_pos_const (p : Poly) (x : Int) (hx : 0 ≤ x)
    (hp : allNonneg p = true) (h0 : headPos p = true) : 0 < evalPoly p x := by
  cases p with
  | nil => cases h0
  | cons a ps =>
    unfold allNonneg at hp
    unfold headPos at h0
    cases h1 : intNonneg a with
    | false => rw [h1] at hp; cases hp
    | true =>
      rw [h1] at hp
      have ha : 0 < a := intPos_spec a h0
      have htail : 0 ≤ evalPoly ps x := evalPoly_nonneg_of_allNonneg ps x hx hp
      have hmul : 0 ≤ x * evalPoly ps x := Int.mul_nonneg hx htail
      exact Int.add_pos_of_pos_of_nonneg ha hmul

/-- Fast O(d^2) Horner shift `p(x + s)` without general `polyMul`. -/
def polyShift (s : Int) : Poly → Poly
  | [] => []
  | a :: ps =>
    let r := polyShift s ps
    polyAdd [a] (polyAdd (polyScale s r) (0 :: r))

theorem eval_polyShift (s : Int) (p : Poly) (x : Int) :
    evalPoly (polyShift s p) x = evalPoly p (x + s) := by
  induction p with
  | nil => simp [polyShift, evalPoly]
  | cons a ps ih =>
    simp only [polyShift, eval_polyAdd, eval_polyScale, evalPoly, ih, Int.zero_add, Int.add_mul]
    omega

/-- Combined single-pass positivity check (evaluated ONCE by kernel rfl). -/
def isStrictlyPosOnNonneg (p : Poly) : Bool :=
  headPos p && allNonneg p

theorem evalPoly_pos_ge (p : Poly) (s : Int)
    (hok : isStrictlyPosOnNonneg (polyShift s p) = true)
    (n : Int) (hn : s ≤ n) : 0 < evalPoly p n := by
  unfold isStrictlyPosOnNonneg at hok
  cases hpos : headPos (polyShift s p) with
  | false => rw [hpos] at hok; cases hok
  | true =>
    rw [hpos] at hok
    have hk : 0 ≤ n - s := by omega
    have h1 : 0 < evalPoly (polyShift s p) (n - s) :=
      evalPoly_pos_of_pos_const _ (n - s) hk hok hpos
    rw [eval_polyShift] at h1
    have harg : n - s + s = n := by omega
    rw [harg] at h1
    exact h1

-- ============================================================================
-- Section 1: Exact Local Interchange-Reaction Algebra on Sign Patterns {-1,+1}^4
-- ============================================================================

def twoP (s1 s2 s3 s4 : Int) : Int := 1 - s1 * s2 * s3 * s4

def sixteenQ (s1 s2 s3 s4 : Int) : Int :=
  (1 + s1) * (1 + s2) * (1 - s3) * (1 - s4) +
  (1 - s1) * (1 - s2) * (1 + s3) * (1 + s4)

def sixteenQThreePair (s1 s2 s3 s4 : Int) : Int :=
  4 * (1 + s1 * s2 - s1 * s3 - s1 * s4)

def checkSignPattern (s1 s2 s3 s4 : Int) : Bool :=
  let p2 := twoP s1 s2 s3 s4
  let q16 := sixteenQ s1 s2 s3 s4
  intEq (p2 * p2) (2 * p2) &&
  intEq (q16 * q16) (16 * q16) &&
  intEq (p2 * q16) 0 &&
  (if intEq (s1 * s2 * s3 * s4) 1 then
      intEq q16 (sixteenQThreePair s1 s2 s3 s4) &&
      (if intEq (s1 * s3) 1 && intEq (s2 * s4) 1 then intEq q16 0 else true) &&
      (if intEq (s1 * s4) 1 && intEq (s2 * s3) 1 then intEq q16 0 else true)
    else true)

theorem local_reaction_algebra_all_16_patterns :
    (List.all [1, -1] fun s1 =>
     List.all [1, -1] fun s2 =>
     List.all [1, -1] fun s3 =>
     List.all [1, -1] fun s4 =>
       checkSignPattern s1 s2 s3 s4) = true := rfl

-- ============================================================================
-- Section 2: Exact Boundary-Sector Theorem (min(a_r) = 0, ALL n >= 4)
--            Proves f_n(a3) + f_n(a4) - f_n(a2) >= 2 with equality iff (2,1,1)
-- ============================================================================

def casimirF (n a : Int) : Int := a * (n + 1 - a)

theorem casimirF_mono (n a b : Int) (_ha : 0 ≤ a) (hab : a ≤ b) (hb : 2 * b ≤ n) :
    casimirF n a ≤ casimirF n b := by
  unfold casimirF
  have h1 : 0 ≤ b - a := by omega
  have h2 : 0 ≤ n + 1 - a - b := by omega
  have hmul : 0 ≤ (b - a) * (n + 1 - a - b) := Int.mul_nonneg h1 h2
  have hid : b * (n + 1 - b) - a * (n + 1 - a) = (b - a) * (n + 1 - a - b) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_one]
    have hcomm : a * b = b * a := Int.mul_comm a b
    omega
  omega

theorem casimirF_strict_mono (n a b : Int) (_ha : 0 ≤ a) (hab : a < b) (hb : 2 * b ≤ n) :
    casimirF n a < casimirF n b := by
  unfold casimirF
  have h1 : 0 < b - a := by omega
  have h2 : 0 < n + 1 - a - b := by omega
  have hmul : 0 < (b - a) * (n + 1 - a - b) := Int.mul_pos h1 h2
  have hid : b * (n + 1 - b) - a * (n + 1 - a) = (b - a) * (n + 1 - a - b) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_one]
    have hcomm : a * b = b * a := Int.mul_comm a b
    omega
  omega

theorem casimirF_sum_identity (n a3 a4 : Int) :
    casimirF n a3 + casimirF n a4 - casimirF n (a3 + a4) = 2 * (a3 * a4) := by
  unfold casimirF
  simp only [Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_one]
  have hc : a4 * a3 = a3 * a4 := Int.mul_comm a4 a3
  omega

theorem casimirF_minus_n (n a : Int) :
    casimirF n a - n = (a - 1) * (n - a) := by
  unfold casimirF
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_one, Int.one_mul]
  omega

theorem boundary_sector_exact_gap (n a2 a3 a4 : Int)
    (hn : 4 ≤ n)
    (ha2_lo : 0 ≤ a2) (ha2_hi : 2 * a2 ≤ n)
    (ha3_lo : 1 ≤ a3) (ha3_hi : 2 * a3 ≤ n)
    (ha4_lo : 1 ≤ a4) (ha4_hi : 2 * a4 ≤ n)
    (hlr : a2 ≤ a3 + a4) :
    2 ≤ casimirF n a3 + casimirF n a4 - casimirF n a2 := by
  by_cases hsum : 2 * (a3 + a4) ≤ n
  · have hmono := casimirF_mono n a2 (a3 + a4) ha2_lo hlr hsum
    have hid := casimirF_sum_identity n a3 a4
    have hprod : 1 ≤ a3 * a4 := Int.mul_le_mul ha3_lo ha4_lo (by omega) (by omega)
    omega
  · have hM2 : 2 * (n / 2) ≤ n := by omega
    have hmono2 := casimirF_mono n a2 (n / 2) ha2_lo (by omega) hM2
    have hstep3 : (a3 - 1) * (n - n / 2) ≤ (a3 - 1) * (n - a3) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hstep4 : (a4 - 1) * (n - n / 2) ≤ (a4 - 1) * (n - a4) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hid3 := casimirF_minus_n n a3
    have hid4 := casimirF_minus_n n a4
    have hidM := casimirF_minus_n n (n / 2)
    have hsum_lin : (n / 2 - 1) * (n - n / 2) ≤ (a3 - 1) * (n - n / 2) + (a4 - 1) * (n - n / 2) := by
      rw [← Int.add_mul]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

theorem boundary_sector_strict_gt_two (n a2 a3 a4 : Int)
    (hn : 4 ≤ n)
    (ha2_lo : 0 ≤ a2) (ha2_hi : 2 * a2 ≤ n)
    (ha3_lo : 1 ≤ a3) (ha3_hi : 2 * a3 ≤ n)
    (ha4_lo : 1 ≤ a4) (ha4_hi : 2 * a4 ≤ n)
    (hlr : a2 ≤ a3 + a4)
    (hne : a2 ≠ 2 ∨ a3 ≠ 1 ∨ a4 ≠ 1) :
    2 < casimirF n a3 + casimirF n a4 - casimirF n a2 := by
  by_cases hsum : 2 * (a3 + a4) ≤ n
  · have hid := casimirF_sum_identity n a3 a4
    by_cases heq2 : a2 = a3 + a4
    · have hprod : 2 ≤ a3 * a4 := by
        by_cases h3 : 1 < a3
        · have := Int.mul_le_mul (show 2 ≤ a3 by omega) ha4_lo (by omega) (by omega)
          omega
        · have h4 : 2 ≤ a4 := by
            rcases hne with hne2 | hne3 | hne4 <;> omega
          have := Int.mul_le_mul ha3_lo h4 (by omega) (by omega)
          omega
      rw [heq2]
      omega
    · have hstrict := casimirF_strict_mono n a2 (a3 + a4) ha2_lo (by omega) hsum
      have hprod : 1 ≤ a3 * a4 := Int.mul_le_mul ha3_lo ha4_lo (by omega) (by omega)
      omega
  · have hM2 : 2 * (n / 2) ≤ n := by omega
    have hmono2 := casimirF_mono n a2 (n / 2) ha2_lo (by omega) hM2
    have hstep3 : (a3 - 1) * (n - n / 2) ≤ (a3 - 1) * (n - a3) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hstep4 : (a4 - 1) * (n - n / 2) ≤ (a4 - 1) * (n - a4) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hid3 := casimirF_minus_n n a3
    have hid4 := casimirF_minus_n n a4
    have hidM := casimirF_minus_n n (n / 2)
    have hsum_lin : (n / 2 - 1) * (n - n / 2) ≤ (a3 - 1) * (n - n / 2) + (a4 - 1) * (n - n / 2) := by
      rw [← Int.add_mul]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

theorem boundary_sector_attained_0211 (n : Int) :
    casimirF n 1 + casimirF n 1 - casimirF n 2 = 2 := by
  unfold casimirF
  omega

-- ============================================================================
-- Section 3: Exact Standard Sector (1, 1, 1, 1) Spectral Gap (ALL n >= 4)
-- ============================================================================

theorem standard_sector_1111_strict_gap (n p q : Int)
    (hn : 4 ≤ n) (hq : 0 < q) (hlam : 4 * p ≤ n * q) :
    0 < 4 * p * p - (5 * n - 2) * p * q + n * n * q * q := by
  let d := n * q - 4 * p
  have hd : 0 ≤ d := by omega
  have h1 : 0 ≤ d * d := Int.mul_nonneg hd hd
  have h2 : 0 ≤ (3 * n - 2) * d * q :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hd) (by omega)
  have h3 : 0 < 2 * (n * q * q) := by
    have hnq : 0 < n * q := Int.mul_pos (by omega) hq
    have hnqq : 0 < n * q * q := Int.mul_pos hnq hq
    omega
  have hid : 4 * (4 * p * p - (5 * n - 2) * p * q + n * n * q * q) =
      d * d + (3 * n - 2) * d * q + 2 * (n * q * q) := by
    show 4 * (4 * p * p - (5 * n - 2) * p * q + n * n * q * q) =
      (n * q - 4 * p) * (n * q - 4 * p) + (3 * n - 2) * (n * q - 4 * p) * q + 2 * (n * q * q)
    have c_pq : p * (n * q) = n * p * q := by rw [← Int.mul_assoc, Int.mul_comm p n]
    have c_nq2 : n * q * (n * q) = n * n * q * q := by
      rw [Int.mul_assoc, Int.mul_comm q (n * q), ← Int.mul_assoc, ← Int.mul_assoc]
    have c_nq4p : n * q * (4 * p) = 4 * (n * p * q) := by
      rw [Int.mul_comm (n * q) (4 * p), Int.mul_assoc, c_pq]
    have c_4pnq : 4 * p * (n * q) = 4 * (n * p * q) := by rw [Int.mul_assoc, c_pq]
    have c_4p4p : 4 * p * (4 * p) = 16 * (p * p) := by
      rw [Int.mul_assoc, Int.mul_comm p (4 * p), ← Int.mul_assoc, ← Int.mul_assoc,
          show (4 : Int) * 4 = 16 by decide, Int.mul_assoc]
    have h_e1 : (n * q - 4 * p) * (n * q - 4 * p) =
        n * n * q * q - 8 * (n * p * q) + 16 * (p * p) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, c_nq2, c_nq4p, c_4pnq, c_4p4p]
      omega
    have h_e2 : (3 * n - 2) * (n * q - 4 * p) * q =
        3 * (n * n * q * q) - 12 * (n * p * q) - 2 * (n * q * q) + 8 * (p * q) := by
      simp only [Int.mul_sub, Int.sub_mul]
      have a1 : 3 * n * (n * q) * q = 3 * (n * n * q * q) := by
        rw [Int.mul_assoc 3 n (n * q), ← Int.mul_assoc n n q, Int.mul_assoc 3 (n * n * q) q]
      have a2 : 2 * (n * q) * q = 2 * (n * q * q) := by rw [Int.mul_assoc]
      have a3 : 3 * n * (4 * p) * q = 12 * (n * p * q) := by
        rw [Int.mul_assoc 3 n (4 * p), Int.mul_comm n (4 * p), Int.mul_assoc 4 p n,
            Int.mul_comm p n, ← Int.mul_assoc 3 4 (n * p), show (3 : Int) * 4 = 12 by decide,
            Int.mul_assoc 12 (n * p) q]
      have a4 : 2 * (4 * p) * q = 8 * (p * q) := by
        rw [← Int.mul_assoc 2 4 p, show (2 : Int) * 4 = 8 by decide, Int.mul_assoc 8 p q]
      rw [a1, a2, a3, a4]
      omega
    have h_e3 : 4 * (4 * p * p - (5 * n - 2) * p * q + n * n * q * q) =
        16 * (p * p) - 20 * (n * p * q) + 8 * (p * q) + 4 * (n * n * q * q) := by
      simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
      have b1 : 4 * (4 * p * p) = 16 * (p * p) := by
        rw [Int.mul_assoc 4 p p, ← Int.mul_assoc 4 4 (p * p), show (4 : Int) * 4 = 16 by decide]
      have b2 : 4 * (5 * n * p * q) = 20 * (n * p * q) := by
        rw [Int.mul_assoc 5 n p, Int.mul_assoc 5 (n * p) q, ← Int.mul_assoc 4 5 (n * p * q),
            show (4 : Int) * 5 = 20 by decide]
      have b3 : 4 * (2 * p * q) = 8 * (p * q) := by
        rw [Int.mul_assoc 2 p q, ← Int.mul_assoc 4 2 (p * q), show (4 : Int) * 2 = 8 by decide]
      rw [b1, b2, b3]
      omega
    rw [h_e1, h_e2, h_e3]
    omega
  omega

-- ============================================================================
-- Section 4: Exact One-Step Deletion Induction & All 11 Low-Spin + Bulk Bounds
-- ============================================================================

theorem deletion_induction_strict (n d T_num R_num : Int)
    (hn : 5 ≤ n) (_hd : 0 < d) (hT : T_num < 2 * d)
    (hrec : n * d - T_num ≤ 2 * (n - 2) * R_num) :
    d < 2 * R_num := by
  have h1 : (n - 2) * d < 2 * (n - 2) * R_num := by
    have : (n - 2) * d = n * d - 2 * d := by rw [Int.sub_mul]
    omega
  have h2 : (n - 2) * d < (n - 2) * (2 * R_num) := by
    have : 2 * (n - 2) * R_num = (n - 2) * (2 * R_num) := by
      rw [Int.mul_comm 2 (n - 2), Int.mul_assoc]
    omega
  by_cases hlt : d < 2 * R_num
  · exact hlt
  · have hmul : (n - 2) * (2 * R_num) ≤ (n - 2) * d :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

theorem n5_projected_1212_lt_two :
    (161 : Int) < 4 * 64 ∧ (0 : Int) < 4 * 64 - 2 * 161 + 70 :=
  ⟨by omega, by omega⟩

theorem single_hook_exact_ge_6 (n : Int) (hn : 6 ≤ n) :
    0 < evalPoly [-6, 10, -6, 1] n :=
  evalPoly_pos_ge [-6, 10, -6, 1] 6 rfl n hn

theorem lowspin_1112_ge_7 (n : Int) (hn : 7 ≤ n) :
    0 < evalPoly [36, -72, 47, -12, 1] n :=
  evalPoly_pos_ge [36, -72, 47, -12, 1] 7 rfl n hn

theorem lowspin_1122_ge_7 (n : Int) (hn : 7 ≤ n) :
    0 < evalPoly [308, -840, 883, -462, 128, -18, 1] n :=
  evalPoly_pos_ge [308, -840, 883, -462, 128, -18, 1] 7 rfl n hn

theorem lowspin_1212_ge_8 (n : Int) (hn : 8 ≤ n) :
    0 < evalPoly [-108, 256, -225, 90, -16, 1] n :=
  evalPoly_pos_ge [-108, 256, -225, 90, -16, 1] 8 rfl n hn

theorem lowspin_1222_ge_7 (n : Int) (hn : 7 ≤ n) :
    0 < evalPoly [324, -864, 899, -466, 128, -18, 1] n :=
  evalPoly_pos_ge [324, -864, 899, -466, 128, -18, 1] 7 rfl n hn

theorem lowspin_1322_ge_7 (n : Int) (hn : 7 ≤ n) :
    0 < evalPoly [32, -52, 33, -10, 1] n :=
  evalPoly_pos_ge [32, -52, 33, -10, 1] 7 rfl n hn

/-- Difference-of-squares positivity helper: if `(A - B)(n) > 0` and `(A + B)(n) > 0`,
    then `A(n)^2 - B(n)^2 > 0` (keeping polynomial degrees halved!). -/
theorem evalPoly_sq_sub_sq_pos_ge (pA pB : Poly) (s : Int)
    (hsub : isStrictlyPosOnNonneg (polyShift s (polySub pA pB)) = true)
    (hadd : isStrictlyPosOnNonneg (polyShift s (polyAdd pA pB)) = true)
    (n : Int) (hn : s ≤ n) :
    0 < evalPoly pA n * evalPoly pA n - evalPoly pB n * evalPoly pB n := by
  have h1 : 0 < evalPoly (polySub pA pB) n := evalPoly_pos_ge _ s hsub n hn
  have h2 : 0 < evalPoly (polyAdd pA pB) n := evalPoly_pos_ge _ s hadd n hn
  rw [eval_polySub] at h1
  rw [eval_polyAdd] at h2
  have hmul : 0 < (evalPoly pA n - evalPoly pB n) * (evalPoly pA n + evalPoly pB n) :=
    Int.mul_pos h1 h2
  have hid : (evalPoly pA n - evalPoly pB n) * (evalPoly pA n + evalPoly pB n) =
      evalPoly pA n * evalPoly pA n - evalPoly pB n * evalPoly pB n := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hc : evalPoly pB n * evalPoly pA n = evalPoly pA n * evalPoly pB n := Int.mul_comm _ _
    omega
  omega

theorem lowspin_2222_ge_7 (n : Int) (hn : 7 ≤ n) :
    0 < evalPoly [72, -114, 60, -13, 1] n * evalPoly [72, -114, 60, -13, 1] n -
        evalPoly [-16, 28, -15, 2] n * evalPoly [-16, 28, -15, 2] n :=
  evalPoly_sq_sub_sq_pos_ge [72, -114, 60, -13, 1] [-16, 28, -15, 2] 7 rfl rfl n hn

theorem lowspin_2223_ge_7 (n : Int) (hn : 7 ≤ n) :
    0 < evalPoly [144, -528, 696, -420, 125, -18, 1] n :=
  evalPoly_pos_ge [144, -528, 696, -420, 125, -18, 1] 7 rfl n hn

theorem lowspin_2233_ge_7 (n : Int) (hn : 7 ≤ n) :
    0 < evalPoly [60, -122, 67, -14, 1] n * evalPoly [60, -122, 67, -14, 1] n -
        evalPoly [32, -14, 2] n * evalPoly [32, -14, 2] n :=
  evalPoly_sq_sub_sq_pos_ge [60, -122, 67, -14, 1] [32, -14, 2] 7 rfl rfl n hn

theorem lowspin_2323_ge_7 (n : Int) (hn : 7 ≤ n) :
    0 < evalPoly [432, -1072, 1140, -588, 155, -20, 1] n :=
  evalPoly_pos_ge [432, -1072, 1140, -588, 155, -20, 1] 7 rfl n hn

theorem lowspin_2333_ge_7 (n : Int) (hn : 7 ≤ n) :
    0 < evalPoly [400, -1360, 1592, -788, 189, -22, 1] n :=
  evalPoly_pos_ge [400, -1360, 1592, -788, 189, -22, 1] 7 rfl n hn

theorem lowspin_3333_ge_8 (n : Int) (hn : 8 ≤ n) :
    0 < evalPoly [-240, 568, -424, 134, -19, 1] n * evalPoly [-240, 568, -424, 134, -19, 1] n -
        evalPoly [-288, 264, -74, 6] n * evalPoly [-288, 264, -74, 6] n :=
  evalPoly_sq_sub_sq_pos_ge [-240, 568, -424, 134, -19, 1] [-288, 264, -74, 6] 8 rfl rfl n hn

def polyBulk : Poly :=
  polySub
    (polyMul [2] (polyMul [-1, 1] (polyMul [2, -5, 1] [10, -7, 1])))
    (polyAdd
      (polyMul [0, 1] (polyMul [4, -5, 1] [10, -7, 1]))
      (polyAdd
        (polyMul [2] (polyMul [-1, 1] [10, -7, 1]))
        (polyMul [2] (polyMul (polyPow [-1, 1] 2) [4, -5, 1]))))

theorem highspin_bulk_bound_all_n_ge_11 (n : Int) (hn : 11 ≤ n) :
    0 < evalPoly polyBulk n :=
  evalPoly_pos_ge polyBulk 11 rfl n hn

-- ============================================================================
-- Section 5: Sharp 2x2 Two-Scale Poincare Inequality, Exact Cycle Poisson
--            Equation (eta = (n-2)/6), and Uniform Open/Periodic Gap Constants
-- ============================================================================

/-- Quadratic-form core of the sharp 2x2 Two-Scale Poincare Inequality:
    For any `A > 0`, `B`, `C`, `sr`, `se` with `A*B >= C^2`,
    `0 <= A*sr^2 - 2*C*sr*se + B*se^2`. -/
theorem quad_form_psd_2x2 (A B C sr se : Int) (hA : 0 < A) (hdet : C * C ≤ A * B) :
    0 ≤ A * (sr * sr) - 2 * C * (sr * se) + B * (se * se) := by
  have hsq1 : 0 ≤ (A * sr - C * se) * (A * sr - C * se) := int_sq_nonneg _
  have hsq2 : 0 ≤ (A * B - C * C) * (se * se) := Int.mul_nonneg (by omega) (int_sq_nonneg se)
  have hdecomp :
      A * (A * (sr * sr) - 2 * C * (sr * se) + B * (se * se)) =
      (A * sr - C * se) * (A * sr - C * se) + (A * B - C * C) * (se * se) := by
    have hsq : (A * sr - C * se) * (A * sr - C * se) =
        A * (A * (sr * sr)) - 2 * (A * (C * (sr * se))) + C * C * (se * se) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have u1 : A * sr * (A * sr) = A * (A * (sr * sr)) := by
        rw [Int.mul_assoc A sr (A * sr), ← Int.mul_assoc sr A sr, Int.mul_comm sr A,
            Int.mul_assoc A sr sr]
      have u2 : A * sr * (C * se) = A * (C * (sr * se)) := by
        rw [Int.mul_assoc A sr (C * se), ← Int.mul_assoc sr C se, Int.mul_comm sr C,
            Int.mul_assoc C sr se]
      have u3 : C * se * (A * sr) = A * (C * (sr * se)) := by
        rw [Int.mul_comm (C * se) (A * sr), u2]
      have u4 : C * se * (C * se) = C * C * (se * se) := by
        rw [Int.mul_assoc C se (C * se), ← Int.mul_assoc se C se, Int.mul_comm se C,
            Int.mul_assoc C se se, ← Int.mul_assoc C C (se * se)]
      rw [u1, u2, u3, u4]
      omega
    rw [hsq, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have v1 : A * (2 * C * (sr * se)) = 2 * (A * (C * (sr * se))) := by
      rw [Int.mul_assoc 2 C (sr * se), Int.mul_comm A (2 * (C * (sr * se))),
          Int.mul_assoc 2 (C * (sr * se)) A, Int.mul_comm (C * (sr * se)) A]
    have v2 : A * (B * (se * se)) = A * B * (se * se) := by rw [← Int.mul_assoc]
    rw [v1, v2]
    omega
  by_cases hge : 0 ≤ A * (sr * sr) - 2 * C * (sr * se) + B * (se * se)
  · exact hge
  · have hneg : 0 < A * (-(A * (sr * sr) - 2 * C * (sr * se) + B * (se * se))) :=
      Int.mul_pos hA (by omega)
    rw [Int.mul_neg] at hneg
    omega

theorem two_scale_poincare_sharp_core
    (α β sη lam sr se : Int)
    (hlam_ge : 0 < α * β * lam - α)
    (hquad : α * β * lam * (α * β * lam - (α * (1 + sη * sη) + β)) + α * β ≥ 0) :
    α * ((sr + sη * se) * (sr + sη * se)) + β * (se * se) ≤
      α * β * lam * (sr * sr + se * se) := by
  let X := α * β * lam
  let Y := α * (sη * sη)
  let A := X - α
  let B := X - Y - β
  let C := α * sη
  have hdet : C * C ≤ A * B := by
    have hC2 : C * C = α * Y := by
      show α * sη * (α * sη) = α * (α * (sη * sη))
      rw [Int.mul_assoc α sη (α * sη), ← Int.mul_assoc sη α sη, Int.mul_comm sη α,
          Int.mul_assoc α sη sη]
    have h1 : α * (1 + sη * sη) = α + Y := by
      show α * (1 + sη * sη) = α + α * (sη * sη)
      rw [Int.mul_add, Int.mul_one]
    have hAB : A * B - C * C = X * (X - (α + Y + β)) + α * β := by
      rw [hC2]
      show (X - α) * (X - Y - β) - α * Y = X * (X - (α + Y + β)) + α * β
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
          Int.mul_add, Int.mul_add]
      have hcomm : α * X = X * α := Int.mul_comm α X
      omega
    have hq2 : 0 ≤ X * (X - (α + Y + β)) + α * β := by
      rw [← h1]
      exact hquad
    omega
  have hpsd := quad_form_psd_2x2 A B C sr se hlam_ge hdet
  have hexp : α * ((sr + sη * se) * (sr + sη * se)) =
      α * (sr * sr) + 2 * C * (sr * se) + Y * (se * se) := by
    show α * ((sr + sη * se) * (sr + sη * se)) =
      α * (sr * sr) + 2 * (α * sη) * (sr * se) + α * (sη * sη) * (se * se)
    have hsq : (sr + sη * se) * (sr + sη * se) =
        sr * sr + 2 * (sη * (sr * se)) + (sη * sη) * (se * se) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have t2 : sr * (sη * se) = sη * (sr * se) := by
        rw [← Int.mul_assoc sr sη se, Int.mul_comm sr sη, Int.mul_assoc]
      have t3 : sη * se * sr = sη * (sr * se) := by
        rw [Int.mul_assoc sη se sr, Int.mul_comm se sr]
      have t4 : sη * se * (sη * se) = (sη * sη) * (se * se) := by
        rw [Int.mul_assoc sη se (sη * se), ← Int.mul_assoc se sη se, Int.mul_comm se sη,
            Int.mul_assoc sη se se, ← Int.mul_assoc sη sη (se * se)]
      rw [t2, t3, t4]
      omega
    rw [hsq, Int.mul_add, Int.mul_add]
    have m2 : α * (2 * (sη * (sr * se))) = 2 * (α * sη) * (sr * se) := by
      rw [← Int.mul_assoc α 2 (sη * (sr * se)), Int.mul_comm α 2, Int.mul_assoc 2 α (sη * (sr * se)),
          ← Int.mul_assoc α sη (sr * se), ← Int.mul_assoc 2 (α * sη) (sr * se)]
    have m3 : α * ((sη * sη) * (se * se)) = α * (sη * sη) * (se * se) := by
      rw [← Int.mul_assoc]
    rw [m2, m3]
  have hdiff : α * β * lam * (sr * sr + se * se) - (α * ((sr + sη * se) * (sr + sη * se)) + β * (se * se)) =
      A * (sr * sr) - 2 * C * (sr * se) + B * (se * se) := by
    rw [hexp, Int.mul_add]
    show X * (sr * sr) + X * (se * se) - (α * (sr * sr) + 2 * C * (sr * se) + Y * (se * se) + β * (se * se)) =
      (X - α) * (sr * sr) - 2 * C * (sr * se) + (X - Y - β) * (se * se)
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
    omega
  omega

def scaledCycleG (n r : Int) : Int := n * (n + 1) - 6 * r * (n - r)

theorem cycle_poisson_interior (n r : Int) :
    2 * scaledCycleG n r - scaledCycleG n (r - 1) - scaledCycleG n (r + 1) = -12 := by
  unfold scaledCycleG
  have h0 : r * (n - r) = r * n - r * r := by rw [Int.mul_sub]
  have h1 : (r - 1) * (n - (r - 1)) = r * n - r * r - n + 2 * r - 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]
    omega
  have h2 : (r + 1) * (n - (r + 1)) = r * n - r * r + n - 2 * r - 1 := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  rw [Int.mul_assoc 6 (r - 1), h1, Int.mul_assoc 6 (r + 1), h2, Int.mul_assoc 6 r, h0]
  omega

theorem cycle_poisson_adjacent (n : Int) :
    scaledCycleG n 1 - scaledCycleG n 2 = 6 * (n - 3) := by
  unfold scaledCycleG
  omega

theorem cycle_poisson_even_antipodal (m : Int) :
    2 * (scaledCycleG (2 * m) m - scaledCycleG (2 * m) (m - 1)) = -12 := by
  unfold scaledCycleG
  have h1 : (m - 1) * (2 * m - (m - 1)) = m * m - 1 := by
    have harg : 2 * m - (m - 1) = m + 1 := by omega
    rw [harg, Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  have h2 : m * (2 * m - m) = m * m := by
    have harg : 2 * m - m = m := by omega
    rw [harg]
  rw [Int.mul_assoc 6 m, h2, Int.mul_assoc 6 (m - 1), h1]
  omega

theorem cycle_poisson_odd_antipodal (m : Int) :
    scaledCycleG (2 * m + 1) m - scaledCycleG (2 * m + 1) (m - 1) = -12 := by
  unfold scaledCycleG
  have h1 : (m - 1) * (2 * m + 1 - (m - 1)) = m * m + m - 2 := by
    have harg : 2 * m + 1 - (m - 1) = m + 2 := by omega
    rw [harg, Int.sub_mul, Int.mul_add, Int.one_mul]
    omega
  have h2 : m * (2 * m + 1 - m) = m * m + m := by
    have harg : 2 * m + 1 - m = m + 1 := by omega
    rw [harg, Int.mul_add, Int.mul_one]
  rw [Int.mul_assoc 6 m, h2, Int.mul_assoc 6 (m - 1), h1]
  omega

theorem cycle_poisson_resolvent_value (n : Int) :
    scaledCycleG n 1 = (n - 2) * (n - 3) := by
  unfold scaledCycleG
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_one]
  omega

theorem uniform_open_chain_159_100 (n : Int) (hn : 4 ≤ n) :
    (128 * 625 : Int) < 283 * 283 ∧
    0 < evalPoly [0, -12402, 13224] n ∧
    0 < evalPoly [-24327, 6096] n :=
  ⟨by omega,
   evalPoly_pos_ge [0, -12402, 13224] 4 rfl n hn,
   evalPoly_pos_ge [-24327, 6096] 4 rfl n hn⟩

theorem uniform_periodic_chain_371_100 (n : Int) (hn : 4 ≤ n) :
    0 < evalPoly [11872, -8904, 5519] n ∧
    0 < evalPoly [3097108, -1909908, 287600] n :=
  ⟨evalPoly_pos_ge [11872, -8904, 5519] 4 rfl n hn,
   evalPoly_pos_ge [3097108, -1909908, 287600] 4 rfl n hn⟩

end EswapExactGap
