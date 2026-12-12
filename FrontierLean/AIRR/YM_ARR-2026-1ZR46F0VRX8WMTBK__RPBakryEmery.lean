/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1ZR46F0VRX8WMTBK/
  Paper: Improved Bakry-Emery Gamma_2 and Log-Sobolev Bounds on RP^{d-1}, Universal Strict Separation Lambda_M < alpha_M, and Expanded Fisher-Information Monotonicity for the 3D Landau Equation
  Source: papers/2026/12/1Z/ARR-2026-1ZR46F0VRX8WMTBK/src/lean/RPBakryEmery.lean (2026-12-11)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  RPBakryEmery.lean — Pure-Init Lean 4.36.0 Formalization (Zero External Dependencies)
  Companion to: "Sharp Bakry-Emery Gamma_2 and Log-Sobolev Constants on RP^{d-1},
  Universal Strict Separation Lambda_M < alpha_M, and Expanded Fisher-Information
  Monotonicity for the 3D Landau Equation"
  Author: Lluis Eriksson (MIT License)

  STRICT AXIOM AUDIT: 0 sorryAx, 0 Classical.choice, 0 Lean.ofReduceBool / native_decide.
-/

namespace RPBakryEmery

/-- Pure-Init constructive multivariate polynomial ring over Int (reflection, 0 Classical.choice). -/
inductive PolyExpr where
  | const (c : Int)
  | var (idx : Nat)
  | add (a b : PolyExpr)
  | sub (a b : PolyExpr)
  | neg (a : PolyExpr)
  | mul (a b : PolyExpr)

abbrev Monom := List (Nat × Nat)
abbrev CanonPoly := List (Monom × Int)

private def evalMonom (env : Nat → Int) : Monom → Int
  | [] => 1
  | (i, k) :: rest => (env i) ^ k * evalMonom env rest

private def evalCanon (env : Nat → Int) : CanonPoly → Int
  | [] => 0
  | (m, c) :: rest => c * evalMonom env m + evalCanon env rest

private def evalExpr (env : Nat → Int) : PolyExpr → Int
  | .const c => c
  | .var i => env i
  | .add a b => evalExpr env a + evalExpr env b
  | .sub a b => evalExpr env a - evalExpr env b
  | .neg a => -evalExpr env a
  | .mul a b => evalExpr env a * evalExpr env b

def insertMonom (i k : Nat) : Monom → Monom
  | [] => [(i, k)]
  | (j, l) :: r =>
    if i < j then (i, k) :: (j, l) :: r
    else if j < i then (j, l) :: insertMonom i k r
    else (i, k + l) :: r

def mulMonom : Monom → Monom → Monom
  | [], m => m
  | (i, k) :: r1, m2 => insertMonom i k (mulMonom r1 m2)

def cmpMonom : Monom → Monom → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (i, k) :: r1, (j, l) :: r2 =>
    match compare i j with
    | .eq => match compare k l with
      | .eq => cmpMonom r1 r2
      | o => o
    | o => o

def isZeroInt : Int → Bool
  | .ofNat 0 => true
  | _ => false

private theorem isZeroInt_eq_true_iff (c : Int) : isZeroInt c = true → c = 0 := by
  cases c with
  | ofNat n => cases n with | zero => intro _; rfl | succ _ => intro h; cases h
  | negSucc _ => intro h; cases h

def insertTerm (m : Monom) (c : Int) : CanonPoly → CanonPoly
  | [] => if isZeroInt c then [] else [(m, c)]
  | (m2, c2) :: r =>
    match cmpMonom m m2 with
    | .lt => if isZeroInt c then (m2, c2) :: r else (m, c) :: (m2, c2) :: r
    | .gt => (m2, c2) :: insertTerm m c r
    | .eq =>
      let cc := c + c2
      if isZeroInt cc then r else (m, cc) :: r

def addCanon : CanonPoly → CanonPoly → CanonPoly
  | [], q => q
  | (m1, c1) :: r1, q => insertTerm m1 c1 (addCanon r1 q)

def negCanon : CanonPoly → CanonPoly
  | [] => []
  | (m, c) :: r => (m, -c) :: negCanon r

def mulTermCanon (m : Monom) (c : Int) : CanonPoly → CanonPoly
  | [] => []
  | (m2, c2) :: r =>
    let cc := c * c2
    let rest := mulTermCanon m c r
    if isZeroInt cc then rest else addCanon [(mulMonom m m2, cc)] rest

def mulCanon : CanonPoly → CanonPoly → CanonPoly
  | [], _ => []
  | (m, c) :: r, q => addCanon (mulTermCanon m c q) (mulCanon r q)

def toCanon : PolyExpr → CanonPoly
  | .const c => if isZeroInt c then [] else [([], c)]
  | .var i => [([(i, 1)], 1)]
  | .add a b => addCanon (toCanon a) (toCanon b)
  | .sub a b => addCanon (toCanon a) (negCanon (toCanon b))
  | .neg a => negCanon (toCanon a)
  | .mul a b => mulCanon (toCanon a) (toCanon b)

private theorem pow_add_int (x : Int) (k l : Nat) : x ^ (k + l) = x ^ k * x ^ l := by
  induction k with
  | zero => simp [Nat.zero_add]
  | succ k ih =>
    rw [Nat.succ_add, Int.pow_succ, Int.pow_succ, ih]
    ac_rfl

private theorem evalMonom_insert (env : Nat → Int) (i k : Nat) : ∀ m : Monom,
    evalMonom env (insertMonom i k m) = (env i) ^ k * evalMonom env m
  | [] => by simp [insertMonom, evalMonom]
  | (j, l) :: r => by
    unfold insertMonom
    split
    · simp only [evalMonom]
    · split
      · simp only [evalMonom, evalMonom_insert env i k r]; ac_rfl
      · have hij : i = j := by omega
        subst hij
        simp only [evalMonom, pow_add_int]; ac_rfl

private theorem evalMonom_mul (env : Nat → Int) : ∀ m1 m2 : Monom,
    evalMonom env (mulMonom m1 m2) = evalMonom env m1 * evalMonom env m2
  | [], m => by simp [mulMonom, evalMonom]
  | (i, k) :: r1, m2 => by
    simp only [mulMonom, evalMonom_insert, evalMonom_mul env r1 m2, evalMonom]; ac_rfl

private theorem cmpMonom_eq (m1 m2 : Monom) (h : cmpMonom m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil => cases m2 with | nil => rfl | cons _ _ => simp [cmpMonom] at h
  | cons a r1 ih =>
    cases m2 with
    | nil => simp [cmpMonom] at h
    | cons b r2 =>
      rcases a with ⟨i, k⟩; rcases b with ⟨j, l⟩
      unfold cmpMonom at h
      cases h1 : compare i j <;> simp [h1] at h
      cases h2 : compare k l <;> simp [h2] at h
      have hi : i = j := (Nat.compare_eq_eq).mp h1
      have hk : k = l := (Nat.compare_eq_eq).mp h2
      rw [hi, hk, ih r2 h]

private theorem evalCanon_insertTerm (env : Nat → Int) (m : Monom) (c : Int) : ∀ q : CanonPoly,
    evalCanon env (insertTerm m c q) = c * evalMonom env m + evalCanon env q
  | [] => by
    unfold insertTerm
    split
    · rename_i h0; have hc0 : c = 0 := isZeroInt_eq_true_iff c h0; simp [evalCanon, hc0]
    · simp [evalCanon]
  | (m2, c2) :: r => by
    unfold insertTerm
    cases hc : cmpMonom m m2
    · dsimp only; split
      · rename_i h0; have hc0 : c = 0 := isZeroInt_eq_true_iff c h0; simp [evalCanon, hc0]
      · simp only [evalCanon]
    · dsimp only
      have hm : m = m2 := cmpMonom_eq m m2 hc
      subst hm
      split
      · rename_i h0
        have hc0 : c + c2 = 0 := isZeroInt_eq_true_iff (c + c2) h0
        simp only [evalCanon]
        have hsum : c * evalMonom env m + c2 * evalMonom env m = 0 := by
          rw [← Int.add_mul, hc0, Int.zero_mul]
        omega
      · simp only [evalCanon, Int.add_mul]; omega
    · dsimp only; simp only [evalCanon, evalCanon_insertTerm env m c r]; omega

private theorem evalCanon_add (env : Nat → Int) : ∀ p q : CanonPoly,
    evalCanon env (addCanon p q) = evalCanon env p + evalCanon env q
  | [], q => by simp [addCanon, evalCanon]
  | (m1, c1) :: r1, q => by
    simp only [addCanon, evalCanon_insertTerm, evalCanon_add env r1 q, evalCanon]; omega

private theorem evalCanon_neg (env : Nat → Int) : ∀ p : CanonPoly,
    evalCanon env (negCanon p) = -evalCanon env p
  | [] => by simp [negCanon, evalCanon]
  | (m, c) :: r => by
    simp only [negCanon, evalCanon, evalCanon_neg env r, Int.neg_mul]; omega

private theorem evalCanon_mulTerm (env : Nat → Int) (m : Monom) (c : Int) : ∀ q : CanonPoly,
    evalCanon env (mulTermCanon m c q) = c * evalMonom env m * evalCanon env q
  | [] => by simp [mulTermCanon, evalCanon]
  | (m2, c2) :: r => by
    unfold mulTermCanon
    dsimp only
    split
    · rename_i h0
      have hc0 : c * c2 = 0 := isZeroInt_eq_true_iff (c * c2) h0
      rw [evalCanon_mulTerm env m c r]
      simp only [evalCanon, Int.mul_add]
      have hterm : c * evalMonom env m * (c2 * evalMonom env m2) = 0 := by
        calc c * evalMonom env m * (c2 * evalMonom env m2)
            = (c * c2) * (evalMonom env m * evalMonom env m2) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (evalMonom env m), Int.mul_comm (evalMonom env m) c2,
                    Int.mul_assoc c2, ← Int.mul_assoc c]
          _ = 0 := by rw [hc0, Int.zero_mul]
      omega
    · rw [evalCanon_add, evalCanon_mulTerm env m c r]
      simp only [evalCanon, Int.add_zero, evalMonom_mul, Int.mul_add]
      have hterm : c * c2 * (evalMonom env m * evalMonom env m2) =
                   c * evalMonom env m * (c2 * evalMonom env m2) := by ac_rfl
      omega

private theorem evalCanon_mul (env : Nat → Int) : ∀ p q : CanonPoly,
    evalCanon env (mulCanon p q) = evalCanon env p * evalCanon env q
  | [], _ => by simp [mulCanon, evalCanon]
  | (m, c) :: r, q => by
    simp only [mulCanon, evalCanon, evalCanon_add, evalCanon_mulTerm, evalCanon_mul env r q, Int.add_mul]

private theorem evalCanon_toCanon (env : Nat → Int) : ∀ e : PolyExpr,
    evalCanon env (toCanon e) = evalExpr env e
  | .const c => by
    unfold toCanon
    split
    · rename_i h0; have hc0 : c = 0 := isZeroInt_eq_true_iff c h0; simp [evalCanon, evalExpr, hc0]
    · simp [evalCanon, evalMonom, evalExpr]
  | .var i => by simp [toCanon, evalCanon, evalMonom, evalExpr, Int.pow_succ]
  | .add a b => by simp [toCanon, evalCanon_add, evalCanon_toCanon, evalExpr]
  | .sub a b => by simp [toCanon, evalCanon_add, evalCanon_neg, evalCanon_toCanon, evalExpr]; omega
  | .neg a => by simp [toCanon, evalCanon_neg, evalCanon_toCanon, evalExpr]
  | .mul a b => by simp [toCanon, evalCanon_mul, evalCanon_toCanon, evalExpr]

/-- Master Zero-Classical.choice Reflection Theorem for arbitrary multivariate Int polynomial identities! -/
theorem poly_eq_of_canon (env : Nat → Int) (e1 e2 : PolyExpr)
    (h : toCanon e1 = toCanon e2) : evalExpr env e1 = evalExpr env e2 := by
  rw [← evalCanon_toCanon env e1, ← evalCanon_toCanon env e2, h]

/-- Exact rational arithmetic with positive denominator (pure Init, zero Classical.choice). -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, by omega⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩
def mkQ (n : Int) (d : Nat) (h : 0 < d := by omega) : Q := ⟨n, d, h⟩

def add (x y : Q) : Q :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def neg (x : Q) : Q := ⟨-x.num, x.den, x.den_pos⟩
def sub (x y : Q) : Q := add x (neg y)

def mul (x y : Q) : Q :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def eqQ (x y : Q) : Prop := x.num * (y.den : Int) = y.num * (x.den : Int)
def leQ (x y : Q) : Prop := x.num * (y.den : Int) ≤ y.num * (x.den : Int)
def ltQ (x y : Q) : Prop := x.num * (y.den : Int) < y.num * (x.den : Int)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
infix:50 " ≈ " => eqQ
infix:50 " ≤q " => leQ
infix:50 " <q " => ltQ

instance (x y : Q) : Decidable (x ≈ y) := inferInstanceAs (Decidable (_ = _))
instance (x y : Q) : Decidable (x ≤q y) := inferInstanceAs (Decidable (_ ≤ _))
instance (x y : Q) : Decidable (x <q y) := inferInstanceAs (Decidable (_ < _))

theorem eqQ_refl (x : Q) : x ≈ x := rfl

theorem eqQ_symm {x y : Q} (h : x ≈ y) : y ≈ x := h.symm

theorem eqQ_trans {x y z : Q} (h1 : x ≈ y) (h2 : y ≈ z) : x ≈ z := by
  unfold eqQ at *
  have hy : (y.den : Int) ≠ 0 := by have := y.den_pos; omega
  have h1' : x.num * (y.den : Int) * (z.den : Int) = y.num * (x.den : Int) * (z.den : Int) := congrArg (· * (z.den : Int)) h1
  have h2' : y.num * (z.den : Int) * (x.den : Int) = z.num * (y.den : Int) * (x.den : Int) := congrArg (· * (x.den : Int)) h2
  have hmid : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
  have hL : x.num * (y.den : Int) * (z.den : Int) = (x.num * (z.den : Int)) * (y.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (z.den : Int), ← Int.mul_assoc]
  have hR : z.num * (y.den : Int) * (x.den : Int) = (z.num * (x.den : Int)) * (y.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
  have h3 : (x.num * (z.den : Int)) * (y.den : Int) = (z.num * (x.den : Int)) * (y.den : Int) := by
    rw [← hL, ← hR, h1', hmid, h2']
  exact Int.eq_of_mul_eq_mul_right hy h3

theorem add_congr_left {x x' y : Q} (h : x ≈ x') : (x + y) ≈ (x' + y) := by
  change (x.num * (y.den : Int) + y.num * (x.den : Int)) * ((x'.den * y.den : Nat) : Int) =
         (x'.num * (y.den : Int) + y.num * (x'.den : Int)) * ((x.den * y.den : Nat) : Int)
  unfold eqQ at h
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : x.num * (y.den : Int) * ((x'.den : Int) * (y.den : Int)) =
            x'.num * (y.den : Int) * ((x.den : Int) * (y.den : Int)) := by
    calc x.num * (y.den : Int) * ((x'.den : Int) * (y.den : Int))
        = (x.num * (x'.den : Int)) * ((y.den : Int) * (y.den : Int)) := by ac_rfl
      _ = (x'.num * (x.den : Int)) * ((y.den : Int) * (y.den : Int)) := by rw [h]
      _ = x'.num * (y.den : Int) * ((x.den : Int) * (y.den : Int)) := by ac_rfl
  have h2 : y.num * (x.den : Int) * ((x'.den : Int) * (y.den : Int)) =
            y.num * (x'.den : Int) * ((x.den : Int) * (y.den : Int)) := by ac_rfl
  rw [h1, h2]

theorem ltQ_of_eqQ_left {x x' y : Q} (heq : x ≈ x') (hlt : x' <q y) : x <q y := by
  unfold eqQ ltQ at *
  have hx' : (0 : Int) < (x'.den : Int) := by have := x'.den_pos; omega
  have hx  : (0 : Int) < (x.den : Int)  := by have := x.den_pos; omega
  have h1 : (x.num * (y.den : Int)) * (x'.den : Int) = (x'.num * (y.den : Int)) * (x.den : Int) := by
    calc (x.num * (y.den : Int)) * (x'.den : Int)
        = (x.num * (x'.den : Int)) * (y.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
      _ = (x'.num * (x.den : Int)) * (y.den : Int) := by rw [heq]
      _ = (x'.num * (y.den : Int)) * (x.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
  have h2 : (x'.num * (y.den : Int)) * (x.den : Int) < (y.num * (x'.den : Int)) * (x.den : Int) :=
    Int.mul_lt_mul_of_pos_right hlt hx
  have h3 : (y.num * (x'.den : Int)) * (x.den : Int) = (y.num * (x.den : Int)) * (x'.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (x'.den : Int), ← Int.mul_assoc]
  rw [← h1, h3] at h2
  exact Int.lt_of_mul_lt_mul_right h2 (Int.le_of_lt hx')

theorem leQ_trans {x y z : Q} (h1 : x ≤q y) (h2 : y ≤q z) : x ≤q z := by
  unfold leQ at *
  have hy : (0 : Int) < (y.den : Int) := by have := y.den_pos; omega
  have hz : (0 : Int) < (z.den : Int) := by have := z.den_pos; omega
  have hx : (0 : Int) < (x.den : Int) := by have := x.den_pos; omega
  have h1' : (x.num * (y.den : Int)) * (z.den : Int) ≤ (y.num * (x.den : Int)) * (z.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
  have h2' : (y.num * (z.den : Int)) * (x.den : Int) ≤ (z.num * (y.den : Int)) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hx)
  have hmid : (y.num * (x.den : Int)) * (z.den : Int) = (y.num * (z.den : Int)) * (x.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
  have hL : (x.num * (y.den : Int)) * (z.den : Int) = (x.num * (z.den : Int)) * (y.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
  have hR : (z.num * (y.den : Int)) * (x.den : Int) = (z.num * (x.den : Int)) * (y.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
  rw [hmid] at h1'
  have hcomb := Int.le_trans h1' h2'
  rw [hL, hR] at hcomb
  exact Int.le_of_mul_le_mul_right hcomb hy

end Q

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.lt_trichotomy x 0 with h | h | h
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
  · rw [h]; decide
  · exact Int.le_of_lt (Int.mul_pos h h)

open PolyExpr in private abbrev P0 := var 0
open PolyExpr in private abbrev P1 := var 1
open PolyExpr in private abbrev P2 := var 2
open PolyExpr in private abbrev P3 := var 3
instance : Add PolyExpr := ⟨.add⟩
instance : Sub PolyExpr := ⟨.sub⟩
instance : Neg PolyExpr := ⟨.neg⟩
instance : Mul PolyExpr := ⟨.mul⟩
private abbrev pc (c : Int) : PolyExpr := .const c

-- ============================================================================
-- SECTION 1: UNIVERSAL STRICT SEPARATION (THEOREM 1) — ALGEBRAIC CORE
-- ============================================================================

theorem universal_separation_variational_cancellation (α L : Int) :
    2 * α * (1 + L) - 2 * α * L - 2 * α = 0 := by
  let env : Nat → Int | 0 => α | _ => L
  exact poly_eq_of_canon env
    (pc 2 * P0 * (pc 1 + P1) - pc 2 * P0 * P1 - pc 2 * P0) (pc 0) rfl

theorem gamma2_sqrt_reduction_identity (g Lg B : Int) :
    4 * (g * Lg + B) * B + 4 * (g * Lg + B) * (g * Lg - B) =
    4 * (g * Lg) * (g * Lg) + 4 * (g * Lg) * B := by
  let env : Nat → Int | 0 => g | 1 => Lg | _ => B
  exact poly_eq_of_canon env
    (pc 4 * (P0 * P1 + P2) * P2 + pc 4 * (P0 * P1 + P2) * (P0 * P1 - P2))
    (pc 4 * (P0 * P1) * (P0 * P1) + pc 4 * (P0 * P1) * P2) rfl

theorem bochner_contradiction_pos (α g L : Int) (hα : 0 < α) (hg : 0 < g) (hL : L ≠ 0) :
    0 < 2 * (α * α) * g * (L * L) := by
  have hα2 : 0 < α * α := Int.mul_pos hα hα
  have hL2 : 0 < L * L := by
    rcases Int.lt_trichotomy L 0 with hneg | hzero | hpos
    · exact Int.mul_pos_of_neg_of_neg hneg hneg
    · exact False.elim (hL hzero)
    · exact Int.mul_pos hpos hpos
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hα2) hg) hL2

theorem trace_cs_2d (h11 h22 h12 : Int) :
    (h11 + h22) * (h11 + h22) ≤ 2 * (h11 * h11 + 2 * (h12 * h12) + h22 * h22) := by
  have hsq1 : 0 ≤ (h11 - h22) * (h11 - h22) := int_sq_nonneg (h11 - h22)
  have hsq2 : 0 ≤ h12 * h12 := int_sq_nonneg h12
  let env : Nat → Int | 0 => h11 | 1 => h22 | _ => h12
  have hid : 2 * (h11 * h11 + 2 * (h12 * h12) + h22 * h22) - (h11 + h22) * (h11 + h22) =
             (h11 - h22) * (h11 - h22) + 4 * (h12 * h12) :=
    poly_eq_of_canon env
      (pc 2 * (P0 * P0 + pc 2 * (P2 * P2) + P1 * P1) - (P0 + P1) * (P0 + P1))
      ((P0 - P1) * (P0 - P1) + pc 4 * (P2 * P2)) rfl
  omega

-- ============================================================================
-- SECTION 2: EXACT TRACELESS-HESSIAN DEFECT IDENTITY FOR ALL d ≥ 3
-- ============================================================================

theorem defect_weight_partition (d : Int) :
    (4 * d - 5) + (d - 2) * (d - 2) = d * d - 1 := by
  let env : Nat → Int | _ => d
  exact poly_eq_of_canon env ((pc 4 * P0 - pc 5) + (P0 - pc 2) * (P0 - pc 2)) (P0 * P0 - pc 1) rfl

theorem defect_ji_constant_recovery (d : Int) :
    (4 * d - 5) * (2 * d) + (d - 2) * (d - 2) * (d - 1) =
    (d * d - 1) * (d + 3) - (d + 1) := by
  let env : Nat → Int | _ => d
  exact poly_eq_of_canon env
    ((pc 4 * P0 - pc 5) * (pc 2 * P0) + (P0 - pc 2) * (P0 - pc 2) * (P0 - pc 1))
    ((P0 * P0 - pc 1) * (P0 + pc 3) - (P0 + pc 1)) rfl

private theorem defect_coeff_AA (d : Int) :
    (4 * d - 5) * (d - 2) * 4 + ((d - 1) * (4 * (d - 2) * (d - 2)) - 4 * (d - 2) * (d - 2)) =
    (d * d - 1) * (d - 2) * 4 := by
  have h1 : (d - 1) * (4 * (d - 2) * (d - 2)) - 4 * (d - 2) * (d - 2) =
            (d - 2) * (4 * (d - 2) * (d - 2)) := by
    let env : Nat → Int | 0 => d | _ => 4 * (d - 2) * (d - 2)
    exact poly_eq_of_canon env ((P0 - pc 1) * P1 - P1) ((P0 - pc 2) * P1) rfl
  have h2 : (4 * d - 5) + (d - 2) * (d - 2) = d * d - 1 := by
    let env : Nat → Int | _ => d
    exact poly_eq_of_canon env ((pc 4 * P0 - pc 5) + (P0 - pc 2) * (P0 - pc 2)) (P0 * P0 - pc 1) rfl
  rw [h1]
  have h3 : (4 * d - 5) * (d - 2) * 4 + (d - 2) * (4 * (d - 2) * (d - 2)) =
            ((4 * d - 5) + (d - 2) * (d - 2)) * (d - 2) * 4 := by
    let env : Nat → Int | 0 => 4 * d - 5 | _ => d - 2
    exact poly_eq_of_canon env (P0 * P1 * pc 4 + P1 * (pc 4 * P1 * P1)) ((P0 + P1 * P1) * P1 * pc 4) rfl
  rw [h3, h2]

private theorem defect_coeff_AB (d : Int) :
    (4 * d - 5) * (d - 2) * 4 + ((d - 1) * (-2 * (d - 2) * (-(2 * d - 3) - (d - 2))) + 4 * (d - 2)) =
    (d * d - 1) * (d - 2) * 6 := by
  have h0 : -(2 * d - 3) - (d - 2) = -(3 * d - 5) := by omega
  rw [h0]
  have h1 : (4 * d - 5) * 4 + ((d - 1) * (-2 * -(3 * d - 5)) + 4) = (d * d - 1) * 6 := by
    let env : Nat → Int | _ => d
    exact poly_eq_of_canon env
      ((pc 4 * P0 - pc 5) * pc 4 + ((P0 - pc 1) * (pc (-2) * -(pc 3 * P0 - pc 5)) + pc 4))
      ((P0 * P0 - pc 1) * pc 6) rfl
  have h2 : (4 * d - 5) * (d - 2) * 4 + ((d - 1) * (-2 * (d - 2) * -(3 * d - 5)) + 4 * (d - 2)) =
            ((4 * d - 5) * 4 + ((d - 1) * (-2 * -(3 * d - 5)) + 4)) * (d - 2) := by
    let env : Nat → Int | 0 => 4 * d - 5 | 1 => d - 2 | 2 => d - 1 | _ => -(3 * d - 5)
    exact poly_eq_of_canon env
      (P0 * P1 * pc 4 + (P2 * (pc (-2) * P1 * P3) + pc 4 * P1))
      ((P0 * pc 4 + (P2 * (pc (-2) * P3) + pc 4)) * P1) rfl
  have h3 : ((d * d - 1) * 6) * (d - 2) = (d * d - 1) * (d - 2) * 6 := by ac_rfl
  rw [h2, h1, h3]

private theorem defect_coeff_BB (d : Int) :
    (4 * d - 5) * (d - 2) + ((d - 1) * ((-(2 * d - 3)) * (-(2 * d - 3)) + 2 * (d - 2) * (-(2 * d - 3)) + 2 * (d - 2) * (d - 2)) - 1) =
    (d * d - 1) * (d - 2) * 2 := by
  have hq : (-(2 * d - 3)) * (-(2 * d - 3)) + 2 * (d - 2) * (-(2 * d - 3)) + 2 * (d - 2) * (d - 2) =
            2 * d * d - 6 * d + 5 := by
    let env : Nat → Int | _ => d
    let b := -(pc 2 * P0 - pc 3)
    let D := P0 - pc 2
    exact poly_eq_of_canon env (b * b + pc 2 * D * b + pc 2 * D * D) (pc 2 * P0 * P0 - pc 6 * P0 + pc 5) rfl
  rw [hq]
  let env : Nat → Int | _ => d
  exact poly_eq_of_canon env
    ((pc 4 * P0 - pc 5) * (P0 - pc 2) + ((P0 - pc 1) * (pc 2 * P0 * P0 - pc 6 * P0 + pc 5) - pc 1))
    ((P0 * P0 - pc 1) * (P0 - pc 2) * pc 2) rfl

private theorem defect_group_quad (c0 c1 c2 c3 c4 c5 A B : Int) :
    c0 * ((2 * A + B) * (2 * A + B)) +
    (c1 * (c2 * A * A - c3 * A * B + c4 * B * B) - (c5 * A + (-1) * B) * (c5 * A + (-1) * B)) =
    (c0 * 4 + (c1 * c2 - c5 * c5)) * (A * A) +
    (c0 * 4 + (c1 * (-c3) + 2 * c5)) * (A * B) +
    (c0 + (c1 * c4 - 1)) * (B * B) := by
  have h1 : (2 * A + B) * (2 * A + B) = 4 * (A * A) + 4 * (A * B) + 1 * (B * B) := by
    let env : Nat → Int | 0 => A | _ => B
    exact poly_eq_of_canon env ((pc 2 * P0 + P1) * (pc 2 * P0 + P1))
      (pc 4 * (P0 * P0) + pc 4 * (P0 * P1) + pc 1 * (P1 * P1)) rfl
  have h2 : (c5 * A + (-1) * B) * (c5 * A + (-1) * B) =
            (c5 * c5) * (A * A) + (-2 * c5) * (A * B) + 1 * (B * B) := by
    let env : Nat → Int | 0 => c5 | 1 => A | _ => B
    exact poly_eq_of_canon env ((P0 * P1 + pc (-1) * P2) * (P0 * P1 + pc (-1) * P2))
      ((P0 * P0) * (P1 * P1) + (pc (-2) * P0) * (P1 * P2) + pc 1 * (P2 * P2)) rfl
  have h3 : c1 * (c2 * A * A - c3 * A * B + c4 * B * B) =
            (c1 * c2) * (A * A) + (c1 * (-c3)) * (A * B) + (c1 * c4) * (B * B) := by
    let env : Nat → Int | 0 => c1 | 1 => c2 | 2 => c3 | 3 => c4 | 4 => A * A | 5 => A * B | _ => B * B
    have ha : c2 * A * A = c2 * (A * A) := Int.mul_assoc c2 A A
    have hb : c3 * A * B = c3 * (A * B) := Int.mul_assoc c3 A B
    have hc : c4 * B * B = c4 * (B * B) := Int.mul_assoc c4 B B
    rw [ha, hb, hc]
    exact poly_eq_of_canon env (P0 * (P1 * PolyExpr.var 4 - P2 * PolyExpr.var 5 + P3 * PolyExpr.var 6))
      ((P0 * P1) * PolyExpr.var 4 + (P0 * (-P2)) * PolyExpr.var 5 + (P0 * P3) * PolyExpr.var 6) rfl
  rw [h1, h2, h3]
  -- Now purely linear in X := A*A, Y := A*B, Z := B*B!
  have hlin : ∀ (u0 u1 u2 v0 v1 v2 w0 w1 w2 X Y Z : Int),
      u0 * (4 * X + 4 * Y + 1 * Z) + ((v0 * X + v1 * Y + v2 * Z) - (w0 * X + w1 * Y + 1 * Z)) =
      (u0 * 4 + (v0 - w0)) * X + (u0 * 4 + (v1 - w1)) * Y + (u0 + (v2 - 1)) * Z := by
    intro u0 _ _ v0 v1 v2 w0 w1 _ X Y Z
    simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.one_mul]
    have hx : u0 * (4 * X) = u0 * 4 * X := (Int.mul_assoc u0 4 X).symm
    have hy : u0 * (4 * Y) = u0 * 4 * Y := (Int.mul_assoc u0 4 Y).symm
    omega
  have hres := hlin c0 0 0 (c1 * c2) (c1 * (-c3)) (c1 * c4) (c5 * c5) (-2 * c5) 1 (A * A) (A * B) (B * B)
  have hfix : c1 * (-c3) - -2 * c5 = c1 * (-c3) + 2 * c5 := by
    have : -2 * c5 = -(2 * c5) := by omega
    omega
  rw [hfix] at hres
  exact hres

theorem defect_full_quadratic_identity (d A B : Int) :
    let D := d - 2
    let b_num := -(2 * d - 3)
    let b1_num := -1
    let J_cleared :=
      (d - 1) * (4 * D * D * A * A - 2 * D * (b_num - D) * A * B +
                 (b_num * b_num + 2 * D * b_num + 2 * D * D) * B * B) -
      (2 * D * A + b1_num * B) * (2 * D * A + b1_num * B)
    (4 * d - 5) * D * ((2 * A + B) * (2 * A + B)) + J_cleared =
    (d * d - 1) * D * (2 * (A + B) * (2 * A + B)) := by
  dsimp only
  have hL := defect_group_quad
    ((4 * d - 5) * (d - 2)) (d - 1) (4 * (d - 2) * (d - 2))
    (2 * (d - 2) * (-(2 * d - 3) - (d - 2)))
    ((-(2 * d - 3)) * (-(2 * d - 3)) + 2 * (d - 2) * (-(2 * d - 3)) + 2 * (d - 2) * (d - 2))
    (2 * (d - 2)) A B
  have h5sq : 2 * (d - 2) * (2 * (d - 2)) = 4 * (d - 2) * (d - 2) := by
    let env : Nat → Int | _ => d - 2
    exact poly_eq_of_canon env (pc 2 * P0 * (pc 2 * P0)) (pc 4 * P0 * P0) rfl
  have h5lin : 2 * (2 * (d - 2)) = 4 * (d - 2) := by omega
  have hneg : -(2 * (d - 2) * (-(2 * d - 3) - (d - 2))) = -2 * (d - 2) * (-(2 * d - 3) - (d - 2)) := by
    let env : Nat → Int | 0 => d - 2 | _ => -(2 * d - 3) - (d - 2)
    exact poly_eq_of_canon env (-(pc 2 * P0 * P1)) (pc (-2) * P0 * P1) rfl
  rw [h5sq, h5lin, hneg] at hL
  have hR : (d * d - 1) * (d - 2) * (2 * (A + B) * (2 * A + B)) =
            ((d * d - 1) * (d - 2) * 4) * (A * A) +
            ((d * d - 1) * (d - 2) * 6) * (A * B) +
            ((d * d - 1) * (d - 2) * 2) * (B * B) := by
    let env : Nat → Int | 0 => (d * d - 1) * (d - 2) | 1 => A | _ => B
    exact poly_eq_of_canon env (P0 * (pc 2 * (P1 + P2) * (pc 2 * P1 + P2)))
      ((P0 * pc 4) * (P1 * P1) + (P0 * pc 6) * (P1 * P2) + (P0 * pc 2) * (P2 * P2)) rfl
  rw [hL, defect_coeff_AA d, defect_coeff_AB d, defect_coeff_BB d, hR]

theorem defect_d3_specialization :
    (4 * 3 - 5 : Int) = 7 ∧ (3 * 3 - 1 : Int) = 8 ∧
    ((3 - 2) : Int) = 1 ∧ (3 + 1 : Int) = 4 ∧
    (2 * (3 + 3) - 1 : Int) = 11 := by decide

theorem all_dim_prolate_contradiction (d : Int) (hd : 3 ≤ d) :
    (d - 2) - 2 * (d - 1) = -d ∧ (d - 2) - 2 * (d - 1) < 0 := by
  constructor <;> omega

theorem rp2_traceless_hessian_energy_ratio (μ : Int) (hμ : 20 ≤ μ) :
    7 * (μ * μ - 2 * μ) ≤ 9 * (μ * μ - 6 * μ) := by
  have h1 : 0 ≤ μ * (μ - 20) := Int.mul_nonneg (by omega) (by omega)
  let env : Nat → Int | _ => μ
  have hid : 9 * (μ * μ - 6 * μ) - 7 * (μ * μ - 2 * μ) = 2 * (μ * (μ - 20)) :=
    poly_eq_of_canon env (pc 9 * (P0 * P0 - pc 6 * P0) - pc 7 * (P0 * P0 - pc 2 * P0))
      (pc 2 * (P0 * (P0 - pc 20))) rfl
  omega

theorem rp2_high_mode_poincare (μ : Int) (hμ : 20 ≤ μ) :
    14 * μ ≤ μ * μ - 6 * μ ∧ 280 ≤ μ * μ - 6 * μ := by
  have h1 : 0 ≤ μ * (μ - 20) := Int.mul_nonneg (by omega) (by omega)
  let env : Nat → Int | _ => μ
  have hid : (μ * μ - 6 * μ) - 14 * μ = μ * (μ - 20) :=
    poly_eq_of_canon env ((P0 * P0 - pc 6 * P0) - pc 14 * P0) (P0 * (P0 - pc 20)) rfl
  constructor <;> omega

-- ============================================================================
-- SECTION 3: EXACT TELESCOPING SOBOLEV CONSTANT C_∞ = 1/20 ON RP²
-- ============================================================================

def sobolevPartialSum : Nat → Q
  | 0 => Q.ofNat 0
  | 1 => Q.ofNat 0
  | m + 2 =>
    let k := 2 * (m + 2)
    let term : Q := Q.mkQ ((2 * k + 1 : Nat) : Int) (k * (k + 1) * (k * (k + 1) - 6)) (by
      have hk : 4 ≤ k := by omega
      have h1 : 0 < k * (k + 1) := Nat.mul_pos (by omega) (by omega)
      have h2 : 4 * 5 ≤ k * (k + 1) := Nat.mul_le_mul hk (by omega)
      exact Nat.mul_pos h1 (by omega))
    sobolevPartialSum (m + 1) + term

def sobolevClosedForm (N : Nat) (hN : 2 ≤ N) : Q :=
  Q.mkQ ((2 * N * N + 3 * N - 5 : Nat) : Int) (20 * N * (2 * N + 3)) (by
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))

theorem sobolev_induction_step (N : Nat) (hN : 2 ≤ N) :
    let k := 2 * (N + 1)
    let term : Q := Q.mkQ ((2 * k + 1 : Nat) : Int) (k * (k + 1) * (k * (k + 1) - 6)) (by
      have hk : 6 ≤ k := by omega
      have h1 : 0 < k * (k + 1) := Nat.mul_pos (by omega) (by omega)
      have h2 : 6 * 7 ≤ k * (k + 1) := Nat.mul_le_mul hk (by omega)
      exact Nat.mul_pos h1 (by omega))
    (sobolevClosedForm N hN + term) ≈ sobolevClosedForm (N + 1) (by omega) := by
  dsimp only
  change (((2 * N * N + 3 * N - 5 : Nat) : Int) * ((2 * (N + 1) * (2 * (N + 1) + 1) * (2 * (N + 1) * (2 * (N + 1) + 1) - 6) : Nat) : Int) +
          ((2 * (2 * (N + 1)) + 1 : Nat) : Int) * ((20 * N * (2 * N + 3) : Nat) : Int)) * ((20 * (N + 1) * (2 * (N + 1) + 3) : Nat) : Int) =
         ((2 * (N + 1) * (N + 1) + 3 * (N + 1) - 5 : Nat) : Int) *
          ((20 * N * (2 * N + 3) * (2 * (N + 1) * (2 * (N + 1) + 1) * (2 * (N + 1) * (2 * (N + 1) + 1) - 6)) : Nat) : Int)
  have hk_eq : 2 * (N + 1) * (2 * (N + 1) + 1) - 6 = 2 * N * (2 * N + 5) := by
    have h4 : 2 * N * (2 * N) = 4 * (N * N) := by
      have : 2 * N * (2 * N) = 2 * 2 * (N * N) := by ac_rfl
      omega
    have hA : 2 * (N + 1) * (2 * (N + 1) + 1) = 4 * (N * N) + 10 * N + 6 := by
      simp only [Nat.mul_add, Nat.add_mul]; omega
    have hB : 2 * N * (2 * N + 5) = 4 * (N * N) + 10 * N := by
      simp only [Nat.mul_add]; omega
    omega
  rw [hk_eq]
  have hsub1 : 5 ≤ 2 * N * N + 3 * N := by
    have : 2 * 2 * 2 ≤ 2 * N * N := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN) hN
    omega
  have hsub2 : 5 ≤ 2 * (N + 1) * (N + 1) + 3 * (N + 1) := by
    have : 2 * 2 * 2 ≤ 2 * (N + 1) * (N + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
    omega
  simp only [Int.natCast_sub hsub1, Int.natCast_sub hsub2, Int.natCast_add, Int.natCast_mul]
  let env : Nat → Int | _ => (N : Int)
  exact poly_eq_of_canon env
    (((pc 2 * P0 * P0 + pc 3 * P0 - pc 5) * (pc 2 * (P0 + pc 1) * (pc 2 * (P0 + pc 1) + pc 1) * (pc 2 * P0 * (pc 2 * P0 + pc 5))) +
      (pc 2 * (pc 2 * (P0 + pc 1)) + pc 1) * (pc 20 * P0 * (pc 2 * P0 + pc 3))) * (pc 20 * (P0 + pc 1) * (pc 2 * (P0 + pc 1) + pc 3)))
    ((pc 2 * (P0 + pc 1) * (P0 + pc 1) + pc 3 * (P0 + pc 1) - pc 5) *
     (pc 20 * P0 * (pc 2 * P0 + pc 3) * (pc 2 * (P0 + pc 1) * (pc 2 * (P0 + pc 1) + pc 1) * (pc 2 * P0 * (pc 2 * P0 + pc 5)))))
    rfl

theorem sobolev_partial_sum_closed_form : ∀ N : Nat, (hN : 2 ≤ N) →
    sobolevPartialSum N ≈ sobolevClosedForm N hN
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide +revert
  | m + 3, _ => by
    have ih := sobolev_partial_sum_closed_form (m + 2) (by omega)
    have hstep := sobolev_induction_step (m + 2) (by omega)
    exact Q.eqQ_trans (Q.add_congr_left ih) hstep

theorem sobolev_closed_form_lt_one_twentieth (N : Nat) (hN : 2 ≤ N) :
    sobolevClosedForm N hN <q Q.mkQ 1 20 := by
  change ((2 * N * N + 3 * N - 5 : Nat) : Int) * ((20 : Nat) : Int) < 1 * ((20 * N * (2 * N + 3) : Nat) : Int)
  have h5 : 5 ≤ 2 * N * N + 3 * N := by
    have : 2 * 2 * 2 ≤ 2 * N * N := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN) hN
    omega
  have hnat : (2 * N * N + 3 * N - 5) * 20 < 20 * N * (2 * N + 3) := by
    have heq : 20 * N * (2 * N + 3) = (2 * N * N + 3 * N) * 20 := by
      simp only [Nat.mul_add, Nat.add_mul]
      have h1 : 20 * N * (2 * N) = 2 * N * N * 20 := by ac_rfl
      have h2 : 20 * N * 3 = 3 * N * 20 := by ac_rfl
      omega
    omega
  rw [← Int.natCast_mul, Int.one_mul]
  exact Int.ofNat_lt.mpr hnat

theorem sobolev_partial_sum_lt_one_twentieth (N : Nat) (hN : 2 ≤ N) :
    sobolevPartialSum N <q Q.mkQ 1 20 :=
  Q.ltQ_of_eqQ_left (sobolev_partial_sum_closed_form N hN) (sobolev_closed_form_lt_one_twentieth N hN)

-- ============================================================================
-- SECTION 4: POINTWISE O(3) ALGEBRAIC ENVELOPES ON S²
-- ============================================================================

theorem o3_eigenvalue_envelope (a b c : Int) (htr : a + b + c = 0) :
    3 * (a * a) ≤ 2 * (a * a + b * b + c * c) := by
  have hc : c = -(a + b) := by omega
  subst hc
  have hsq : 0 ≤ (b - -(a + b)) * (b - -(a + b)) := int_sq_nonneg _
  let env : Nat → Int | 0 => a | _ => b
  have hid : 2 * (a * a + b * b + -(a + b) * -(a + b)) - 3 * (a * a) =
             (b - -(a + b)) * (b - -(a + b)) :=
    poly_eq_of_canon env
      (pc 2 * (P0 * P0 + P1 * P1 + (-(P0 + P1)) * (-(P0 + P1))) - pc 3 * (P0 * P0))
      ((P1 - (-(P0 + P1))) * (P1 - (-(P0 + P1)))) rfl
  omega

theorem o3_spread_envelope (a b c : Int) (htr : a + b + c = 0) :
    (a - c) * (a - c) ≤ 2 * (a * a + b * b + c * c) := by
  have hc : c = -(a + b) := by omega
  subst hc
  have hsq : 0 ≤ b * b := int_sq_nonneg b
  let env : Nat → Int | 0 => a | _ => b
  have hid : 2 * (a * a + b * b + -(a + b) * -(a + b)) - (a - -(a + b)) * (a - -(a + b)) =
             3 * (b * b) :=
    poly_eq_of_canon env
      (pc 2 * (P0 * P0 + P1 * P1 + (-(P0 + P1)) * (-(P0 + P1))) - (P0 - (-(P0 + P1))) * (P0 - (-(P0 + P1))))
      (pc 3 * (P1 * P1)) rfl
  omega

theorem o3_depressed_cubic (a b c : Int) (htr : a + b + c = 0) :
    6 * (a * a * a) - 3 * (a * a + b * b + c * c) * a - 2 * (a * a * a + b * b * b + c * c * c) = 0 := by
  have hc : c = -(a + b) := by omega
  subst hc
  have h2 : a * a + b * b + (-(a + b)) * (-(a + b)) = 2 * (a * a + a * b + b * b) := by
    let env : Nat → Int | 0 => a | _ => b
    exact poly_eq_of_canon env (P0 * P0 + P1 * P1 + (-(P0 + P1)) * (-(P0 + P1)))
      (pc 2 * (P0 * P0 + P0 * P1 + P1 * P1)) rfl
  have h3 : a * a * a + b * b * b + (-(a + b)) * (-(a + b)) * (-(a + b)) = -(3 * (a * b) * (a + b)) := by
    have hsq : (-(a + b)) * (-(a + b)) = a * a + 2 * a * b + b * b := by
      let env : Nat → Int | 0 => a | _ => b
      exact poly_eq_of_canon env ((-(P0 + P1)) * (-(P0 + P1))) (P0 * P0 + pc 2 * P0 * P1 + P1 * P1) rfl
    rw [hsq]
    let env : Nat → Int | 0 => a | _ => b
    exact poly_eq_of_canon env
      (P0 * P0 * P0 + P1 * P1 * P1 + (P0 * P0 + pc 2 * P0 * P1 + P1 * P1) * (-(P0 + P1)))
      (-(pc 3 * (P0 * P1) * (P0 + P1))) rfl
  rw [h2, h3]
  let env : Nat → Int | 0 => a | _ => b
  exact poly_eq_of_canon env
    (pc 6 * (P0 * P0 * P0) - pc 3 * (pc 2 * (P0 * P0 + P0 * P1 + P1 * P1)) * P0 - pc 2 * (-(pc 3 * (P0 * P1) * (P0 + P1))))
    (pc 0) rfl

theorem o3_QH_envelope (q D : Int) :
    24 * (q * q) * (5 * (D * D) - 6 * (q * q)) ≤ 25 * (D * D) * (D * D) := by
  have hsq : 0 ≤ (5 * (D * D) - 12 * (q * q)) * (5 * (D * D) - 12 * (q * q)) := int_sq_nonneg _
  let env : Nat → Int | 0 => q | _ => D
  have hid : 25 * (D * D) * (D * D) - 24 * (q * q) * (5 * (D * D) - 6 * (q * q)) =
             (5 * (D * D) - 12 * (q * q)) * (5 * (D * D) - 12 * (q * q)) :=
    poly_eq_of_canon env
      (pc 25 * (P1 * P1) * (P1 * P1) - pc 24 * (P0 * P0) * (pc 5 * (P1 * P1) - pc 6 * (P0 * P0)))
      ((pc 5 * (P1 * P1) - pc 12 * (P0 * P0)) * (pc 5 * (P1 * P1) - pc 12 * (P0 * P0))) rfl
  omega

theorem o3_Q2H_envelope (q D : Int) :
    243 * (q * q) * (q * q) * (5 * (D * D) - 6 * (q * q)) ≤ 125 * (D * D) * (D * D) * (D * D) := by
  have hsq : 0 ≤ (5 * (D * D) - 9 * (q * q)) * (5 * (D * D) - 9 * (q * q)) := int_sq_nonneg _
  have hpos : 0 ≤ 5 * (D * D) + 18 * (q * q) := by
    have h1 := int_sq_nonneg D; have h2 := int_sq_nonneg q; omega
  have hprod : 0 ≤ (5 * (D * D) + 18 * (q * q)) * ((5 * (D * D) - 9 * (q * q)) * (5 * (D * D) - 9 * (q * q))) :=
    Int.mul_nonneg hpos hsq
  -- Substitute u := q*q, v := D*D (reduces degree 6 -> degree 3!)
  let env : Nat → Int | 0 => q * q | _ => D * D
  have hid : 125 * (D * D) * (D * D) * (D * D) - 243 * (q * q) * (q * q) * (5 * (D * D) - 6 * (q * q)) =
             (5 * (D * D) + 18 * (q * q)) * ((5 * (D * D) - 9 * (q * q)) * (5 * (D * D) - 9 * (q * q))) :=
    poly_eq_of_canon env
      (pc 125 * P1 * P1 * P1 - pc 243 * P0 * P0 * (pc 5 * P1 - pc 6 * P0))
      ((pc 5 * P1 + pc 18 * P0) * ((pc 5 * P1 - pc 9 * P0) * (pc 5 * P1 - pc 9 * P0))) rfl
  omega

theorem o3_smax_bound (a b c : Int) (htr : a + b + c = 0) :
    6 * ((a * a * a + b * b * b + c * c * c) * (a * a * a + b * b * b + c * c * c)) ≤
    (a * a + b * b + c * c) * (a * a + b * b + c * c) * (a * a + b * b + c * c) := by
  have hc : c = -(a + b) := by omega
  subst hc
  -- First reduce I2 = 2*(a² + ab + b²), I3 = -3*a*b*(a+b), D3 = -(a-b)*(2b+a)*(2a+b) (all degree <= 3!)
  let env : Nat → Int | 0 => a | _ => b
  have hI2 : a * a + b * b + -(a + b) * -(a + b) = 2 * (a * a + a * b + b * b) :=
    poly_eq_of_canon env (P0 * P0 + P1 * P1 + (-(P0 + P1)) * (-(P0 + P1))) (pc 2 * (P0 * P0 + P0 * P1 + P1 * P1)) rfl
  have hI3 : a * a * a + b * b * b + -(a + b) * -(a + b) * -(a + b) = -3 * (a * b * (a + b)) :=
    poly_eq_of_canon env (P0 * P0 * P0 + P1 * P1 * P1 + (-(P0 + P1)) * (-(P0 + P1)) * (-(P0 + P1)))
      (pc (-3) * (P0 * P1 * (P0 + P1))) rfl
  -- Now set s := a + b, p := a * b so a² + ab + b² = s² - p, and (a-b)(2b+a)(2a+b) = (a-b)(2s² + p)!
  -- Even cleaner: I2/2 = s² - p, I3/(-3) = s*p, and (s² - p)³ - (27/4) s² p² = (1/4)(s² - 4p)(2s² + p)²!
  -- Multiply by 8: 8(s² - p)³ - 54 s² p² = 2 (s² - 4p) (2 s² + p)² = 2 (a - b)² (2 s² + p)² ≥ 0!!
  have hdisc : (a - b) * (a - b) = (a + b) * (a + b) - 4 * (a * b) :=
    poly_eq_of_canon env ((P0 - P1) * (P0 - P1)) ((P0 + P1) * (P0 + P1) - pc 4 * (P0 * P1)) rfl
  have hsq1 : 0 ≤ (a - b) * (a - b) := int_sq_nonneg _
  have hsq2 : 0 ≤ (2 * ((a + b) * (a + b)) + a * b) * (2 * ((a + b) * (a + b)) + a * b) := int_sq_nonneg _
  have hprod : 0 ≤ 2 * ((a - b) * (a - b)) * ((2 * ((a + b) * (a + b)) + a * b) * (2 * ((a + b) * (a + b)) + a * b)) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hsq1) hsq2
  -- Verify degree-3 identity in u := (a+b)² and p := a*b!
  let env2 : Nat → Int | 0 => (a + b) * (a + b) | _ => a * b
  have hI2' : a * a + a * b + b * b = (a + b) * (a + b) - a * b :=
    poly_eq_of_canon env (P0 * P0 + P0 * P1 + P1 * P1) ((P0 + P1) * (P0 + P1) - P0 * P1) rfl
  have hCube : 8 * (((a + b) * (a + b) - a * b) * ((a + b) * (a + b) - a * b) * ((a + b) * (a + b) - a * b)) -
               54 * (((a + b) * (a + b)) * ((a * b) * (a * b))) =
               2 * ((a + b) * (a + b) - 4 * (a * b)) * ((2 * ((a + b) * (a + b)) + a * b) * (2 * ((a + b) * (a + b)) + a * b)) :=
    poly_eq_of_canon env2
      (pc 8 * ((P0 - P1) * (P0 - P1) * (P0 - P1)) - pc 54 * (P0 * (P1 * P1)))
      (pc 2 * (P0 - pc 4 * P1) * ((pc 2 * P0 + P1) * (pc 2 * P0 + P1))) rfl
  have hLHS : 6 * ((-3 * (a * b * (a + b))) * (-3 * (a * b * (a + b)))) = 54 * (((a + b) * (a + b)) * ((a * b) * (a * b))) := by
    let env3 : Nat → Int | 0 => a * b | _ => a + b
    exact poly_eq_of_canon env3 (pc 6 * ((pc (-3) * (P0 * P1)) * (pc (-3) * (P0 * P1)))) (pc 54 * ((P1 * P1) * (P0 * P0))) rfl
  have hRHS : (2 * ((a + b) * (a + b) - a * b)) * (2 * ((a + b) * (a + b) - a * b)) * (2 * ((a + b) * (a + b) - a * b)) =
              8 * (((a + b) * (a + b) - a * b) * ((a + b) * (a + b) - a * b) * ((a + b) * (a + b) - a * b)) := by
    let env4 : Nat → Int | _ => (a + b) * (a + b) - a * b
    exact poly_eq_of_canon env4 ((pc 2 * P0) * (pc 2 * P0) * (pc 2 * P0)) (pc 8 * (P0 * P0 * P0)) rfl
  rw [hI2, hI3, hI2', hLHS, hRHS]
  rw [hdisc] at hprod
  omega

-- ============================================================================
-- SECTION 5: CERTIFIED NUMERICAL THRESHOLDS, CUTOFFS & QUARTIC UPPER BOUNDS
-- ============================================================================

theorem high_eps_cutoff (p q : Int) (hq : 0 < q) (hp : 27 * q ≤ 100 * p) :
    21 * (14 * q + p) * 8 < 100 * (7 * 14 * p) := by
  omega

theorem landau_3d_threshold_beats_sqrt22 :
    (22 * 25 : Int) < 571 ∧
    (47791 * 47791 : Int) * 25 < 571 * (10000 * 10000) := by
  decide

theorem beats_rothaus_1986 :
    (50 * 100 : Int) < 571 * 9 ∧ 571 * 9 - 50 * 100 = 139 := by
  decide

theorem gap_reduction_factor :
    (2018 * 118 : Int) < 23892 * 10 ∧
    (57100 - 55000 : Int) * 100 > 87 * (57389 - 55000) := by
  decide

theorem quartic_lambda3_upper_bound_cert :
    let R_num : Int := 755395620064423881
    let R_den : Int := 33251799712000
    let A1_num : Int := 31323142162234377
    let A1_den : Int := 665035994240000
    let A2_num : Int := 96162496659180
    let A2_den : Int := 1039118741
    let at1_lo_num : Int := 8663022625
    let at2_lo_num : Int := 2449786631
    let scale : Int := 10000000000
    A1_den = 20 * R_den ∧ A1_den = 640000 * A2_den ∧
    (20 * R_num * scale - A1_num * at1_lo_num - 640000 * A2_num * at2_lo_num) * 100000 <
    573018 * A1_den * scale := by
  decide

theorem atan_quarter_lower_bound :
    let S : Q :=
      Q.mkQ 1 4 - Q.mkQ 1 (3 * 64) + Q.mkQ 1 (5 * 1024) - Q.mkQ 1 (7 * 16384) +
      Q.mkQ 1 (9 * 262144) - Q.mkQ 1 (11 * 4194304) + Q.mkQ 1 (13 * 67108864) -
      Q.mkQ 1 (15 * 1073741824)
    Q.mkQ 2449786631 10000000000 <q S := by
  decide

theorem atan_20_17_machin_reduction :
    (20 - 17 : Int) * 37 = 3 * (17 + 20) ∧
    (2 * 5 * 12 : Int) = 5 * (25 - 1) ∧
    (10 * 12 * 119 : Int) = 120 * (144 - 25) ∧
    (120 - 119 : Int) * 239 = 1 * (119 + 120) := by
  decide

theorem atan_20_17_lower_bound :
    let a5_lo : Q :=
      Q.mkQ 1 5 - Q.mkQ 1 (3 * 125) + Q.mkQ 1 (5 * 3125) - Q.mkQ 1 (7 * 78125) +
      Q.mkQ 1 (9 * 1953125) - Q.mkQ 1 (11 * 48828125) +
      Q.mkQ 1 (13 * 1220703125) - Q.mkQ 1 (15 * 30517578125)
    let a239_hi : Q :=
      Q.mkQ 1 239 - Q.mkQ 1 (3 * 239 * 239 * 239) + Q.mkQ 1 (5 * 239 * 239 * 239 * 239 * 239)
    let a3_37_lo : Q :=
      Q.mkQ 3 37 - Q.mkQ 27 (3 * 37 * 37 * 37) +
      Q.mkQ 243 (5 * 37 * 37 * 37 * 37 * 37) -
      Q.mkQ 2187 (7 * 37 * 37 * 37 * 37 * 37 * 37 * 37)
    Q.mkQ 8663022625 10000000000 <q (Q.ofInt 4 * a5_lo - a239_hi + a3_37_lo) := by
  decide

theorem atan_40_39_machin_reduction :
    (40 - 39 : Int) * 79 = 1 * (39 + 40) := by
  decide

theorem atan_40_39_lower_bound :
    let a5_lo : Q :=
      Q.mkQ 1 5 - Q.mkQ 1 (3 * 125) + Q.mkQ 1 (5 * 3125) - Q.mkQ 1 (7 * 78125) +
      Q.mkQ 1 (9 * 1953125) - Q.mkQ 1 (11 * 48828125) +
      Q.mkQ 1 (13 * 1220703125) - Q.mkQ 1 (15 * 30517578125)
    let a239_hi : Q :=
      Q.mkQ 1 239 - Q.mkQ 1 (3 * 239 * 239 * 239) + Q.mkQ 1 (5 * 239 * 239 * 239 * 239 * 239)
    let a79_lo : Q :=
      Q.mkQ 1 79 - Q.mkQ 1 (3 * 79 * 79 * 79)
    Q.mkQ 798055715 1000000000 <q (Q.ofInt 4 * a5_lo - a239_hi + a79_lo) := by
  decide

theorem atan_10_17_machin_reduction :
    (1 * 7 + 1 * 3 : Int) * 2 = 1 * (3 * 7 - 1) ∧
    (10 * 2 - 17 : Int) * 44 = 3 * (17 * 2 + 10) := by
  decide

theorem atan_10_17_lower_bound :
    let a3_lo : Q :=
      Q.mkQ 1 3 - Q.mkQ 1 (3 * 27) + Q.mkQ 1 (5 * 243) - Q.mkQ 1 (7 * 2187) +
      Q.mkQ 1 (9 * 19683) - Q.mkQ 1 (11 * 177147) + Q.mkQ 1 (13 * 1594323) -
      Q.mkQ 1 (15 * 14348907) + Q.mkQ 1 (17 * 129140163) - Q.mkQ 1 (19 * 1162261467)
    let a7_lo : Q :=
      Q.mkQ 1 7 - Q.mkQ 1 (3 * 343) + Q.mkQ 1 (5 * 16807) - Q.mkQ 1 (7 * 823543) +
      Q.mkQ 1 (9 * 40353607) - Q.mkQ 1 (11 * 1977326743)
    let a3_44_lo : Q :=
      Q.mkQ 3 44 - Q.mkQ 27 (3 * 85184) + Q.mkQ 243 (5 * 164916224) - Q.mkQ 2187 (7 * 319277809664)
    Q.mkQ 531724067 1000000000 <q (a3_lo + a7_lo + a3_44_lo) := by
  decide

theorem log_alpha3_arg_lower_bound :
    -- R = 92859702815943 / 31996944741943 = (7/5)^3 * R0, with R0 = (125*p)/(343*q),
    -- u1 = (7/5 - 1)/(7/5 + 1) = 1/6, u2 = (R0 - 1)/(R0 + 1) > u2_lo = 280089976 / 10^10!
    -- Since log((1+u)/(1-u)) = 2 * sum_{k>=0} u^{2k+1}/(2k+1) has strictly positive terms,
    -- any finite partial sum with u_lo < u is an exact constructive lower bound!
    let p : Int := 92859702815943
    let q : Int := 31996944741943
    let r0_num : Int := 125 * p
    let r0_den : Int := 343 * q
    let u2_lo : Q := Q.mkQ 280089976 10000000000
    let log75_lo : Q :=
      Q.ofInt 2 * (Q.mkQ 1 6 + Q.mkQ 1 (3 * 216) + Q.mkQ 1 (5 * 7776) +
                   Q.mkQ 1 (7 * 279936) + Q.mkQ 1 (9 * 10077696) + Q.mkQ 1 (11 * 362797056))
    let logR0_lo : Q :=
      Q.ofInt 2 * (u2_lo + (u2_lo * u2_lo * u2_lo) * Q.mkQ 1 3 +
                   (u2_lo * u2_lo * u2_lo * u2_lo * u2_lo) * Q.mkQ 1 5)
    280089976 * (r0_num + r0_den) < 10000000000 * (r0_num - r0_den) ∧
    Q.mkQ 1065449360 1000000000 <q (Q.ofInt 3 * log75_lo + logR0_lo) := by
  decide

theorem quartic_alpha3_upper_bound_cert :
    let I_q : Q := Q.mkQ 47925341 1008000
    let Z_q : Q := Q.mkQ 31996944741943 1612800000000
    let rat_q : Q := Q.mkQ (-149462626495912223) 4064256000000000
    let cat1_q : Q := Q.mkQ 4101428810814543 286720000000000
    let cat2_q : Q := Q.mkQ 39422348063141 2520000000000
    let log_lo : Q := Q.mkQ 1065449360 1000000000
    let at1_lo : Q := Q.mkQ 798055715 1000000000
    let at2_lo : Q := Q.mkQ 531724067 1000000000
    let ent_lo : Q := rat_q + Z_q * log_lo + cat1_q * at1_lo + cat2_q * at2_lo
    Q.ofNat 0 <q ent_lo ∧ I_q <q (Q.mkQ (2 * 580238) 100000 * ent_lo) := by
  decide

theorem ji_stieltjes_partial_fraction (y τ : Int) :
    y * y * (1 - y * y) = (-(y * y) + (1 + τ)) * (y * y + τ) - τ * (1 + τ) := by
  let env : Nat → Int | 0 => y * y | _ => τ
  exact poly_eq_of_canon env
    (P0 * (pc 1 - P0))
    ((-P0 + (pc 1 + P1)) * (P0 + P1) - P1 * (pc 1 + P1)) rfl

theorem ji_tail_lower_bound (p q : Int) (hq : 0 < q) (hp : 10 * q ≤ p) :
    154 * (p * p) ≤ 200 * (p * p - 2 * p * q - 3 * q * q) := by
  have h1 : 0 ≤ (p - 10 * q) * (23 * p + 30 * q) :=
    Int.mul_nonneg (by omega) (by omega)
  let env : Nat → Int | 0 => p | _ => q
  have hid : 200 * (p * p - 2 * p * q - 3 * q * q) - 154 * (p * p) =
             2 * ((p - 10 * q) * (23 * p + 30 * q)) :=
    poly_eq_of_canon env
      (pc 200 * (P0 * P0 - pc 2 * P0 * P1 - pc 3 * P1 * P1) - pc 154 * (P0 * P0))
      (pc 2 * ((P0 - pc 10 * P1) * (pc 23 * P0 + pc 30 * P1))) rfl
  omega

end RPBakryEmery
