/-
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE:
  https://airr.science/papers/ARR-2026-666H3M8P8X9VN8P9/
  Paper: The limiting symmetric field of a thick superconducting slab
  Source: papers/2026/12/66/ARR-2026-666H3M8P8X9VN8P9/src/lean/Field.lean (2026-12-31)
  Constructive pure-Init Lean 4.36.0 port (TEP-BUILDER v2 Sprint 17): replaces Lean.Grind,
  omega, and Classical.choice-dependent Init helpers with an explicit constructive decidable
  linearly ordered commutative ring (COrdRing, satisfied by Z and Q without Classical.choice)
  + verified multivariate polynomial normalizer over Int (0 sorry, 0 warnings,
  0 Classical.choice, 0 Lean.ofReduceBool).
  Covers all 17 public theorems from the original file: algebraic Ginzburg-Landau first-integral,
  curvature, origin, Jacobi Wronskian, comparison residual, and finite-width excess identities;
  ordered-ring sign/extrema/pole/turn/derivative/edge-gap lemmas for the Aftalion-Troy
  monotonicity proof (threshold kappa = 1/sqrt(2)); Taylor majorant; and rational field enclosures.
-/
import Init

namespace LimitingField

/-- Constructive linearly ordered commutative ring (satisfied by Z, Q, R without `Classical.choice`). -/
class COrdRing (R : Type u) extends Add R, Sub R, Mul R, Neg R, LE R, LT R where
  zero : R
  one : R
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_zero : ∀ a : R, a + zero = a
  add_neg : ∀ a : R, a + (-a) = zero
  sub_eq : ∀ a b : R, a - b = a + (-b)
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_one : ∀ a : R, a * one = a
  mul_zero : ∀ a : R, a * zero = zero
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  neg_mul : ∀ a b : R, (-a) * b = -(a * b)
  neg_neg : ∀ a : R, -(-a) = a
  neg_add : ∀ a b : R, -(a + b) = (-a) + (-b)
  mul_nonneg : ∀ {a b : R}, zero ≤ a → zero ≤ b → zero ≤ a * b
  add_nonneg : ∀ {a b : R}, zero ≤ a → zero ≤ b → zero ≤ a + b
  add_pos : ∀ {a b : R}, zero < a → zero < b → zero < a + b
  add_le_add : ∀ {a b c d : R}, a ≤ b → c ≤ d → a + c ≤ b + d
  mul_le_mul_left : ∀ {a b c : R}, zero ≤ c → a ≤ b → c * a ≤ c * b
  le_of_mul_le_mul_left : ∀ {a b c : R}, zero < c → c * a ≤ c * b → a ≤ b
  sq_nonneg : ∀ a : R, zero ≤ a * a
  le_iff_sub_nonneg : ∀ {a b : R}, a ≤ b ↔ zero ≤ b - a
  lt_iff_sub_pos : ∀ {a b : R}, a < b ↔ zero < b - a
  zero_lt_one : zero < one
  le_refl : ∀ a : R, a ≤ a
  le_of_lt : ∀ {a b : R}, a < b → a ≤ b
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_dec : ∀ a b : R, Decidable (a ≤ b)
  lt_dec : ∀ a b : R, Decidable (a < b)
  le_or_gt : ∀ a b : R, a ≤ b ∨ b < a
  lt_irrefl : ∀ a : R, ¬ (a < a)
  not_lt_of_le : ∀ {a b : R}, a ≤ b → ¬ (b < a)

instance : COrdRing Int where
  zero := 0
  one := 1
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  add_zero := Int.add_zero
  add_neg a := by rw [Int.add_comm]; exact Int.add_left_neg a
  sub_eq _ _ := Int.sub_eq_add_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  mul_one := Int.mul_one
  mul_zero := Int.mul_zero
  mul_add := Int.mul_add
  neg_mul := Int.neg_mul
  neg_neg := Int.neg_neg
  neg_add _ _ := Int.neg_add
  mul_nonneg := Int.mul_nonneg
  add_nonneg := Int.add_nonneg
  add_pos := Int.add_pos
  add_le_add := Int.add_le_add
  mul_le_mul_left hc h := Int.mul_le_mul_of_nonneg_left h hc
  le_of_mul_le_mul_left hc h := Int.le_of_mul_le_mul_left h hc
  sq_nonneg a :=
    if h : 0 ≤ a then Int.mul_nonneg h h
    else by
      have h : a < 0 := Int.lt_of_not_ge h
      have hn : 0 ≤ -a := Int.neg_nonneg_of_nonpos (Int.le_of_lt h)
      have hm := Int.mul_nonneg hn hn
      rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hm
  le_iff_sub_nonneg := ⟨Int.sub_nonneg_of_le, Int.le_of_sub_nonneg⟩
  lt_iff_sub_pos := ⟨Int.sub_pos_of_lt, Int.lt_of_sub_pos⟩
  zero_lt_one := by decide
  le_refl := Int.le_refl
  le_of_lt := Int.le_of_lt
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  le_dec a b := inferInstanceAs (Decidable (a ≤ b))
  lt_dec a b := inferInstanceAs (Decidable (a < b))
  le_or_gt a b := if h : a ≤ b then Or.inl h else Or.inr (Int.lt_of_not_ge h)
  lt_irrefl := Int.lt_irrefl
  not_lt_of_le := Int.not_lt_of_ge

section OrderedRing
variable {R : Type} [COrdRing R]

instance : Std.Commutative (α := R) (· + ·) := ⟨COrdRing.add_comm⟩
instance : Std.Associative (α := R) (· + ·) := ⟨COrdRing.add_assoc⟩
instance : Std.Commutative (α := R) (· * ·) := ⟨COrdRing.mul_comm⟩
instance : Std.Associative (α := R) (· * ·) := ⟨COrdRing.mul_assoc⟩

private def sq (x : R) : R := x * x

private def powR (x : R) : Nat → R
  | 0 => COrdRing.one
  | n + 1 => powR x n * x

private def ofNatR : Nat → R
  | 0 => COrdRing.zero
  | n + 1 => ofNatR n + COrdRing.one

private def ofIntR : Int → R
  | Int.ofNat n => ofNatR n
  | Int.negSucc n => -(ofNatR (n + 1))

private theorem r_zero_add (a : R) : COrdRing.zero + a = a := by
  rw [COrdRing.add_comm, COrdRing.add_zero]
private theorem r_one_mul (a : R) : COrdRing.one * a = a := by
  rw [COrdRing.mul_comm, COrdRing.mul_one]
private theorem r_zero_mul (a : R) : COrdRing.zero * a = COrdRing.zero := by
  rw [COrdRing.mul_comm, COrdRing.mul_zero]
private theorem r_add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [COrdRing.mul_comm, COrdRing.mul_add, COrdRing.mul_comm c a, COrdRing.mul_comm c b]
private theorem r_mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [COrdRing.mul_comm, COrdRing.neg_mul, COrdRing.mul_comm]
private theorem r_neg_zero : -(COrdRing.zero : R) = COrdRing.zero := by
  have h := COrdRing.add_neg (COrdRing.zero : R); rwa [r_zero_add] at h
private theorem r_mul_le_mul_right {a b c : R} (hc : COrdRing.zero ≤ c) (h : a ≤ b) :
    a * c ≤ b * c := by
  rw [COrdRing.mul_comm a c, COrdRing.mul_comm b c]
  exact COrdRing.mul_le_mul_left hc h
private theorem r_ofIntR_zero : (ofIntR 0 : R) = COrdRing.zero := rfl
private theorem r_ofIntR_one : (ofIntR 1 : R) = COrdRing.one := r_zero_add COrdRing.one
private theorem r_two_pos : COrdRing.zero < (ofIntR 2 : R) := by
  show COrdRing.zero < (COrdRing.zero + COrdRing.one) + COrdRing.one
  rw [r_zero_add]
  exact COrdRing.add_pos COrdRing.zero_lt_one COrdRing.zero_lt_one
private theorem r_ofNatR_nn (n : Nat) : COrdRing.zero ≤ (ofNatR n : R) := by
  induction n with
  | zero => exact COrdRing.le_refl _
  | succ _ ih => exact COrdRing.add_nonneg ih (COrdRing.le_of_lt COrdRing.zero_lt_one)

private theorem ofNatR_add (m n : Nat) : ofNatR (m + n) = (ofNatR m : R) + ofNatR n := by
  induction n with
  | zero => simp only [Nat.add_zero, ofNatR, COrdRing.add_zero]
  | succ k ih =>
    change (ofNatR (m + k) : R) + COrdRing.one = ofNatR m + (ofNatR k + COrdRing.one)
    rw [ih, COrdRing.add_assoc]

private theorem ofNatR_mul (m n : Nat) : ofNatR (m * n) = (ofNatR m : R) * ofNatR n := by
  induction n with
  | zero => simp only [Nat.mul_zero, ofNatR, COrdRing.mul_zero]
  | succ k ih => simp only [Nat.mul_succ, ofNatR_add, ofNatR, ih, COrdRing.mul_add, COrdRing.mul_one]

private theorem ofIntR_neg (k : Int) : (ofIntR (-k) : R) = -(ofIntR k) := by
  cases k with
  | ofNat n => cases n with | zero => exact r_neg_zero.symm | succ _ => rfl
  | negSucc _ => exact (COrdRing.neg_neg _).symm

private theorem ofIntR_add_nat_neg (m n : Nat) :
    (ofIntR (Int.subNatNat m n) : R) = ofNatR m + -(ofNatR n) := by
  unfold Int.subNatNat
  cases h : n - m with
  | zero =>
    have hnm : n ≤ m := Nat.le_of_sub_eq_zero h
    have hm : m = (m - n) + n := (Nat.sub_add_cancel hnm).symm
    show (ofNatR (m - n) : R) = ofNatR m + -(ofNatR n)
    have hm' : (ofNatR m : R) = ofNatR (m - n) + ofNatR n := by
      calc (ofNatR m : R) = ofNatR ((m - n) + n) := congrArg ofNatR hm
        _ = ofNatR (m - n) + ofNatR n := ofNatR_add (m - n) n
    rw [hm', COrdRing.add_assoc, COrdRing.add_neg, COrdRing.add_zero]
  | succ k =>
    have hk : n = m + (k + 1) := by
      have h2 : m ≤ n := Nat.le_of_lt (Nat.lt_of_sub_eq_succ h)
      have := Nat.sub_add_cancel h2
      rw [h] at this; rw [← this, Nat.add_comm]
    show -(ofNatR (k + 1) : R) = ofNatR m + -(ofNatR n)
    have hn' : (ofNatR n : R) = ofNatR m + ofNatR (k + 1) := by
      calc (ofNatR n : R) = ofNatR (m + (k + 1)) := congrArg ofNatR hk
        _ = ofNatR m + ofNatR (k + 1) := ofNatR_add m (k + 1)
    rw [hn', COrdRing.neg_add,
        (COrdRing.add_assoc (ofNatR m : R) (-(ofNatR m)) (-(ofNatR (k + 1)))).symm,
        COrdRing.add_neg, r_zero_add]

private theorem ofIntR_add (a b : Int) : (ofIntR (a + b) : R) = ofIntR a + ofIntR b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatR_add m n
    | negSucc n => exact ofIntR_add_nat_neg m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      show (ofIntR (Int.subNatNat n (m + 1)) : R) = -(ofNatR (m + 1)) + ofNatR n
      rw [ofIntR_add_nat_neg n (m + 1), COrdRing.add_comm]
    | negSucc n =>
      show -(ofNatR (m + n + 2) : R) = -(ofNatR (m + 1)) + -(ofNatR (n + 1))
      rw [show m + n + 2 = (m + 1) + (n + 1) by
            calc m + n + 2 = (m + n + 1) + 1 := rfl
              _ = (m + 1 + n) + 1 := by rw [Nat.add_right_comm m n 1]
              _ = (m + 1) + (n + 1) := Nat.add_assoc (m + 1) n 1,
          ofNatR_add, COrdRing.neg_add]

private theorem ofIntR_mul (a b : Int) : (ofIntR (a * b) : R) = ofIntR a * ofIntR b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatR_mul m n
    | negSucc n =>
      show (ofIntR (-(Int.ofNat (m * (n + 1)))) : R) = ofNatR m * -(ofNatR (n + 1))
      rw [ofIntR_neg, r_mul_neg]; exact congrArg Neg.neg (ofNatR_mul m (n + 1))
  | negSucc m =>
    cases b with
    | ofNat n =>
      show (ofIntR (-(Int.ofNat ((m + 1) * n))) : R) = -(ofNatR (m + 1)) * ofNatR n
      rw [ofIntR_neg, COrdRing.neg_mul]; exact congrArg Neg.neg (ofNatR_mul (m + 1) n)
    | negSucc n =>
      show (ofNatR ((m + 1) * (n + 1)) : R) = -(ofNatR (m + 1)) * -(ofNatR (n + 1))
      rw [COrdRing.neg_mul, r_mul_neg, COrdRing.neg_neg, ofNatR_mul]

private theorem ofNatR_int_eq (n : Nat) : @ofNatR Int _ n = (n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change @ofNatR Int _ k + 1 = ((k + 1 : Nat) : Int)
    rw [ih]; rfl

private theorem ofIntR_int_eq (z : Int) : @ofIntR Int _ z = z := by
  cases z with
  | ofNat n => exact ofNatR_int_eq n
  | negSucc n =>
    change -(@ofNatR Int _ (n + 1)) = Int.negSucc n
    rw [ofNatR_int_eq]; rfl

/-! ## Constructive multivariate polynomial normalizer over `Int` (0 `Classical.choice`) -/

private abbrev Mon := List Nat
private abbrev Poly := List (Int × Mon)

private def monEval (env : List R) : Mon → R
  | [] => COrdRing.one
  | i :: is => env.getD i COrdRing.zero * monEval env is

private def monLe : Mon → Mon → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else monLe as bs

private def monEq : Mon → Mon → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a = b) && monEq as bs
  | _, _ => false

private def monIns (i : Nat) : Mon → Mon
  | [] => [i]
  | j :: js => if i ≤ j then i :: j :: js else j :: monIns i js

private def monMul : Mon → Mon → Mon
  | [], ms => ms
  | i :: is, ms => monIns i (monMul is ms)

private def pInsert (c : Int) (m : Mon) : Poly → Poly
  | [] => if decide (c = 0) then [] else [(c, m)]
  | (c', m') :: rest =>
    if monEq m m' then
      let s := c + c'
      if decide (s = 0) then rest else (s, m') :: rest
    else if monLe m m' then
      if decide (c = 0) then (c', m') :: rest else (c, m) :: (c', m') :: rest
    else
      (c', m') :: pInsert c m rest

private def pAdd : Poly → Poly → Poly
  | [], q => q
  | (c, m) :: rest, q => pInsert c m (pAdd rest q)

private def pNeg : Poly → Poly
  | [] => []
  | (c, m) :: rest => (-c, m) :: pNeg rest

private def pScale (c : Int) (m : Mon) : Poly → Poly
  | [] => []
  | (c', m') :: rest => pInsert (c * c') (monMul m m') (pScale c m rest)

private def pMul : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: rest, q => pAdd (pScale c m q) (pMul rest q)

private def pEval (env : List R) : Poly → R
  | [] => COrdRing.zero
  | (c, m) :: rest => ofIntR c * monEval env m + pEval env rest

private theorem monEq_sound {m1 m2 : Mon} (h : monEq m1 m2 = true) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil => cases m2 with | nil => rfl | cons _ _ => contradiction
  | cons a as ih =>
    cases m2 with
    | nil => contradiction
    | cons b bs =>
      unfold monEq at h
      cases h1 : decide (a = b) with
      | false => rw [h1] at h; contradiction
      | true => rw [h1, Bool.true_and] at h; rw [of_decide_eq_true h1, ih h]

private theorem monEval_ins (env : List R) (i : Nat) (ms : Mon) :
    monEval env (monIns i ms) = env.getD i COrdRing.zero * monEval env ms := by
  induction ms with
  | nil => simp only [monIns, monEval]
  | cons j js ih => unfold monIns; split <;> simp only [monEval, ih]; ac_rfl

private theorem monEval_mul (env : List R) (m1 m2 : Mon) :
    monEval env (monMul m1 m2) = monEval env m1 * monEval env m2 := by
  induction m1 with
  | nil => simp only [monMul, monEval, r_one_mul]
  | cons i is ih => simp only [monMul, monEval_ins, ih, monEval, COrdRing.mul_assoc]

private theorem pEval_insert (env : List R) (c : Int) (m : Mon) (p : Poly) :
    pEval env (pInsert c m p) = ofIntR c * monEval env m + pEval env p := by
  induction p with
  | nil =>
    unfold pInsert
    split
    · rename_i h; have hc : c = 0 := of_decide_eq_true h; subst hc
      show COrdRing.zero = COrdRing.zero * monEval env m + COrdRing.zero
      rw [r_zero_mul, COrdRing.add_zero]
    · simp only [pEval, COrdRing.add_zero]
  | cons hd rest ih =>
    rcases hd with ⟨c', m'⟩
    unfold pInsert
    split
    · rename_i heq
      have hm : m = m' := monEq_sound heq; subst hm; dsimp only []
      split
      · rename_i hs
        have hz : c + c' = 0 := of_decide_eq_true hs
        simp only [pEval]
        have hsum : (ofIntR c : R) * monEval env m + ofIntR c' * monEval env m = COrdRing.zero := by
          rw [← r_add_mul, ← ofIntR_add, hz]
          show COrdRing.zero * monEval env m = COrdRing.zero; exact r_zero_mul _
        rw [← COrdRing.add_assoc, hsum, r_zero_add]
      · simp only [pEval, ofIntR_add, r_add_mul, COrdRing.add_assoc]
    · split
      · split
        · rename_i hc0; have hc : c = 0 := of_decide_eq_true hc0; subst hc
          show ofIntR c' * monEval env m' + pEval env rest =
               COrdRing.zero * monEval env m + (ofIntR c' * monEval env m' + pEval env rest)
          rw [r_zero_mul, r_zero_add]
        · simp only [pEval]
      · simp only [pEval, ih]; ac_rfl

private theorem pEval_add (env : List R) (p q : Poly) :
    pEval env (pAdd p q) = pEval env p + pEval env q := by
  induction p with
  | nil => simp only [pAdd, pEval, r_zero_add]
  | cons hd rest ih => rcases hd with ⟨c, m⟩; simp only [pAdd, pEval_insert, ih, pEval, COrdRing.add_assoc]

private theorem pEval_neg (env : List R) (p : Poly) :
    pEval env (pNeg p) = -(pEval env p) := by
  induction p with
  | nil => simp only [pNeg, pEval, r_neg_zero]
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩; simp only [pNeg, pEval, ofIntR_neg, COrdRing.neg_mul, ih, COrdRing.neg_add]

private theorem pEval_scale (env : List R) (c : Int) (m : Mon) (p : Poly) :
    pEval env (pScale c m p) = (ofIntR c * monEval env m) * pEval env p := by
  induction p with
  | nil => simp only [pScale, pEval, COrdRing.mul_zero]
  | cons hd rest ih =>
    rcases hd with ⟨c', m'⟩
    simp only [pScale, pEval_insert, ih, pEval, ofIntR_mul, monEval_mul, COrdRing.mul_add]
    congr 1; ac_rfl

private theorem pEval_mul (env : List R) (p q : Poly) :
    pEval env (pMul p q) = pEval env p * pEval env q := by
  induction p with
  | nil => simp only [pMul, pEval, r_zero_mul]
  | cons hd rest ih => rcases hd with ⟨c, m⟩; simp only [pMul, pEval_add, pEval_scale, ih, pEval, r_add_mul]

private inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

private def PExpr.eval (env : List R) : PExpr → R
  | const c => ofIntR c
  | var i => env.getD i COrdRing.zero
  | add a b => a.eval env + b.eval env
  | sub a b => a.eval env - b.eval env
  | neg a => -(a.eval env)
  | mul a b => a.eval env * b.eval env

private def PExpr.norm : PExpr → Poly
  | const c => pInsert c [] []
  | var i => [(1, [i])]
  | add a b => pAdd a.norm b.norm
  | sub a b => pAdd a.norm (pNeg b.norm)
  | neg a => pNeg a.norm
  | mul a b => pMul a.norm b.norm

private theorem pEval_norm (env : List R) (e : PExpr) : pEval env e.norm = e.eval env := by
  induction e with
  | const c => simp only [PExpr.norm, pEval_insert, pEval, monEval, COrdRing.mul_one, COrdRing.add_zero, PExpr.eval]
  | var i => simp only [PExpr.norm, pEval, ofIntR, ofNatR, r_zero_add, r_one_mul, monEval, COrdRing.mul_one, COrdRing.add_zero, PExpr.eval]
  | add a b iha ihb => simp only [PExpr.norm, pEval_add, iha, ihb, PExpr.eval]
  | sub a b iha ihb => simp only [PExpr.norm, pEval_add, pEval_neg, iha, ihb, PExpr.eval, COrdRing.sub_eq]
  | neg a iha => simp only [PExpr.norm, pEval_neg, iha, PExpr.eval]
  | mul a b iha ihb => simp only [PExpr.norm, pEval_mul, iha, ihb, PExpr.eval]

private def pEq (p q : Poly) : Bool :=
  match p, q with
  | [], [] => true
  | (c1, m1) :: ps, (c2, m2) :: qs => decide (c1 = c2) && monEq m1 m2 && pEq ps qs
  | _, _ => false

private theorem pEq_sound {p q : Poly} (h : pEq p q = true) : p = q := by
  induction p generalizing q with
  | nil => cases q with | nil => rfl | cons _ _ => contradiction
  | cons hd ps ih =>
    rcases hd with ⟨c1, m1⟩
    cases q with
    | nil => contradiction
    | cons hd2 qs =>
      rcases hd2 with ⟨c2, m2⟩
      unfold pEq at h
      cases h1 : decide (c1 = c2) with
      | false => rw [h1] at h; contradiction
      | true =>
        rw [h1, Bool.true_and] at h
        cases h2 : monEq m1 m2 with
        | false => rw [h2] at h; contradiction
        | true => rw [h2, Bool.true_and] at h; rw [of_decide_eq_true h1, monEq_sound h2, ih h]

private theorem poly_eq_of_norm (env : List R) {e1 e2 : PExpr}
    (h : pEq e1.norm e2.norm = true) : e1.eval env = e2.eval env := by
  rw [← pEval_norm env e1, ← pEval_norm env e2, pEq_sound h]

private def p0 := PExpr.var 0
private def p1 := PExpr.var 1
private def p2 := PExpr.var 2
private def p3 := PExpr.var 3
private def p4 := PExpr.var 4
private def p5 := PExpr.var 5
private def p6 := PExpr.var 6
private def p7 := PExpr.var 7
private def p8 := PExpr.var 8
private def psq (e : PExpr) := PExpr.mul e e
private def pc (k : Int) := PExpr.const k

private def ppow (e : PExpr) : Nat → PExpr
  | 0 => pc 1
  | n + 1 => PExpr.mul (ppow e n) e

private theorem le_of_sub_eq_nonneg {a b d : R} (h : b - a = d) (hd : COrdRing.zero ≤ d) : a ≤ b :=
  (COrdRing.le_iff_sub_nonneg).mpr (by rwa [h])

private theorem le_add_of_nonneg {a b : R} (hb : COrdRing.zero ≤ b) : a ≤ a + b := by
  have h := COrdRing.add_le_add (COrdRing.le_refl a) hb
  rwa [COrdRing.add_zero] at h

private theorem sub_le_of_le_add {a b c : R} (h : a ≤ b + c) : a - b ≤ c := by
  apply (COrdRing.le_iff_sub_nonneg).mpr
  have heq : c - (a - b) = (b + c) - a :=
    poly_eq_of_norm [a, b, c] (e1 := PExpr.sub p2 (PExpr.sub p0 p1))
      (e2 := PExpr.sub (PExpr.add p1 p2) p0) (by decide)
  rw [heq]; exact (COrdRing.le_iff_sub_nonneg).mp h

instance leDecR (a b : R) : Decidable (a ≤ b) := COrdRing.le_dec a b
instance ltDecR (a b : R) : Decidable (a < b) := COrdRing.lt_dec a b

private theorem ofNatR_nonneg (n : Nat) : COrdRing.zero ≤ (ofNatR n : R) := by
  induction n with
  | zero => exact COrdRing.le_refl _
  | succ _ ih => exact COrdRing.add_nonneg ih (COrdRing.le_of_lt COrdRing.zero_lt_one)

private theorem ofNatR_one : (ofNatR 1 : R) = COrdRing.one := r_zero_add COrdRing.one

private theorem ofIntR_int_simp (z : Int) : (@ofIntR Int _ z) = z := ofIntR_int_eq z

private theorem poly_eq_int (env : List Int) {e1 e2 : PExpr}
    (h : pEq e1.norm e2.norm = true) :
    (PExpr.eval env e1 : Int) = PExpr.eval env e2 :=
  poly_eq_of_norm env h


private theorem r_neg_sub (a b : R) : -(a - b) = b - a :=
  poly_eq_of_norm [a, b] (e1 := PExpr.neg (PExpr.sub p0 p1)) (e2 := PExpr.sub p1 p0) (by decide)

private theorem r_zero_sub (a : R) : COrdRing.zero - a = -a :=
  poly_eq_of_norm [a] (e1 := PExpr.sub (pc 0) p0) (e2 := PExpr.neg p0) (by decide)

private theorem r_sub_nonneg_of_le {a b : R} (h : a ≤ b) : COrdRing.zero ≤ b - a :=
  (COrdRing.le_iff_sub_nonneg).mp h

private theorem r_le_of_sub_nonneg {a b : R} (h : COrdRing.zero ≤ b - a) : a ≤ b :=
  (COrdRing.le_iff_sub_nonneg).mpr h

private theorem r_sub_pos_of_lt {a b : R} (h : a < b) : COrdRing.zero < b - a :=
  (COrdRing.lt_iff_sub_pos).mp h

private theorem r_lt_of_sub_pos {a b : R} (h : COrdRing.zero < b - a) : a < b :=
  (COrdRing.lt_iff_sub_pos).mpr h

private theorem r_nonneg_of_neg_nonpos {a : R} (h : a ≤ COrdRing.zero) : COrdRing.zero ≤ -a := by
  have := r_sub_nonneg_of_le h
  rwa [r_zero_sub] at this

private theorem r_mul_pos {a b : R} (ha : COrdRing.zero < a) (hb : COrdRing.zero < b) :
    COrdRing.zero < a * b := by
  have h1 : COrdRing.zero ≤ a * b := COrdRing.mul_nonneg (COrdRing.le_of_lt ha) (COrdRing.le_of_lt hb)
  rcases COrdRing.le_or_gt (a * b) COrdRing.zero with hle | hgt
  · exfalso
    have hz : a * b = COrdRing.zero := COrdRing.le_antisymm hle h1
    have hble : b ≤ COrdRing.zero :=
      COrdRing.le_of_mul_le_mul_left ha (by rw [hz, COrdRing.mul_zero]; exact COrdRing.le_refl _)
    exact COrdRing.not_lt_of_le hble hb
  · exact hgt

private theorem r_lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  apply r_lt_of_sub_pos
  have h1' := r_sub_pos_of_lt h1
  have h2' := r_sub_nonneg_of_le h2
  have heq : c - a = (b - a) + (c - b) :=
    poly_eq_of_norm [a, b, c] (e1 := PExpr.sub p2 p0)
      (e2 := PExpr.add (PExpr.sub p1 p0) (PExpr.sub p2 p1)) (by decide)
  rw [heq]
  exact r_lt_of_lt_of_le_aux h1' h2'
where
  r_lt_of_lt_of_le_aux {x y : R} (hx : COrdRing.zero < x) (hy : COrdRing.zero ≤ y) :
      COrdRing.zero < x + y := by
    rcases COrdRing.le_or_gt y COrdRing.zero with hle | hgt
    · rwa [COrdRing.le_antisymm hle hy, COrdRing.add_zero]
    · exact COrdRing.add_pos hx hgt

private theorem r_lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  apply r_lt_of_sub_pos
  have h1' := r_sub_nonneg_of_le h1
  have h2' := r_sub_pos_of_lt h2
  have heq : c - a = (c - b) + (b - a) :=
    poly_eq_of_norm [a, b, c] (e1 := PExpr.sub p2 p0)
      (e2 := PExpr.add (PExpr.sub p2 p1) (PExpr.sub p1 p0)) (by decide)
  rw [heq]
  rcases COrdRing.le_or_gt (b - a) COrdRing.zero with hle | hgt
  · rwa [COrdRing.le_antisymm hle h1', COrdRing.add_zero]
  · exact COrdRing.add_pos h2' hgt

private theorem r_lt_of_pos_add_nonneg {x y : R} (hx : COrdRing.zero < x) (hy : COrdRing.zero ≤ y) :
    COrdRing.zero < x + y := by
  rcases COrdRing.le_or_gt y COrdRing.zero with hle | hgt
  · rwa [COrdRing.le_antisymm hle hy, COrdRing.add_zero]
  · exact COrdRing.add_pos hx hgt

/-! ## Identities (over every constructive linearly ordered commutative ring `R`) -/

/-- Derivative of k² times twice the first integral, with the ODE substituted. -/
theorem conservation (k f g q h : R) :
    ofNatR 4 * g * (k * k * f * (f * f + q * q - ofNatR 1)) +
      ofNatR 4 * k * k * h * (q * f * f) +
      k * k * (ofNatR 4 * f * g - ofNatR 4 * f * f * f * g -
        ofNatR 4 * f * g * q * q - ofNatR 4 * f * f * q * h) = COrdRing.zero := by
  have hres := poly_eq_of_norm [k, f, g, q, h]
    (e1 := PExpr.add
      (PExpr.add
        (PExpr.mul (PExpr.mul (pc 4) p2)
          (PExpr.mul (PExpr.mul (psq p0) p1) (PExpr.sub (PExpr.add (psq p1) (psq p3)) (pc 1))))
        (PExpr.mul (PExpr.mul (PExpr.mul (pc 4) (psq p0)) p4) (PExpr.mul p3 (psq p1))))
      (PExpr.mul (psq p0)
        (PExpr.sub
          (PExpr.sub
            (PExpr.sub (PExpr.mul (PExpr.mul (pc 4) p1) p2)
              (PExpr.mul (PExpr.mul (PExpr.mul (pc 4) p1) (psq p1)) p2))
            (PExpr.mul (PExpr.mul (PExpr.mul (pc 4) p1) p2) (psq p3)))
          (PExpr.mul (PExpr.mul (PExpr.mul (pc 4) (psq p1)) p3) p4))))
    (e2 := pc 0) (by decide)
  change _ = ofNatR 0
  simpa only [PExpr.eval, psq, pc, p0, p1, p2, p3, p4, ofIntR, ofNatR_one, List.getD_cons_zero, List.getD_cons_succ, COrdRing.mul_assoc] using hres

/-- After taking a derivative in x of the numerator of q r',
    collect the terms independent of r'. -/
theorem curvature (k f q h r v : R) :
    k * (ofNatR 2 * q * h * (r * r - ofNatR 1) + ofNatR 2 * q * q * r * v +
        ofNatR 2 * k * r * q * f * f) - q * f * f * r - h * v - h * v =
      (ofNatR 2 * k * q * q * r - ofNatR 2 * h) * v +
        q * (ofNatR 2 * k * h * (r * r - ofNatR 1) + (ofNatR 2 * k * k - ofNatR 1) * r * f * f) := by
  have hres := poly_eq_of_norm [k, f, q, h, r, v]
    (e1 := PExpr.sub
      (PExpr.sub
        (PExpr.sub
          (PExpr.mul p0
            (PExpr.add
              (PExpr.add
                (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p2) p3) (PExpr.sub (psq p4) (pc 1)))
                (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (psq p2)) p4) p5))
              (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p4) p2) (psq p1))))
          (PExpr.mul (PExpr.mul p2 (psq p1)) p4))
        (PExpr.mul p3 p5))
      (PExpr.mul p3 p5))
    (e2 := PExpr.add
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) (psq p2)) p4) (PExpr.mul (pc 2) p3)) p5)
      (PExpr.mul p2
        (PExpr.add
          (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p3) (PExpr.sub (psq p4) (pc 1)))
          (PExpr.mul (PExpr.mul (PExpr.sub (PExpr.mul (pc 2) (psq p0)) (pc 1)) p4) (psq p1)))))
    (by decide)
  simpa only [PExpr.eval, psq, pc, p0, p1, p2, p3, p4, p5, ofIntR, List.getD_cons_zero, List.getD_cons_succ, COrdRing.mul_assoc] using hres

/-- With t = 1-b and alpha*r = k*t, the origin test gives the
    second, linear-in-t boundary of the field enclosure. -/
theorem origin (k a r t : R) (hr : a * r = k * t) :
    a * (ofNatR 2 * k * a * (r * r - ofNatR 1) +
        (ofNatR 2 * k * k - ofNatR 1) * r * (ofNatR 1 - t)) =
      k * ((ofNatR 2 * k * k - ofNatR 1) * t - (ofNatR 2 * a * a - t * t)) := by
  have heq :
      a * (ofNatR 2 * k * a * (r * r - ofNatR 1) +
          (ofNatR 2 * k * k - ofNatR 1) * r * (ofNatR 1 - t)) =
      ofNatR 2 * k * ((a * r) * (a * r)) +
        (ofNatR 2 * k * k - ofNatR 1) * (a * r) * (ofNatR 1 - t) -
        ofNatR 2 * k * (a * a) := by
    have hres := poly_eq_of_norm [k, a, r, t]
      (e1 := PExpr.mul p1
        (PExpr.add
          (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p1) (PExpr.sub (psq p2) (pc 1)))
          (PExpr.mul (PExpr.mul (PExpr.sub (PExpr.mul (pc 2) (psq p0)) (pc 1)) p2) (PExpr.sub (pc 1) p3))))
      (e2 := PExpr.sub
        (PExpr.add
          (PExpr.mul (PExpr.mul (pc 2) p0) (psq (PExpr.mul p1 p2)))
          (PExpr.mul (PExpr.mul (PExpr.sub (PExpr.mul (pc 2) (psq p0)) (pc 1)) (PExpr.mul p1 p2)) (PExpr.sub (pc 1) p3)))
        (PExpr.mul (PExpr.mul (pc 2) p0) (psq p1)))
      (by decide)
    simpa only [PExpr.eval, psq, pc, p0, p1, p2, p3, ofIntR, List.getD_cons_zero, List.getD_cons_succ, COrdRing.mul_assoc] using hres
  rw [heq, hr]
  have hres2 := poly_eq_of_norm [k, a, t]
    (e1 := PExpr.sub
      (PExpr.add
        (PExpr.mul (PExpr.mul (pc 2) p0) (psq (PExpr.mul p0 p2)))
        (PExpr.mul (PExpr.mul (PExpr.sub (PExpr.mul (pc 2) (psq p0)) (pc 1)) (PExpr.mul p0 p2)) (PExpr.sub (pc 1) p2)))
      (PExpr.mul (PExpr.mul (pc 2) p0) (psq p1)))
    (e2 := PExpr.mul p0
      (PExpr.sub
        (PExpr.mul (PExpr.sub (PExpr.mul (pc 2) (psq p0)) (pc 1)) p2)
        (PExpr.sub (PExpr.mul (pc 2) (psq p1)) (psq p2))))
    (by decide)
  simpa only [PExpr.eval, psq, pc, p0, p1, p2, ofIntR, List.getD_cons_zero, List.getD_cons_succ, COrdRing.mul_assoc] using hres2

/-- Both Wronskians have the same derivative after substitution of
    the Jacobi equations. Here z = -f', h = q'. -/
theorem wronskians (f q z h u v : R) :
    (((ofNatR 3 * f * f + q * q - ofNatR 1) * u + ofNatR 2 * f * q * v) * z -
        u * ((ofNatR 3 * f * f + q * q - ofNatR 1) * z - ofNatR 2 * f * q * h) =
      ofNatR 2 * f * q * (z * v + h * u)) ∧
    ((f * f * v + ofNatR 2 * f * q * u) * h -
        v * (f * f * h - ofNatR 2 * f * q * z) =
      ofNatR 2 * f * q * (z * v + h * u)) := by
  constructor
  · exact poly_eq_of_norm [f, q, z, h, u, v]
      (e1 := PExpr.sub
        (PExpr.mul
          (PExpr.add
            (PExpr.mul (PExpr.sub (PExpr.add (PExpr.mul (PExpr.mul (pc 3) p0) p0) (psq p1)) (pc 1)) p4)
            (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p1) p5))
          p2)
        (PExpr.mul p4
          (PExpr.sub
            (PExpr.mul (PExpr.sub (PExpr.add (PExpr.mul (PExpr.mul (pc 3) p0) p0) (psq p1)) (pc 1)) p2)
            (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p1) p3))))
      (e2 := PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p1)
        (PExpr.add (PExpr.mul p2 p5) (PExpr.mul p3 p4)))
      (by decide)
  · exact poly_eq_of_norm [f, q, z, h, u, v]
      (e1 := PExpr.sub
        (PExpr.mul
          (PExpr.add (PExpr.mul (psq p0) p5) (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p1) p4))
          p3)
        (PExpr.mul p5
          (PExpr.sub (PExpr.mul (psq p0) p3) (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p1) p2))))
      (e2 := PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p1)
        (PExpr.add (PExpr.mul p2 p5) (PExpr.mul p3 p4)))
      (by decide)

/-- Cleared derivative of (f²)'/p = -1/(q h) less the potential
    (k²/z²+1/h²) f². The common multiplier is q² h² z². -/
theorem comparison_residual (k f q h z : R) :
    (h * h + q * q * f * f) * z * z - (k * k * h * h + z * z) * f * f * q * q =
      h * h * (z * z - k * k * f * f * q * q) := by
  have hres := poly_eq_of_norm [k, f, q, h, z]
    (e1 := PExpr.sub
      (PExpr.mul (PExpr.mul (PExpr.add (psq p3) (PExpr.mul (psq p2) (psq p1))) p4) p4)
      (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.add (PExpr.mul (psq p0) (psq p3)) (psq p4)) p1) p1) (psq p2)))
    (e2 := PExpr.mul (psq p3) (PExpr.sub (psq p4) (PExpr.mul (PExpr.mul (psq p0) (psq p1)) (psq p2))))
    (by decide)
  simpa only [PExpr.eval, psq, pc, p0, p1, p2, p3, p4, ofIntR, ofNatR_one, List.getD_cons_zero, List.getD_cons_succ, COrdRing.mul_assoc] using hres

/-- The leading constant of the finite-width excess, with all errors kept. -/
theorem excess_constant (k h a uu Z D I s e1 e2 e3 : R)
    (hh : h = k + e3) (hI : ofNatR 4 * (k * k * k) * I = s)
    (hZ : Z = (ofNatR 2 * (k * h) + e1) * (a * uu))
    (hD : Z = (ofNatR 2 * (k * k * k) * I + e2) * D) :
    (s + ofNatR 2 * e2) * D = (ofNatR 4 * (k * k) + ofNatR 4 * k * e3 + ofNatR 2 * e1) * (a * uu) := by
  have hs : (s + ofNatR 2 * e2) * D = ofNatR 2 * ((ofNatR 2 * (k * k * k) * I + e2) * D) := by
    rw [← hI]
    exact poly_eq_of_norm [k, I, e2, D]
      (e1 := PExpr.mul (PExpr.add (PExpr.mul (PExpr.mul (pc 4) (PExpr.mul (psq p0) p0)) p1) (PExpr.mul (pc 2) p2)) p3)
      (e2 := PExpr.mul (pc 2) (PExpr.mul (PExpr.add (PExpr.mul (PExpr.mul (pc 2) (PExpr.mul (psq p0) p0)) p1) p2) p3))
      (by decide)
  rw [hs, ← hD, hZ, hh]
  exact poly_eq_of_norm [k, e3, e1, a, uu]
    (e1 := PExpr.mul (pc 2)
      (PExpr.mul (PExpr.add (PExpr.mul (pc 2) (PExpr.mul p0 (PExpr.add p0 p1))) p2) (PExpr.mul p3 p4)))
    (e2 := PExpr.mul
      (PExpr.add (PExpr.add (PExpr.mul (pc 4) (psq p0)) (PExpr.mul (PExpr.mul (pc 4) p0) p1)) (PExpr.mul (pc 2) p2))
      (PExpr.mul p3 p4))
    (by decide)

/-! ## Signs & Monotonicity (Aftalion-Troy threshold `kappa = 1/sqrt(2)`) -/

theorem square (x : R) : COrdRing.zero ≤ x * x := COrdRing.sq_nonneg x

theorem cancel_positive {x a : R} (ha : COrdRing.zero < a) (hp : COrdRing.zero < a * x) :
    COrdRing.zero < x := by
  rcases COrdRing.le_or_gt x COrdRing.zero with hx | hx
  · exfalso
    have hle : a * x ≤ a * COrdRing.zero := COrdRing.mul_le_mul_left (COrdRing.le_of_lt ha) hx
    rw [COrdRing.mul_zero] at hle
    exact COrdRing.not_lt_of_le hle hp
  · exact hx

/-- The order of the two extrema must agree with the order of the
    zero of the curvature polynomial. Used with d = (2 k²-1) f²/H. -/
theorem extrema_order (a x y d e : R)
    (ha : COrdRing.zero < a) (hx : COrdRing.zero < x) (hy : COrdRing.zero < y) (hd : e < d)
    (hmax : a * (x * x - ofNatR 1) + d * x ≤ COrdRing.zero)
    (hmin : COrdRing.zero ≤ a * (y * y - ofNatR 1) + e * y) : x < y := by
  rcases COrdRing.le_or_gt y x with h | h
  · exfalso
    have xy : COrdRing.zero < x * y := r_mul_pos hx hy
    have t : COrdRing.zero < (d - e) * (x * y) := r_mul_pos (r_sub_pos_of_lt hd) xy
    have v : COrdRing.zero ≤ a * ((x - y) * (x * y + ofNatR 1)) :=
      COrdRing.mul_nonneg (COrdRing.le_of_lt ha)
        (COrdRing.mul_nonneg (r_sub_nonneg_of_le h)
          (COrdRing.le_of_lt (r_lt_of_pos_add_nonneg xy (COrdRing.le_of_lt (by rw [ofNatR_one]; exact COrdRing.zero_lt_one)))))
    have hpos : COrdRing.zero < y * (a * (x * x - ofNatR 1) + d * x) - x * (a * (y * y - ofNatR 1) + e * y) := by
      have hid :
          y * (a * (x * x - ofNatR 1) + d * x) - x * (a * (y * y - ofNatR 1) + e * y) =
          (d - e) * (x * y) + a * ((x - y) * (x * y + ofNatR 1)) :=
        poly_eq_of_norm [a, x, y, d, e]
          (e1 := PExpr.sub
            (PExpr.mul p2 (PExpr.add (PExpr.mul p0 (PExpr.sub (psq p1) (pc 1))) (PExpr.mul p3 p1)))
            (PExpr.mul p1 (PExpr.add (PExpr.mul p0 (PExpr.sub (psq p2) (pc 1))) (PExpr.mul p4 p2))))
          (e2 := PExpr.add
            (PExpr.mul (PExpr.sub p3 p4) (PExpr.mul p1 p2))
            (PExpr.mul p0 (PExpr.mul (PExpr.sub p1 p2) (PExpr.add (PExpr.mul p1 p2) (pc 1)))))
          (by decide)
      rw [hid]; exact r_lt_of_pos_add_nonneg t v
    have hle1 : y * (a * (x * x - ofNatR 1) + d * x) ≤ COrdRing.zero := by
      have := COrdRing.mul_le_mul_left (COrdRing.le_of_lt hy) hmax
      rwa [COrdRing.mul_zero] at this
    have hnn2 : COrdRing.zero ≤ x * (a * (y * y - ofNatR 1) + e * y) :=
      COrdRing.mul_nonneg (COrdRing.le_of_lt hx) hmin
    have hle : y * (a * (x * x - ofNatR 1) + d * x) - x * (a * (y * y - ofNatR 1) + e * y) ≤ COrdRing.zero := by
      rw [COrdRing.sub_eq]
      exact COrdRing.le_trans (COrdRing.add_le_add hle1 (r_nonpos_of_nonneg_neg hnn2))
        (by rw [COrdRing.add_zero]; exact COrdRing.le_refl _)
    exact COrdRing.not_lt_of_le hle hpos
  · exact h
where
  r_nonpos_of_nonneg_neg {z : R} (hz : COrdRing.zero ≤ z) : -z ≤ COrdRing.zero := by
    apply r_le_of_sub_nonneg; rwa [r_zero_sub, COrdRing.neg_neg]

/-- Compare the oriented pole coefficient A with the value at zero.
    The two inputs u and v represent signed (r⁻²-1), in that order. -/
theorem pole_order (u v q a A L : R)
    (hu : COrdRing.zero < u) (hv : u < v) (ha : COrdRing.zero < a) (hq : a ≤ q)
    (he : A * (q * q) = u) (hl : L * (a * a) = v) : A < L := by
  have hq' : COrdRing.zero < q := r_lt_of_lt_of_le ha hq
  have hv0 : COrdRing.zero < v := r_lt_of_lt_of_le hu (COrdRing.le_of_lt hv)
  have h1 : COrdRing.zero < (a * a) * (v - u) := r_mul_pos (r_mul_pos ha ha) (r_sub_pos_of_lt hv)
  have h2 : COrdRing.zero ≤ v * ((q - a) * (q + a)) :=
    COrdRing.mul_nonneg (COrdRing.le_of_lt hv0)
      (COrdRing.mul_nonneg (r_sub_nonneg_of_le hq) (COrdRing.le_of_lt (COrdRing.add_pos hq' ha)))
  have hid : ((a * a) * (q * q)) * (L - A) = (a * a) * (v - u) + v * ((q - a) * (q + a)) := by
    have hstep : ((a * a) * (q * q)) * (L - A) = (L * (a * a)) * (q * q) - (a * a) * (A * (q * q)) :=
      poly_eq_of_norm [a, q, A, L]
        (e1 := PExpr.mul (PExpr.mul (psq p0) (psq p1)) (PExpr.sub p3 p2))
        (e2 := PExpr.sub (PExpr.mul (PExpr.mul p3 (psq p0)) (psq p1))
          (PExpr.mul (psq p0) (PExpr.mul p2 (psq p1))))
        (by decide)
    rw [hstep, hl, he]
    exact poly_eq_of_norm [a, q, u, v]
      (e1 := PExpr.sub (PExpr.mul p3 (psq p1)) (PExpr.mul (psq p0) p2))
      (e2 := PExpr.add (PExpr.mul (psq p0) (PExpr.sub p3 p2))
        (PExpr.mul p3 (PExpr.mul (PExpr.sub p1 p0) (PExpr.add p1 p0))))
      (by decide)
  have hpos : COrdRing.zero < ((a * a) * (q * q)) * (L - A) := by
    rw [hid]; exact r_lt_of_pos_add_nonneg h1 h2
  exact r_lt_of_sub_pos (cancel_positive (r_mul_pos (r_mul_pos ha ha) (r_mul_pos hq' hq')) hpos)

/-- At the first turn of U the mean-value point of the regular flux B
    has a strictly negative derivative. The ODE evaluated there forces D < 0. -/
theorem turn_forces_sign (x y p B C L A c U J D dB : R)
    (hx : COrdRing.zero < x) (hy : COrdRing.zero < y) (hp : COrdRing.zero < p)
    (hC : COrdRing.zero < C) (hL : COrdRing.zero < L) (hA : A < L)
    (hc : COrdRing.zero < c) (hU : COrdRing.zero < U) (hJ : COrdRing.zero < J)
    (turn : p * (x * B + C * L) = COrdRing.zero) (mvt : B = x * dB)
    (ode : y * y * dB = y * y * (c * U + J * D) + C * (L - A)) : D < COrdRing.zero := by
  rcases COrdRing.le_or_gt COrdRing.zero D with hd | hd
  · exfalso
    have t : COrdRing.zero < C * (L - A) := r_mul_pos hC (r_sub_pos_of_lt hA)
    have g : COrdRing.zero < y * y * (c * U + J * D) :=
      r_mul_pos (r_mul_pos hy hy) (r_lt_of_pos_add_nonneg (r_mul_pos hc hU) (COrdRing.mul_nonneg (COrdRing.le_of_lt hJ) hd))
    have hdB_pos : COrdRing.zero < dB :=
      cancel_positive (r_mul_pos hy hy) (by rw [ode]; exact COrdRing.add_pos g t)
    have hB_pos : COrdRing.zero < B := by rw [mvt]; exact r_mul_pos hx hdB_pos
    have hsum_pos : COrdRing.zero < x * B + C * L := COrdRing.add_pos (r_mul_pos hx hB_pos) (r_mul_pos hC hL)
    have hp_pos : COrdRing.zero < p * (x * B + C * L) := r_mul_pos hp hsum_pos
    rw [turn] at hp_pos
    exact COrdRing.lt_irrefl COrdRing.zero hp_pos
  · exact hd

/-- The derivative in squared amplitude has the sign opposite sigma. -/
theorem derivative_sign (σ r s a q β h h_b x y p B C L A c U J dB : R)
    (hr : COrdRing.zero < r) (hs : COrdRing.zero < s)
    (h1 : COrdRing.zero < σ * (r - ofNatR 1)) (h2 : COrdRing.zero < σ * (s - r))
    (ha : COrdRing.zero < a) (hq : a ≤ q)
    (pole : A * (q * q) = σ * (r * r - ofNatR 1)) (base : L * (a * a) = σ * (s * s - ofNatR 1))
    (hβ : COrdRing.zero < β) (hh : COrdRing.zero < h)
    (hx : COrdRing.zero < x) (hy : COrdRing.zero < y) (hp : COrdRing.zero < p)
    (hC : COrdRing.zero < C) (hc : COrdRing.zero < c) (hU : COrdRing.zero < U)
    (hJ : COrdRing.zero < J)
    (turn : p * (x * B + C * L) = COrdRing.zero) (mvt : B = x * dB)
    (ode : y * y * dB = y * y * (c * U + J * (σ * (h * (ofNatR 2 * β * h_b)))) + C * (L - A)) :
    σ * h_b < COrdRing.zero := by
  have fac1 : COrdRing.zero < (σ * (r - ofNatR 1)) * (r + ofNatR 1) :=
    r_mul_pos h1 (COrdRing.add_pos hr (by rw [ofNatR_one]; exact COrdRing.zero_lt_one))
  have fac2 : COrdRing.zero < (σ * (s - r)) * (s + r) :=
    r_mul_pos h2 (COrdRing.add_pos hs hr)
  have u : COrdRing.zero < σ * (r * r - ofNatR 1) := by
    have heq : (σ * (r - ofNatR 1)) * (r + ofNatR 1) = σ * (r * r - ofNatR 1) :=
      poly_eq_of_norm [σ, r]
        (e1 := PExpr.mul (PExpr.mul p0 (PExpr.sub p1 (pc 1))) (PExpr.add p1 (pc 1)))
        (e2 := PExpr.mul p0 (PExpr.sub (psq p1) (pc 1))) (by decide)
    rwa [heq] at fac1
  have v : σ * (r * r - ofNatR 1) < σ * (s * s - ofNatR 1) := by
    apply r_lt_of_sub_pos
    have heq : σ * (s * s - ofNatR 1) - σ * (r * r - ofNatR 1) = (σ * (s - r)) * (s + r) :=
      poly_eq_of_norm [σ, r, s]
        (e1 := PExpr.sub (PExpr.mul p0 (PExpr.sub (psq p2) (pc 1))) (PExpr.mul p0 (PExpr.sub (psq p1) (pc 1))))
        (e2 := PExpr.mul (PExpr.mul p0 (PExpr.sub p2 p1)) (PExpr.add p2 p1)) (by decide)
    rwa [heq]
  have posL : COrdRing.zero < L := by
    apply cancel_positive (r_mul_pos ha ha)
    rw [COrdRing.mul_comm (a * a) L, base]
    exact r_lt_of_lt_of_le u (COrdRing.le_of_lt v)
  have lt := pole_order _ _ q a A L u v ha hq pole base
  have neg := turn_forces_sign x y p B C L A c U J (σ * (h * (ofNatR 2 * β * h_b))) dB
    hx hy hp hC posL lt hc hU hJ turn mvt ode
  rcases COrdRing.le_or_gt COrdRing.zero (σ * h_b) with bad | ok
  · exfalso
    have hcoeff : COrdRing.zero ≤ ofNatR 2 * h * β :=
      COrdRing.mul_nonneg (COrdRing.mul_nonneg (ofNatR_nonneg 2) (COrdRing.le_of_lt hh)) (COrdRing.le_of_lt hβ)
    have hprod : COrdRing.zero ≤ (ofNatR 2 * h * β) * (σ * h_b) := COrdRing.mul_nonneg hcoeff bad
    have heq : σ * (h * (ofNatR 2 * β * h_b)) = (ofNatR 2 * h * β) * (σ * h_b) :=
      poly_eq_of_norm [σ, h, β, h_b]
        (e1 := PExpr.mul p0 (PExpr.mul p1 (PExpr.mul (PExpr.mul (pc 2) p2) p3)))
        (e2 := PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p1) p2) (PExpr.mul p0 p3)) (by decide)
    rw [heq] at neg
    exact COrdRing.not_lt_of_le hprod neg
  · exact ok

/-- Twice the edge correction is positive if the face potential exceeds one. -/
theorem edge_gap (b q : R) (hb : COrdRing.zero < b) (hq : ofNatR 1 < q) :
    COrdRing.zero < b * b * (ofNatR 2 * q * q - ofNatR 2 + b * b) := by
  have h1 : COrdRing.zero < ofNatR 2 * ((q - ofNatR 1) * (q + ofNatR 1)) :=
    r_mul_pos (r_pos_nat 2 (by decide))
      (r_mul_pos (r_sub_pos_of_lt hq) (COrdRing.add_pos (r_lt_of_le_of_lt (ofNatR_nonneg 1) hq) (by rw [ofNatR_one]; exact COrdRing.zero_lt_one)))
  have heq : ofNatR 2 * q * q - ofNatR 2 + b * b =
      ofNatR 2 * ((q - ofNatR 1) * (q + ofNatR 1)) + b * b :=
    poly_eq_of_norm [b, q]
      (e1 := PExpr.add (PExpr.sub (PExpr.mul (PExpr.mul (pc 2) p1) p1) (pc 2)) (psq p0))
      (e2 := PExpr.add (PExpr.mul (pc 2) (PExpr.mul (PExpr.sub p1 (pc 1)) (PExpr.add p1 (pc 1)))) (psq p0))
      (by decide)
  rw [heq]
  exact r_mul_pos (r_mul_pos hb hb) (r_lt_of_pos_add_nonneg h1 (square b))
where
  r_pos_nat (n : Nat) (hn : 0 < n) : COrdRing.zero < (ofNatR n : R) := by
    induction n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ k ih =>
      cases k with
      | zero => change COrdRing.zero < COrdRing.zero + COrdRing.one; rw [r_zero_add]; exact COrdRing.zero_lt_one
      | succ m => exact COrdRing.add_pos (ih (Nat.succ_pos m)) COrdRing.zero_lt_one

end OrderedRing

/-! ## Taylor Majorant and Exact Rational Field Enclosures (`Nat`, 0 `omega`) -/

/-- All orders of the scalar Taylor majorant. The number of ordered
    triples of degree n, doubled, equals (n+1)(n+2). -/
theorem majorant (M B : Nat) (gap : M * M + 1 ≤ B * B) :
    ∀ n : Nat, (n + 1) * (n + 2) * (M * M * M) + M ≤ (n + 1) * (n + 2) * M * (B * B) := by
  intro n
  have hn : 1 ≤ (n + 1) * (n + 2) :=
    Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos (n + 1))
  have h1 : M ≤ (n + 1) * (n + 2) * M := by
    have := Nat.mul_le_mul_right M hn
    rwa [Nat.one_mul] at this
  have h2 : (n + 1) * (n + 2) * (M * M * M) + M ≤ (n + 1) * (n + 2) * (M * M * M) + (n + 1) * (n + 2) * M :=
    Nat.add_le_add_left h1 _
  have heq : (n + 1) * (n + 2) * (M * M * M) + (n + 1) * (n + 2) * M =
      (n + 1) * (n + 2) * M * (M * M + 1) := by
    rw [Nat.mul_add ((n + 1) * (n + 2) * M), Nat.mul_one]
    congr 1
    rw [Nat.mul_assoc ((n + 1) * (n + 2)) M (M * M), Nat.mul_assoc M M M]
  have h3 : (n + 1) * (n + 2) * M * (M * M + 1) ≤ (n + 1) * (n + 2) * M * (B * B) :=
    Nat.mul_le_mul_left ((n + 1) * (n + 2) * M) gap
  exact Nat.le_trans h2 (by rwa [heq])

theorem grid_majorant :
    ∀ n : Nat, (n + 1) * (n + 2) * (8 * 8 * 8) + 8 ≤ (n + 1) * (n + 2) * 8 * (10 * 10) :=
  majorant 8 10 (by decide)

def between (a h : Nat) : Prop :=
  1250 * h * h < 1250 * a * a + 369 * 10 ^ 30 ∧
  1250 * (a + 1) * (a + 1) + 369 * 10 ^ 30 < 1250 * (h + 2) * (h + 2)

theorem half_field : between 279469950283202 610985640675208 := by
  unfold between
  decide

theorem unit_field : between 687342993747011 876150895139132 := by
  unfold between
  decide

end LimitingField
