/-
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE:
  https://airr.science/papers/ARR-2026-6Z1TSA8QG39P9R9W/
  Paper: The capacity of straight Wilson decimation in four dimensions
  Source: papers/2026/12/6Z/ARR-2026-6Z1TSA8QG39P9R9W/src/lean/Transverse.lean (2026-12-21)
  Constructive pure-Init Lean 4.36.0 port (TEP-BUILDER v2 Sprint 15): replaces Lean.Grind,
  omega, and Classical.choice-dependent Init helpers with an explicit constructive linearly
  ordered commutative ring (COrdRing, satisfied by Z, Q, R) + verified constructive multivariate
  polynomial normalizer over Int + pure Nat/Int arithmetic proofs (0 sorry, 0 warnings,
  0 Classical.choice, 0 Lean.ofReduceBool).
  Algebraic parts of the straight-decimation comparison; ordered coefficient ring and metric
  group laws are explicit arguments.
-/
import Init

namespace Transverse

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

/-! ## Transport metric group and plaquette comparison -/

structure Transport (G R : Type) [COrdRing R] where
  prod : G → G → G
  inv : G → G
  unit : G
  d : G → G → R
  assoc : ∀ a b c, prod (prod a b) c = prod a (prod b c)
  oneL : ∀ x, prod unit x = x
  oneR : ∀ x, prod x unit = x
  cancel : ∀ x, prod (inv x) x = unit
  rev : ∀ a b, inv (prod a b) = prod (inv b) (inv a)
  twice : ∀ a, inv (inv a) = a
  zero : ∀ x, d x x = COrdRing.zero
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  left : ∀ g x y, d (prod g x) (prod g y) = d x y
  right : ∀ g x y, d (prod x g) (prod y g) = d x y

namespace Transport
variable {G : Type} (T : Transport G R)
local infixl:70 " ⋆ " => T.prod

theorem cancelR (a : G) : a ⋆ T.inv a = T.unit := by
  have h := T.cancel (T.inv a)
  rwa [T.twice] at h

/-- Distance between two paths of length two, in the frame at their corner. -/
theorem corner (a b u v : G) :
    T.d (a ⋆ b) (u ⋆ v) = T.d (T.inv a ⋆ u) (b ⋆ T.inv v) := by
  rw [← T.left (T.inv a), ← T.right (T.inv v)]
  rw [← T.assoc (T.inv a) a, T.cancel, T.oneL, ← T.assoc (T.inv a) u,
      T.assoc (T.inv a ⋆ u), T.cancelR, T.oneR, T.sym]

def rad (a b c d : G) : R := T.d (a ⋆ b ⋆ c ⋆ d) T.unit

theorem opposite (a b c d : G) :
    T.rad a b c d = T.d (a ⋆ b) (T.inv d ⋆ T.inv c) := by
  unfold rad
  rw [T.assoc (a ⋆ b), ← T.rev, ← T.right (c ⋆ d) (a ⋆ b) (T.inv (c ⋆ d)), T.cancel]

theorem rotate (a b c d : G) : T.rad a b c d = T.rad b c d a := by
  unfold rad
  rw [T.assoc a b, T.assoc a (b ⋆ c), ← T.left (T.inv a) (a ⋆ (b ⋆ c ⋆ d)),
      ← T.assoc, T.cancel, T.oneL, T.oneR, ← T.right a (b ⋆ c ⋆ d) (T.inv a), T.cancel]

theorem inverse_iso (x y : G) : T.d (T.inv x) (T.inv y) = T.d x y := by
  rw [← T.left x, T.cancelR, ← T.right y T.unit (x ⋆ T.inv y), T.oneL,
      T.assoc, T.cancel, T.oneR, T.sym]

def turn (a b u v : G) : R := T.d (T.inv a ⋆ u) (b ⋆ T.inv v)

theorem diagonal (a b c d u v w z : G) :
    T.rad a b c d - T.rad u v w z ≤ T.turn a b u v + T.turn c d w z := by
  rw [T.opposite, T.opposite, ← T.rev, ← T.rev]
  unfold turn
  rw [← T.corner, ← T.corner, ← T.inverse_iso (c ⋆ d) (w ⋆ z)]
  have h := T.tri (a ⋆ b) (u ⋆ v) (T.inv (c ⋆ d))
  have k := T.tri (u ⋆ v) (T.inv (w ⋆ z)) (T.inv (c ⋆ d))
  rw [T.sym (T.inv (w ⋆ z))] at k
  have hk : T.d (a ⋆ b) (T.inv (c ⋆ d)) ≤
      T.d (u ⋆ v) (T.inv (w ⋆ z)) + (T.d (a ⋆ b) (u ⋆ v) + T.d (T.inv (c ⋆ d)) (T.inv (w ⋆ z))) := by
    have h2 := COrdRing.add_le_add (COrdRing.le_refl (T.d (a ⋆ b) (u ⋆ v))) k
    have h3 := COrdRing.le_trans h h2
    rwa [show T.d (a ⋆ b) (u ⋆ v) + (T.d (u ⋆ v) (T.inv (w ⋆ z)) + T.d (T.inv (c ⋆ d)) (T.inv (w ⋆ z))) =
          T.d (u ⋆ v) (T.inv (w ⋆ z)) + (T.d (a ⋆ b) (u ⋆ v) + T.d (T.inv (c ⋆ d)) (T.inv (w ⋆ z))) by ac_rfl] at h3
  exact sub_le_of_le_add hk

theorem twoSquares {x p q : R} (h : x ≤ p + q) (k : -x ≤ p + q) :
    sq x ≤ ofIntR 2 * (sq p + sq q) := by
  have t := COrdRing.mul_nonneg ((COrdRing.le_iff_sub_nonneg).mp h)
    (by
      have := (COrdRing.le_iff_sub_nonneg).mp k
      have heq : (p + q) - (-x) = p + q + x :=
        poly_eq_of_norm [x, p, q] (e1 := PExpr.sub (PExpr.add p1 p2) (PExpr.neg p0))
          (e2 := PExpr.add (PExpr.add p1 p2) p0) (by decide)
      rwa [heq] at this)
  have s := COrdRing.sq_nonneg (p - q)
  have e : ofIntR 2 * (sq p + sq q) - sq x = (p + q - x) * (p + q + x) + (p - q) * (p - q) := by
    unfold sq
    exact poly_eq_of_norm [x, p, q]
      (e1 := PExpr.sub (PExpr.mul (pc 2) (PExpr.add (psq p1) (psq p2))) (psq p0))
      (e2 := PExpr.add (PExpr.mul (PExpr.sub (PExpr.add p1 p2) p0) (PExpr.add (PExpr.add p1 p2) p0))
                       (psq (PExpr.sub p1 p2)))
      (by decide)
  exact le_of_sub_eq_nonneg e (COrdRing.add_nonneg t s)

theorem diagSquare (a b c d u v w z : G) :
    sq (T.rad a b c d - T.rad u v w z) ≤
      ofIntR 2 * (sq (T.turn a b u v) + sq (T.turn c d w z)) := by
  apply twoSquares (T.diagonal a b c d u v w z)
  have h := T.diagonal u v w z a b c d
  unfold turn at *
  rw [← T.corner, ← T.corner, T.sym (u ⋆ v), T.sym (w ⋆ z), T.corner a b u v, T.corner c d w z] at h
  have hneg : -(T.rad a b c d - T.rad u v w z) = T.rad u v w z - T.rad a b c d :=
    poly_eq_of_norm [T.rad a b c d, T.rad u v w z]
      (e1 := PExpr.neg (PExpr.sub p0 p1)) (e2 := PExpr.sub p1 p0) (by decide)
  rwa [hneg]

theorem fourCorners (a b c d u v w z : G) :
    sq (T.rad a b c d - T.rad u v w z) ≤
      sq (T.turn a b u v) + sq (T.turn c d w z) +
      sq (T.turn b c v w) + sq (T.turn d a z u) := by
  have h := T.diagSquare a b c d u v w z
  have k := T.diagSquare b c d a v w z u
  rw [← T.rotate a, ← T.rotate u] at k
  have hsum := COrdRing.add_le_add h k
  have heL : sq (T.rad a b c d - T.rad u v w z) + sq (T.rad a b c d - T.rad u v w z) =
      ofIntR 2 * sq (T.rad a b c d - T.rad u v w z) :=
    poly_eq_of_norm [sq (T.rad a b c d - T.rad u v w z)]
      (e1 := PExpr.add p0 p0) (e2 := PExpr.mul (pc 2) p0) (by decide)
  have heR : ofIntR 2 * (sq (T.turn a b u v) + sq (T.turn c d w z)) +
             ofIntR 2 * (sq (T.turn b c v w) + sq (T.turn d a z u)) =
      ofIntR 2 * (sq (T.turn a b u v) + sq (T.turn c d w z) +
                  sq (T.turn b c v w) + sq (T.turn d a z u)) :=
    poly_eq_of_norm [sq (T.turn a b u v), sq (T.turn c d w z), sq (T.turn b c v w), sq (T.turn d a z u)]
      (e1 := PExpr.add (PExpr.mul (pc 2) (PExpr.add p0 p1)) (PExpr.mul (pc 2) (PExpr.add p2 p3)))
      (e2 := PExpr.mul (pc 2) (PExpr.add (PExpr.add (PExpr.add p0 p1) p2) p3)) (by decide)
  rw [heL, heR] at hsum
  exact COrdRing.le_of_mul_le_mul_left r_two_pos hsum

def path (p : List (G × G × G)) (side : G × G × G → G) : G :=
  match p with
  | [] => T.unit
  | q :: qs => T.prod (side q) (path qs side)

def last (left : G) (p : List (G × G × G)) : G :=
  match p with
  | [] => left
  | q :: qs => last q.2.2 qs

def cost (left : G) (p : List (G × G × G)) : R :=
  match p with
  | [] => COrdRing.zero
  | (a, b, r) :: qs => T.d (T.prod a r) (T.prod left b) + cost r qs

theorem strip (l : G) (p : List (G × G × G)) :
    T.d (T.path p Prod.fst ⋆ last l p) (l ⋆ T.path p (fun q => q.2.1)) ≤ T.cost l p := by
  induction p generalizing l with
  | nil => simp only [path, last, cost, T.oneL, T.oneR, T.zero]; exact COrdRing.le_refl _
  | cons q qs ih =>
    obtain ⟨a, b, r⟩ := q
    simp only [path, last, cost]
    let B := T.path qs (fun q => q.2.1)
    have h := T.tri (a ⋆ T.path qs Prod.fst ⋆ last r qs) (a ⋆ r ⋆ B) (l ⋆ (b ⋆ B))
    rw [← T.assoc l, T.right, T.assoc a, T.assoc a, T.left] at h
    rw [← T.assoc l, T.assoc a]
    have h2 := COrdRing.add_le_add (COrdRing.le_refl (T.d (a ⋆ r) (l ⋆ b))) (ih r)
    rw [COrdRing.add_comm (T.d (a ⋆ r) (l ⋆ b)) (T.d (T.path qs Prod.fst ⋆ last r qs) (r ⋆ B))] at h2
    exact COrdRing.le_trans h h2

end Transport

variable {ι : Type}
def total (p : List ι) (f : ι → R) : R :=
  match p with
  | [] => COrdRing.zero
  | i :: q => f i + total q f

theorem sumOrder {p : List ι} {f g : ι → R} (h : ∀ i, f i ≤ g i) :
    total p f ≤ total p g := by
  induction p with
  | nil => exact COrdRing.le_refl _
  | cons i _ ih => exact COrdRing.add_le_add (h i) ih

theorem sumPos {p : List ι} {f : ι → R} (h : ∀ i, COrdRing.zero ≤ f i) :
    COrdRing.zero ≤ total p f := by
  induction p with
  | nil => exact COrdRing.le_refl _
  | cons i _ ih => exact COrdRing.add_nonneg (h i) ih

theorem sumScale (p : List ι) (f : ι → R) (c : R) :
    total p (fun i => c * f i) = c * total p f := by
  induction p with
  | nil => simp only [total, COrdRing.mul_zero]
  | cons i _ ih => simp only [total, ih, COrdRing.mul_add]

theorem crossTerms (p : List ι) (x y : ι → R) (a b : R) :
    total p (fun i => sq (x i * b - y i * a)) =
      total p (fun i => sq (x i)) * sq b + total p (fun i => sq (y i)) * sq a -
        ofIntR 2 * a * b * total p (fun i => x i * y i) := by
  induction p with
  | nil =>
    simp only [total]
    exact poly_eq_of_norm [a, b] (e1 := pc 0)
      (e2 := PExpr.sub (PExpr.add (PExpr.mul (pc 0) (psq p1)) (PExpr.mul (pc 0) (psq p0)))
                       (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p1) (pc 0))) (by decide)
  | cons i _ ih =>
    simp only [total, ih]
    unfold sq
    exact poly_eq_of_norm [a, b, x i, y i, total _ (fun i => x i * x i), total _ (fun i => y i * y i), total _ (fun i => x i * y i)]
      (e1 := PExpr.add (psq (PExpr.sub (PExpr.mul p2 p1) (PExpr.mul p3 p0)))
                       (PExpr.sub (PExpr.add (PExpr.mul p4 (psq p1)) (PExpr.mul p5 (psq p0)))
                                  (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p1) p6)))
      (e2 := PExpr.sub (PExpr.add (PExpr.mul (PExpr.add (psq p2) p4) (psq p1))
                                  (PExpr.mul (PExpr.add (psq p3) p5) (psq p0)))
                       (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p1) (PExpr.add (PExpr.mul p2 p3) p6)))
      (by decide)

theorem finiteCS (p : List ι) (x y : ι → R) :
    sq (total p (fun i => x i * y i)) ≤
      total p (fun i => sq (x i)) * total p (fun i => sq (y i)) := by
  induction p with
  | nil => simp only [total, sq, COrdRing.mul_zero]; exact COrdRing.le_refl _
  | cons i q ih =>
    have h := sumPos (p := q) (f := fun j => sq (x j * y i - y j * x i))
      (fun _ => COrdRing.sq_nonneg _)
    rw [crossTerms] at h
    simp only [total]
    have e : (sq (x i) + total q (fun j => sq (x j))) * (sq (y i) + total q (fun j => sq (y j))) -
        sq (x i * y i + total q (fun j => x j * y j)) =
        (total q (fun j => sq (x j)) * total q (fun j => sq (y j)) - sq (total q (fun j => x j * y j))) +
        (total q (fun j => sq (x j)) * sq (y i) + total q (fun j => sq (y j)) * sq (x i) -
          ofIntR 2 * x i * y i * total q (fun j => x j * y j)) := by
      unfold sq
      exact poly_eq_of_norm [x i, y i, total q (fun j => x j * x j), total q (fun j => y j * y j), total q (fun j => x j * y j)]
        (e1 := PExpr.sub (PExpr.mul (PExpr.add (psq p0) p2) (PExpr.add (psq p1) p3))
                         (psq (PExpr.add (PExpr.mul p0 p1) p4)))
        (e2 := PExpr.add (PExpr.sub (PExpr.mul p2 p3) (psq p4))
                         (PExpr.sub (PExpr.add (PExpr.mul p2 (psq p1)) (PExpr.mul p3 (psq p0)))
                                    (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p1) p4)))
        (by decide)
    exact le_of_sub_eq_nonneg e (COrdRing.add_nonneg ((COrdRing.le_iff_sub_nonneg).mp ih) h)

theorem pointTrace (edges vertices : List ι) (flow grad values : ι → R)
    (n mean P : R) (hn : COrdRing.zero ≤ n)
    (test : total edges (fun e => flow e * grad e) = mean)
    (variance : total vertices (fun i => sq (values i)) - n * sq mean ≤
       P * total edges (fun e => sq (grad e))) :
    total vertices (fun i => sq (values i)) ≤
      (n * total edges (fun e => sq (flow e)) + P) * total edges (fun e => sq (grad e)) := by
  have h := finiteCS edges flow grad
  rw [test] at h
  have k := COrdRing.mul_le_mul_left hn h
  have hd : (n * total edges (fun e => sq (flow e)) + P) * total edges (fun e => sq (grad e)) -
      total vertices (fun i => sq (values i)) =
      (P * total edges (fun e => sq (grad e)) - (total vertices (fun i => sq (values i)) - n * sq mean)) +
      (n * (total edges (fun e => sq (flow e)) * total edges (fun e => sq (grad e))) - n * sq mean) :=
    poly_eq_of_norm [n, mean, P, total edges (fun e => sq (flow e)), total edges (fun e => sq (grad e)), total vertices (fun i => sq (values i))]
      (e1 := PExpr.sub (PExpr.mul (PExpr.add (PExpr.mul p0 p3) p2) p4) p5)
      (e2 := PExpr.add (PExpr.sub (PExpr.mul p2 p4) (PExpr.sub p5 (PExpr.mul p0 (psq p1))))
                       (PExpr.sub (PExpr.mul p0 (PExpr.mul p3 p4)) (PExpr.mul p0 (psq p1))))
      (by decide)
  exact le_of_sub_eq_nonneg hd (COrdRing.add_nonneg ((COrdRing.le_iff_sub_nonneg).mp variance) ((COrdRing.le_iff_sub_nonneg).mp k))

abbrev Pair (S : Type) := S × S
def spread (a b : Pair R) : R :=
  sq (a.1 - b.1) + sq (a.1 - b.2) + sq (a.2 - b.1) + sq (a.2 - b.2)
def mass (a : Pair R) : R := sq a.1 + sq a.2
def gap (a : Pair R) : R := sq (a.1 - a.2)
def both (a : Pair R) : R := a.1 + a.2
def stars (a b c d : Pair R) : R :=
  spread a b + spread a c + spread a d + spread b c + spread b d + spread c d

theorem starIdentity (a b c d : Pair R) :
    ofIntR 8 * (mass a + mass b + mass c + mass d) =
      stars a b c d + gap a + gap b + gap c + gap d + sq (both a + both b + both c + both d) := by
  unfold stars spread gap mass both sq
  exact poly_eq_of_norm [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]
    (e1 := PExpr.mul (pc 8) (PExpr.add (PExpr.add (PExpr.add (PExpr.add (psq p0) (psq p1)) (PExpr.add (psq p2) (psq p3)))
                                                  (PExpr.add (psq p4) (psq p5))) (PExpr.add (psq p6) (psq p7))))
    (e2 :=
      let sp (u v : PExpr) (w z : PExpr) :=
        PExpr.add (PExpr.add (PExpr.add (psq (PExpr.sub u w)) (psq (PExpr.sub u z)))
                             (psq (PExpr.sub v w))) (psq (PExpr.sub v z))
      let st := PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add
                  (sp p0 p1 p2 p3) (sp p0 p1 p4 p5)) (sp p0 p1 p6 p7))
                  (sp p2 p3 p4 p5)) (sp p2 p3 p6 p7)) (sp p4 p5 p6 p7)
      let gp := PExpr.add (PExpr.add (PExpr.add (PExpr.add st (psq (PExpr.sub p0 p1)))
                  (psq (PExpr.sub p2 p3))) (psq (PExpr.sub p4 p5))) (psq (PExpr.sub p6 p7))
      PExpr.add gp (psq (PExpr.add (PExpr.add (PExpr.add (PExpr.add p0 p1) (PExpr.add p2 p3))
                                              (PExpr.add p4 p5)) (PExpr.add p6 p7))))
    (by decide)

theorem starBound (a b c d : Pair R) :
    stars a b c d ≤ ofIntR 8 * (mass a + mass b + mass c + mass d) := by
  rw [starIdentity]
  simp only [COrdRing.add_assoc]
  exact le_add_of_nonneg (COrdRing.add_nonneg (COrdRing.sq_nonneg _)
    (COrdRing.add_nonneg (COrdRing.sq_nonneg _)
      (COrdRing.add_nonneg (COrdRing.sq_nonneg _)
        (COrdRing.add_nonneg (COrdRing.sq_nonneg _) (COrdRing.sq_nonneg _)))))

theorem spatialBound (a b c : Pair R) :
    spread a b + spread a c + spread b c ≤ ofIntR 6 * (mass a + mass b + mass c) := by
  have he : ofIntR 6 * (mass a + mass b + mass c) =
      spread a b + spread a c + spread b c +
        (gap a + gap b + gap c + sq (both a + both b + both c)) := by
    unfold spread gap mass both sq
    exact poly_eq_of_norm [a.1, a.2, b.1, b.2, c.1, c.2]
      (e1 := PExpr.mul (pc 6) (PExpr.add (PExpr.add (PExpr.add (psq p0) (psq p1)) (PExpr.add (psq p2) (psq p3))) (PExpr.add (psq p4) (psq p5))))
      (e2 := PExpr.add
        (PExpr.add (PExpr.add
          (PExpr.add (PExpr.add (PExpr.add (psq (PExpr.sub p0 p2)) (psq (PExpr.sub p0 p3))) (psq (PExpr.sub p1 p2))) (psq (PExpr.sub p1 p3)))
          (PExpr.add (PExpr.add (PExpr.add (psq (PExpr.sub p0 p4)) (psq (PExpr.sub p0 p5))) (psq (PExpr.sub p1 p4))) (psq (PExpr.sub p1 p5))))
          (PExpr.add (PExpr.add (PExpr.add (psq (PExpr.sub p2 p4)) (psq (PExpr.sub p2 p5))) (psq (PExpr.sub p3 p4))) (psq (PExpr.sub p3 p5))))
        (PExpr.add (PExpr.add (PExpr.add (psq (PExpr.sub p0 p1)) (psq (PExpr.sub p2 p3))) (psq (PExpr.sub p4 p5)))
          (psq (PExpr.add (PExpr.add (PExpr.add p0 p1) (PExpr.add p2 p3)) (PExpr.add p4 p5)))))
      (by decide)
  rw [he]
  exact le_add_of_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg
    (COrdRing.sq_nonneg _) (COrdRing.sq_nonneg _)) (COrdRing.sq_nonneg _)) (COrdRing.sq_nonneg _))

theorem splitPair (a b : Pair R) :
    spread a b = sq (both a - both b) + gap a + gap b := by
  unfold spread both gap sq
  exact poly_eq_of_norm [a.1, a.2, b.1, b.2]
    (e1 := PExpr.add (PExpr.add (PExpr.add (psq (PExpr.sub p0 p2)) (psq (PExpr.sub p0 p3))) (psq (PExpr.sub p1 p2))) (psq (PExpr.sub p1 p3)))
    (e2 := PExpr.add (PExpr.add (psq (PExpr.sub (PExpr.add p0 p1) (PExpr.add p2 p3))) (psq (PExpr.sub p0 p1))) (psq (PExpr.sub p2 p3)))
    (by decide)

structure Quad (S : Type) where
  a : S
  b : S
  c : S
  d : S

def quadratic (w : Quad R) (u v : R) (q : Quad R) : R :=
  w.a * sq (q.a - q.b) + w.b * sq (q.a - q.c) + w.c * sq (q.a - q.d) +
  w.d * sq (q.b - q.c) + u * sq (q.b - q.d) + v * sq (q.c - q.d)

def graphStar (w : Quad R) (u v : R) (q : Quad (Pair R)) : R :=
  w.a * spread q.a q.b + w.b * spread q.a q.c + w.c * spread q.a q.d +
  w.d * spread q.b q.c + u * spread q.b q.d + v * spread q.c q.d

def size (q : Quad (Pair R)) : R := mass q.a + mass q.b + mass q.c + mass q.d

def Rayleigh (w : Quad R) (u v L : R) : Prop :=
  ∀ x : Quad R, quadratic w u v x ≤ L * (sq x.a + sq x.b + sq x.c + sq x.d)

theorem weightedStar (w : Quad R) (u v L : R) (h : Rayleigh w u v L)
    (q : Quad (Pair R)) : graphStar w u v q ≤ ofIntR 2 * L * size q := by
  let x : Quad R := ⟨both q.a, both q.b, both q.c, both q.d⟩
  have clean_sub0 : ∀ z : R, z - COrdRing.zero = z := fun z => by
    rw [COrdRing.sub_eq, r_neg_zero, COrdRing.add_zero]
  have clean_sub_self : ∀ z : R, z - z = COrdRing.zero := fun z => by
    rw [COrdRing.sub_eq, COrdRing.add_neg]
  have clean_neg1 : ∀ z : R, z * ((COrdRing.zero - COrdRing.one) * (COrdRing.zero - COrdRing.one)) = z := fun z => by
    rw [show COrdRing.zero = ofIntR 0 from r_ofIntR_zero.symm, show COrdRing.one = ofIntR 1 from r_ofIntR_one.symm]
    exact poly_eq_of_norm [z] (e1 := PExpr.mul p0 (psq (PExpr.sub (pc 0) (pc 1)))) (e2 := p0) (by decide)
  have clean_pos1 : ∀ z : R, z * ((COrdRing.one - COrdRing.zero) * (COrdRing.one - COrdRing.zero)) = z := fun z => by
    rw [clean_sub0, COrdRing.mul_one, COrdRing.mul_one]
  have clean_00 : ∀ z : R, z * ((COrdRing.zero - COrdRing.zero) * (COrdRing.zero - COrdRing.zero)) = COrdRing.zero := fun z => by
    rw [clean_sub_self, COrdRing.mul_zero, COrdRing.mul_zero]
  have qa : w.a + w.b + w.c ≤ L := by
    have := h ⟨COrdRing.one, COrdRing.zero, COrdRing.zero, COrdRing.zero⟩
    unfold quadratic sq at this; dsimp at this
    simp only [clean_pos1, clean_00, COrdRing.add_zero, COrdRing.mul_one, COrdRing.mul_zero] at this
    exact this
  have qb : w.a + w.d + u ≤ L := by
    have := h ⟨COrdRing.zero, COrdRing.one, COrdRing.zero, COrdRing.zero⟩
    unfold quadratic sq at this; dsimp at this
    simp only [clean_pos1, clean_neg1, clean_00, COrdRing.add_zero, r_zero_add, COrdRing.mul_zero, COrdRing.mul_one] at this
    exact this
  have qc : w.b + w.d + v ≤ L := by
    have := h ⟨COrdRing.zero, COrdRing.zero, COrdRing.one, COrdRing.zero⟩
    unfold quadratic sq at this; dsimp at this
    simp only [clean_pos1, clean_neg1, clean_00, COrdRing.add_zero, r_zero_add, COrdRing.mul_zero, COrdRing.mul_one] at this
    exact this
  have qd : w.c + u + v ≤ L := by
    have := h ⟨COrdRing.zero, COrdRing.zero, COrdRing.zero, COrdRing.one⟩
    unfold quadratic sq at this; dsimp at this
    simp only [clean_neg1, clean_00, COrdRing.add_zero, r_zero_add, COrdRing.mul_zero, COrdRing.mul_one] at this
    exact this
  have A := r_mul_le_mul_right (COrdRing.sq_nonneg (q.a.1 - q.a.2)) qa
  have B := r_mul_le_mul_right (COrdRing.sq_nonneg (q.b.1 - q.b.2)) qb
  have C := r_mul_le_mul_right (COrdRing.sq_nonneg (q.c.1 - q.c.2)) qc
  have D := r_mul_le_mul_right (COrdRing.sq_nonneg (q.d.1 - q.d.2)) qd
  have E := h x
  have hi : graphStar w u v q = quadratic w u v x +
      (w.a + w.b + w.c) * gap q.a + (w.a + w.d + u) * gap q.b +
      (w.b + w.d + v) * gap q.c + (w.c + u + v) * gap q.d := by
    simp only [graphStar, quadratic, x, splitPair, COrdRing.mul_add, r_add_mul]; ac_rfl
  have hj : ofIntR 2 * L * size q = L * (sq x.a + sq x.b + sq x.c + sq x.d) +
      L * gap q.a + L * gap q.b + L * gap q.c + L * gap q.d := by
    simp only [x, size, gap, mass, both, sq]
    exact poly_eq_of_norm [L, q.a.1, q.a.2, q.b.1, q.b.2, q.c.1, q.c.2, q.d.1, q.d.2]
      (e1 := PExpr.mul (PExpr.mul (pc 2) p0)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.add (psq p1) (psq p2)) (PExpr.add (psq p3) (psq p4)))
                              (PExpr.add (psq p5) (psq p6))) (PExpr.add (psq p7) (psq p8))))
      (e2 := PExpr.add (PExpr.add (PExpr.add (PExpr.add
        (PExpr.mul p0 (PExpr.add (PExpr.add (PExpr.add (psq (PExpr.add p1 p2)) (psq (PExpr.add p3 p4)))
                                            (psq (PExpr.add p5 p6))) (psq (PExpr.add p7 p8))))
        (PExpr.mul p0 (psq (PExpr.sub p1 p2)))) (PExpr.mul p0 (psq (PExpr.sub p3 p4))))
        (PExpr.mul p0 (psq (PExpr.sub p5 p6)))) (PExpr.mul p0 (psq (PExpr.sub p7 p8))))
      (by decide)
  rw [hi, hj]
  exact COrdRing.add_le_add (COrdRing.add_le_add (COrdRing.add_le_add (COrdRing.add_le_add E A) B) C) D

namespace Transport
variable {G : Type} (T : Transport G R)

def face (p : Quad G) : R := T.rad p.a p.b p.c p.d
def cornerSum (p q : Quad G) : R :=
  sq (T.turn p.a p.b q.a q.b) + sq (T.turn p.c p.d q.c q.d) +
  sq (T.turn p.b p.c q.b q.c) + sq (T.turn p.d p.a q.d q.a)

theorem assembly {κ : Type} (faces : List ι) (coords : List κ)
    (p q : ι → Quad G) (wt : ι → R) (hw : ∀ i, COrdRing.zero ≤ wt i)
    (w : Quad R) (u v L : R) (h : Rayleigh w u v L)
    (s : κ → Quad (Pair R)) (linkCost : R)
    (corners : total faces (fun i => wt i * T.cornerSum (p i) (q i)) =
       total coords (fun j => graphStar w u v (s j)))
    (ends : total coords (fun j => size (s j)) = ofIntR 2 * linkCost) :
    total faces (fun i => wt i * sq (T.face (p i) - T.face (q i))) ≤ ofIntR 4 * L * linkCost := by
  have first : total faces (fun i => wt i * sq (T.face (p i) - T.face (q i))) ≤
      total faces (fun i => wt i * T.cornerSum (p i) (q i)) :=
    sumOrder (fun i => COrdRing.mul_le_mul_left (hw i) (T.fourCorners _ _ _ _ _ _ _ _))
  have last : total coords (fun j => graphStar w u v (s j)) ≤
      total coords (fun j => (ofIntR 2 * L) * size (s j)) :=
    sumOrder (fun j => weightedStar w u v L h (s j))
  rw [sumScale, ends] at last
  rw [corners] at first
  have h4 : ofIntR 4 * L * linkCost = ofIntR 2 * L * (ofIntR 2 * linkCost) :=
    poly_eq_of_norm [L, linkCost] (e1 := PExpr.mul (PExpr.mul (pc 4) p0) p1)
      (e2 := PExpr.mul (PExpr.mul (pc 2) p0) (PExpr.mul (pc 2) p1)) (by decide)
  rw [h4]; exact COrdRing.le_trans first last

def cumulative (a : G) : List G → List G
  | [] => []
  | x :: xs => T.prod a x :: cumulative (T.prod a x) xs

def increments (a : G) : List G → List G
  | [] => []
  | y :: ys => T.prod (T.inv a) y :: increments y ys

theorem undo (a : G) (l : List G) : T.increments a (T.cumulative a l) = l := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => rw [cumulative, increments, ih, ← T.assoc, T.cancel, T.oneL]

theorem redo (a : G) (l : List G) : T.cumulative a (T.increments a l) = l := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => rw [increments, cumulative, ← T.assoc, T.cancelR, T.oneL, ih]

end Transport

theorem reflectionTest (aa ab ba bb : R) (h : aa < ab) (k : bb < ba) :
    aa - ab - ba + bb < COrdRing.zero := by
  apply (COrdRing.lt_iff_sub_pos).mpr
  have heq : COrdRing.zero - (aa - ab - ba + bb) = (ab - aa) + (ba - bb) :=
    poly_eq_of_norm [aa, ab, ba, bb]
      (e1 := PExpr.sub (pc 0) (PExpr.add (PExpr.sub (PExpr.sub p0 p1) p2) p3))
      (e2 := PExpr.add (PExpr.sub p1 p0) (PExpr.sub p2 p3)) (by decide)
  rw [heq]
  exact COrdRing.add_pos ((COrdRing.lt_iff_sub_pos).mp h) ((COrdRing.lt_iff_sub_pos).mp k)

namespace Charges

def bill (cost : Nat → R) : Nat → R
  | 0 => COrdRing.zero
  | k + 1 => ofIntR 4 * bill cost k + cost k

theorem geometric (k : Nat) (cost : Nat → R) (A D : R) (hd : COrdRing.zero ≤ D)
    (step : ∀ j, j < k → cost j ≤ A * powR (ofIntR 4) j + D * powR (ofIntR 16) j) :
    ofIntR 12 * bill cost k ≤
      ofIntR 3 * ofNatR k * A * powR (ofIntR 4) k + D * powR (ofIntR 16) k := by
  induction k with
  | zero =>
    simp only [bill, ofNatR, powR, COrdRing.mul_zero, r_zero_mul, COrdRing.mul_one, r_zero_add]
    exact hd
  | succ k ih =>
    have h := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    have s := step k (Nat.lt_succ_self k)
    simp only [bill, ofNatR, powR, ← r_ofIntR_one]
    have id : ofIntR 3 * (ofNatR k + ofIntR 1) * A * (powR (ofIntR 4) k * ofIntR 4) +
        D * (powR (ofIntR 16) k * ofIntR 16) =
        ofIntR 4 * (ofIntR 3 * ofNatR k * A * powR (ofIntR 4) k + D * powR (ofIntR 16) k) +
        ofIntR 12 * (A * powR (ofIntR 4) k + D * powR (ofIntR 16) k) :=
      poly_eq_of_norm [ofNatR k, A, D, powR (ofIntR 4) k, powR (ofIntR 16) k]
        (e1 := PExpr.add (PExpr.mul (PExpr.mul (PExpr.mul (pc 3) (PExpr.add p0 (pc 1))) p1) (PExpr.mul p3 (pc 4)))
                         (PExpr.mul p2 (PExpr.mul p4 (pc 16))))
        (e2 := PExpr.add (PExpr.mul (pc 4) (PExpr.add (PExpr.mul (PExpr.mul (PExpr.mul (pc 3) p0) p1) p3) (PExpr.mul p2 p4)))
                         (PExpr.mul (pc 12) (PExpr.add (PExpr.mul p1 p3) (PExpr.mul p2 p4))))
        (by decide)
    have lhs_id : ofIntR 12 * (ofIntR 4 * bill cost k + cost k) =
        ofIntR 4 * (ofIntR 12 * bill cost k) + ofIntR 12 * cost k :=
      poly_eq_of_norm [bill cost k, cost k]
        (e1 := PExpr.mul (pc 12) (PExpr.add (PExpr.mul (pc 4) p0) p1))
        (e2 := PExpr.add (PExpr.mul (pc 4) (PExpr.mul (pc 12) p0)) (PExpr.mul (pc 12) p1))
        (by decide)
    rw [id, lhs_id]
    have h4nn : COrdRing.zero ≤ (ofIntR 4 : R) := r_ofNatR_nn 4
    have h12nn : COrdRing.zero ≤ (ofIntR 12 : R) := r_ofNatR_nn 12
    exact COrdRing.add_le_add (COrdRing.mul_le_mul_left h4nn h) (COrdRing.mul_le_mul_left h12nn s)

end Charges

end OrderedRing

/-! ## Return recurrence, geometry, and exact arithmetic certificates -/

namespace Return

theorem telescoper (n k : Int) :
    n ^ 4 - (10 * n ^ 2 - 10 * n + 3) * (n - k) ^ 2 + 9 * (n - k) ^ 2 * (n - k - 1) ^ 2 =
      2 * (2 * k + 1) * (n - k) ^ 2 * (3 * (k + 1) - 4 * n) - k ^ 3 * (3 * k - 4 * n) := by
  have h := poly_eq_of_norm (R := Int) [n, k]
    (e1 := PExpr.add (PExpr.sub (ppow p0 4)
             (PExpr.mul (PExpr.add (PExpr.sub (PExpr.mul (pc 10) (ppow p0 2)) (PExpr.mul (pc 10) p0)) (pc 3))
                        (ppow (PExpr.sub p0 p1) 2)))
             (PExpr.mul (PExpr.mul (pc 9) (ppow (PExpr.sub p0 p1) 2)) (ppow (PExpr.sub (PExpr.sub p0 p1) (pc 1)) 2)))
    (e2 := PExpr.sub (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (PExpr.add (PExpr.mul (pc 2) p1) (pc 1)))
                                           (ppow (PExpr.sub p0 p1) 2))
                                (PExpr.sub (PExpr.mul (pc 3) (PExpr.add p1 (pc 1))) (PExpr.mul (pc 4) p0)))
                     (PExpr.mul (ppow p1 3) (PExpr.sub (PExpr.mul (pc 3) p1) (PExpr.mul (pc 4) p0))))
    (by decide)
  simpa only [PExpr.eval, ppow, p0, p1, pc, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ofIntR_int_eq, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc] using h

def num (n a : Int) : Int := (11520 * n + 5040) * (n + a) + 1719
def res (n a : Int) : Int :=
  36 * (n + 1) ^ 3 * (n + 2) ^ 3 * (n + 1 + a) * (n + 2 + a) * (num n a - 5120 * (n + a)) -
  2 * (2 * n + 1) * (10 * (n + 1) ^ 2 - 10 * (n + 1) + 3) * (n + 2) ^ 3 * (n + a) * (n + 2 + a) * num (n + 1) a +
  (2 * n + 3) * (2 * n + 1) * (n + 1) * (n + 1) ^ 3 * (n + a) * (n + 1 + a) * num (n + 2) a

private def pNum (en ea : PExpr) : PExpr :=
  PExpr.add (PExpr.mul (PExpr.add (PExpr.mul (pc 11520) en) (pc 5040)) (PExpr.add en ea)) (pc 1719)

private def pRes (a : Int) : PExpr :=
  let ea := pc a
  let n1 := PExpr.add p0 (pc 1)
  let n2 := PExpr.add p0 (pc 2)
  let na := PExpr.add p0 ea
  let n1a := PExpr.add n1 ea
  let n2a := PExpr.add n2 ea
  let t1 := PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 36) (ppow n1 3)) (ppow n2 3)) n1a) n2a)
              (PExpr.sub (pNum p0 ea) (PExpr.mul (pc 5120) na))
  let t2 := PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 2)
              (PExpr.add (PExpr.mul (pc 2) p0) (pc 1)))
              (PExpr.add (PExpr.sub (PExpr.mul (pc 10) (ppow n1 2)) (PExpr.mul (pc 10) n1)) (pc 3)))
              (ppow n2 3)) na) n2a) (pNum n1 ea)
  let t3 := PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul
              (PExpr.add (PExpr.mul (pc 2) p0) (pc 3))
              (PExpr.add (PExpr.mul (pc 2) p0) (pc 1))) n1) (ppow n1 3)) na) n1a) (pNum n2 ea)
  PExpr.add (PExpr.sub t1 t2) t3

theorem below (n : Int) :
    res n 1 = -9 * (n + 1) * (n + 2) *
      (8779 * n ^ 4 + 79146 * n ^ 3 + 230228 * n ^ 2 + 261588 * n + 92715) := by
  have h := poly_eq_of_norm (R := Int) [n]
    (e1 := pRes 1)
    (e2 := PExpr.mul (PExpr.mul (PExpr.mul (pc (-9)) (PExpr.add p0 (pc 1))) (PExpr.add p0 (pc 2)))
             (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (pc 8779) (ppow p0 4))
               (PExpr.mul (pc 79146) (ppow p0 3))) (PExpr.mul (pc 230228) (ppow p0 2)))
               (PExpr.mul (pc 261588) p0)) (pc 92715)))
    (by decide)
  simpa only [res, num, pRes, pNum, PExpr.eval, ppow, p0, pc, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ofIntR_int_eq,
              Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_zero] using h

theorem above (n : Int) :
    res n 0 = 9 * (12613 * n ^ 6 + 111663 * n ^ 5 + 408490 * n ^ 4 + 788726 * n ^ 3 +
      847417 * n ^ 2 + 479293 * n + 110016) := by
  have h := poly_eq_of_norm (R := Int) [n]
    (e1 := pRes 0)
    (e2 := PExpr.mul (pc 9)
             (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add
               (PExpr.mul (pc 12613) (ppow p0 6)) (PExpr.mul (pc 111663) (ppow p0 5)))
               (PExpr.mul (pc 408490) (ppow p0 4))) (PExpr.mul (pc 788726) (ppow p0 3)))
               (PExpr.mul (pc 847417) (ppow p0 2))) (PExpr.mul (pc 479293) p0)) (pc 110016)))
    (by decide)
  simpa only [res, num, pRes, pNum, PExpr.eval, ppow, p0, pc, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ofIntR_int_eq,
              Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_zero] using h

structure State where
  old : Nat
  now : Nat
  central : Nat
  prev : Nat
  curr : Nat
  acc : Nat

def run : Nat → State
  | 0 => ⟨1, 3, 2, 1, 6, 36⟩
  | j + 1 =>
    let t := run j
    let n := j + 2
    let s := ((10 * n * (n - 1) + 3) * t.now - 9 * (n - 1) ^ 2 * t.old) / n ^ 2
    let c := (2 * (2 * n - 1) * t.central) / n
    ⟨t.now, s, c, t.curr, c * s, 36 * (t.acc + t.curr)⟩

def top (n a : Nat) : Nat :=
  let t := run (n - 1)
  let f := fun j => (11520 * j + 5040) * (j + a) + 1719
  8 * ((5120 * (n + a) * t.acc + f n * t.curr) * (n + 1) ^ 3 * (n + 1 + a) -
    (2 * n + 1) * (2 * n - 1) * n * (n + a) * f (n + 1) * t.prev)

def bottom (n a : Nat) : Nat := 3 * 36 ^ n * 5120 * (n + a) * (n + 1) ^ 3 * (n + 1 + a)

theorem at24 : (run 23).prev = 1297804711481467883526891692041200 ∧
    (run 23).curr = 43861095233349763172644603553579100 ∧
    (run 23).acc = 31896832095067411432171336507521632064 := by decide

theorem endpoints : 404369 * bottom 24 1 < 100000 * top 24 1 ∧
    100000 * top 24 0 < 404370 * bottom 24 0 ∧ 0 < top 24 0 := by decide

end Return

namespace Geometry

def Allowed (b r : Int) (axis k : Fin 4) (t : Int) : Prop :=
  if axis = k then r < t ∧ t < b - r else -r ≤ t ∧ t ≤ r

private theorem emod_self_left_lt {b r a z : Int} (hb : 0 < b) (ha0 : 0 ≤ a + r) (ha1 : a + r < b) :
    (b * z + a + r) % b = a + r := by
  have _ := hb
  rw [Int.add_assoc, Int.mul_add_emod_self_left]
  exact Int.emod_eq_of_lt ha0 ha1

theorem oneCoordinate {b r x y u v : Int} {i j k : Fin 4}
    (hr : 0 ≤ r) (hb : 2 * r < b)
    (hu : Allowed b r i k u) (hv : Allowed b r j k v)
    (h : b * x + u = b * y + v) : (i = k ↔ j = k) ∧ u = v := by
  have hbpos : 0 < b := Int.lt_of_le_of_lt (Int.add_nonneg hr hr) (by rwa [← Int.two_mul])
  have bounds_of : ∀ (ax : Fin 4) (t : Int), Allowed b r ax k t → -r ≤ t ∧ t < b - r := by
    intro ax t ht
    unfold Allowed at ht
    split at ht
    · refine ⟨Int.le_trans (Int.neg_nonpos_of_nonneg hr) (Int.le_trans hr (Int.le_of_lt ht.1)), ht.2⟩
    · refine ⟨ht.1, Int.lt_of_le_of_lt ht.2 ?_⟩
      have : r + r < b := by rwa [← Int.two_mul]
      have := Int.sub_lt_sub_right this r
      simpa only [Int.add_sub_cancel] using this
  have hbu := bounds_of i u hu
  have hbv := bounds_of j v hv
  have he : u + r = v + r := by
    have h1 := emod_self_left_lt (z := x) hbpos
      (by have := Int.add_le_add_right hbu.1 r; simpa only [Int.add_left_neg] using this)
      (by have := Int.add_lt_add_right hbu.2 r; simpa only [Int.sub_add_cancel] using this)
    have h2 := emod_self_left_lt (z := y) hbpos
      (by have := Int.add_le_add_right hbv.1 r; simpa only [Int.add_left_neg] using this)
      (by have := Int.add_lt_add_right hbv.2 r; simpa only [Int.sub_add_cancel] using this)
    rw [← h1, h, h2]
  have huv : u = v := Int.add_left_cancel (by rw [Int.add_comm r u, Int.add_comm r v]; exact he)
  subst huv
  refine ⟨?_, rfl⟩
  unfold Allowed at hu hv
  cases hi : decide (i = k) with
  | true =>
    have hik : i = k := of_decide_eq_true hi
    have h1 : r < u ∧ u < b - r := by simp only [hik, ↓reduceIte] at hu; exact hu
    cases hj : decide (j = k) with
    | true => exact ⟨fun _ => of_decide_eq_true hj, fun _ => hik⟩
    | false =>
      have hjk : j ≠ k := of_decide_eq_false hj
      have h2 : -r ≤ u ∧ u ≤ r := by simp only [hjk, ↓reduceIte] at hv; exact hv
      exact False.elim (Int.lt_irrefl u (Int.lt_of_le_of_lt h2.2 h1.1))
  | false =>
    have hik : i ≠ k := of_decide_eq_false hi
    have h1 : -r ≤ u ∧ u ≤ r := by simp only [hik, ↓reduceIte] at hu; exact hu
    cases hj : decide (j = k) with
    | true =>
      have hjk : j = k := of_decide_eq_true hj
      have h2 : r < u ∧ u < b - r := by simp only [hjk, ↓reduceIte] at hv; exact hv
      exact False.elim (Int.lt_irrefl u (Int.lt_of_le_of_lt h1.2 h2.1))
    | false =>
      have hjk : j ≠ k := of_decide_eq_false hj
      exact ⟨fun hh => False.elim (hik hh), fun hh => False.elim (hjk hh)⟩

theorem centralInjective {b r m : Int} {i j : Fin 4} {x y u v w : Fin 4 → Int}
    (hr : 0 ≤ r) (hb : 2 * r < b)
    (hu : ∀ k, Allowed b r i k (u k)) (hv : ∀ k, Allowed b r j k (v k))
    (h : ∀ k, b * x k + u k = b * y k + v k + b * m * w k) :
    i = j ∧ u = v ∧ ∀ k, x k = y k + m * w k := by
  have hbpos : 0 < b := Int.lt_of_le_of_lt (Int.add_nonneg hr hr) (by rwa [← Int.two_mul])
  have hne : b ≠ 0 := Int.ne_of_gt hbpos
  have h' : ∀ k, b * x k + u k = b * (y k + m * w k) + v k := fun k => by
    rw [h k, Int.mul_add, Int.mul_assoc]
    simp only [Int.add_assoc, Int.add_comm]
  have eq := fun k => oneCoordinate hr hb (hu k) (hv k) (h' k)
  refine ⟨((eq i).1.mp rfl).symm, funext (fun k => (eq k).2), ?_⟩
  intro k
  apply Int.eq_of_mul_eq_mul_left hne
  have hk := h' k
  rw [(eq k).2] at hk
  exact Int.add_left_cancel (by rw [Int.add_comm (v k) (b * x k), Int.add_comm (v k) (b * (y k + m * w k))]; exact hk)

inductive Spoke where
  | xp | xm | yp | ym | zp | zm
  deriving DecidableEq

def opposite : Spoke → Spoke
  | .xp => .xm | .xm => .xp | .yp => .ym | .ym => .yp | .zp => .zm | .zm => .zp

def spatial : Spoke → Int × Int × Int
  | .xp => (1, 0, 0) | .xm => (-1, 0, 0) | .yp => (0, 1, 0)
  | .ym => (0, -1, 0) | .zp => (0, 0, 1) | .zm => (0, 0, -1)

def rootDot (a b : Spoke) : Int :=
  let u := spatial a; let v := spatial b
  1 + u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

theorem diamond (a b : Spoke) : rootDot a b = 0 ↔ b = opposite a := by
  cases a <;> cases b <;> decide

end Geometry

theorem triplingBounds :
    (1415 : Nat) ^ 2 > 2 * 1000 ^ 2 ∧ 9 * 746 ^ 2 > 5 * 1000 ^ 2 ∧ 27 * 510 ^ 2 > 7 * 1000 ^ 2 ∧
    2 * 1415 * (3 * (1000 + 746 + 510) + 1000) * 100 < 733 * 3 * 1000 ^ 2 ∧
    9 * 472 ^ 2 > 2 * 1000 ^ 2 ∧ 81 * 352 ^ 2 > 10 * 1000 ^ 2 ∧
    1734 ^ 2 > 3 * 1000 ^ 2 ∧ 733 * (472 * 1000 + 352 * 1367) < 700 * 1000 ^ 2 := by decide

namespace Charges

theorem coefficients :
    3 * 2 * 220 = 110 * 12 ∧ 2 * 2 * 495 = 165 * 12 ∧
    192 * 4 ^ 4 < 40 ^ 3 ∧ 192 * 4 ^ 6 < 30 ^ 4 ∧ 7 ^ 4 < 2 * 6 ^ 4 ∧
    16 * (110 * 300000 + 165 * 1800) < 1800 * 300000 := by decide

end Charges

end Transverse
