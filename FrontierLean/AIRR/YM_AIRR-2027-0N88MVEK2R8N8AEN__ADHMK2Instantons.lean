/-
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE:
  https://airr.science/papers/AIRR-2027-0N88MVEK2R8N8AEN/
  Paper: Peak transitions of charge-two SU(2) instantons
  Source: papers/2027/01/0N/AIRR-2027-0N88MVEK2R8N8AEN/src/lean/{ADHMK2Merged,ADHMThreshold,DensityCore,Proof}.lean (2027-01-01)
  Constructive pure-Init Lean 4.36.0 port (TEP-BUILDER v2 Sprint 20): replaces Init.Rat
  (whose Rat.add/Rat.mul transitively pull Classical.choice in Lean 4.36.0), grind, and omega
  with an explicit constructive decidable linearly ordered commutative ring (COrdRing) +
  verified multivariate polynomial normalizer over Int + exact cleared-denominator integer
  identities & Bernstein positivity certificate on [0, 5/4] (0 sorry, 0 warnings,
  0 Classical.choice, 0 Quot.sound, 0 Lean.ofReduceBool, 0 custom axioms).
  Covers all Parallel/ADHMThreshold (16t), DensityCore (18t, incl. 6 literally zero-axiom
  kernel-reduced polynomial-engine theorems), and orthogonal-pair Gap (6t) theorems = 40 public theorems.
-/
import Init

namespace ADHMK2Instantons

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
private abbrev PPoly := List (Int × Mon)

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

private def pInsert (c : Int) (m : Mon) : PPoly → PPoly
  | [] => if decide (c = 0) then [] else [(c, m)]
  | (c', m') :: rest =>
    if monEq m m' then
      let s := c + c'
      if decide (s = 0) then rest else (s, m') :: rest
    else if monLe m m' then
      if decide (c = 0) then (c', m') :: rest else (c, m) :: (c', m') :: rest
    else
      (c', m') :: pInsert c m rest

private def pAdd : PPoly → PPoly → PPoly
  | [], q => q
  | (c, m) :: rest, q => pInsert c m (pAdd rest q)

private def pNeg : PPoly → PPoly
  | [] => []
  | (c, m) :: rest => (-c, m) :: pNeg rest

private def pScale (c : Int) (m : Mon) : PPoly → PPoly
  | [] => []
  | (c', m') :: rest => pInsert (c * c') (monMul m m') (pScale c m rest)

private def pMul : PPoly → PPoly → PPoly
  | [], _ => []
  | (c, m) :: rest, q => pAdd (pScale c m q) (pMul rest q)

private def pEval (env : List R) : PPoly → R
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

private theorem pEval_insert (env : List R) (c : Int) (m : Mon) (p : PPoly) :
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

private theorem pEval_add (env : List R) (p q : PPoly) :
    pEval env (pAdd p q) = pEval env p + pEval env q := by
  induction p with
  | nil => simp only [pAdd, pEval, r_zero_add]
  | cons hd rest ih => rcases hd with ⟨c, m⟩; simp only [pAdd, pEval_insert, ih, pEval, COrdRing.add_assoc]

private theorem pEval_neg (env : List R) (p : PPoly) :
    pEval env (pNeg p) = -(pEval env p) := by
  induction p with
  | nil => simp only [pNeg, pEval, r_neg_zero]
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩; simp only [pNeg, pEval, ofIntR_neg, COrdRing.neg_mul, ih, COrdRing.neg_add]

private theorem pEval_scale (env : List R) (c : Int) (m : Mon) (p : PPoly) :
    pEval env (pScale c m p) = (ofIntR c * monEval env m) * pEval env p := by
  induction p with
  | nil => simp only [pScale, pEval, COrdRing.mul_zero]
  | cons hd rest ih =>
    rcases hd with ⟨c', m'⟩
    simp only [pScale, pEval_insert, ih, pEval, ofIntR_mul, monEval_mul, COrdRing.mul_add]
    congr 1; ac_rfl

private theorem pEval_mul (env : List R) (p q : PPoly) :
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

private def PExpr.norm : PExpr → PPoly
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

private def pEq (p q : PPoly) : Bool :=
  match p, q with
  | [], [] => true
  | (c1, m1) :: ps, (c2, m2) :: qs => decide (c1 = c2) && monEq m1 m2 && pEq ps qs
  | _, _ => false

private theorem pEq_sound {p q : PPoly} (h : pEq p q = true) : p = q := by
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


private theorem r_sub_self (a : R) : a - a = COrdRing.zero := by
  rw [COrdRing.sub_eq, COrdRing.add_neg]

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

private theorem r_add_pos_nonneg {a b : R} (ha : COrdRing.zero < a) (hb : COrdRing.zero ≤ b) :
    COrdRing.zero < a + b := by
  apply (COrdRing.lt_iff_sub_pos).mpr
  have hsub : (a + b) - COrdRing.zero = a + b :=
    poly_eq_of_norm [a, b] (e1 := PExpr.sub (PExpr.add p0 p1) (pc 0)) (e2 := PExpr.add p0 p1) (by decide)
  rw [hsub]
  rcases COrdRing.le_or_gt b COrdRing.zero with hle | hgt
  · have hb0 : b = COrdRing.zero := COrdRing.le_antisymm hle hb
    rwa [hb0, COrdRing.add_zero]
  · exact COrdRing.add_pos ha hgt

private theorem r_add_nonneg_pos {a b : R} (ha : COrdRing.zero ≤ a) (hb : COrdRing.zero < b) :
    COrdRing.zero < a + b := by
  rw [COrdRing.add_comm]; exact r_add_pos_nonneg hb ha

private theorem r_ofIntR_nat_pos (n : Nat) (hn : 0 < n) : COrdRing.zero < (ofIntR (n : Int) : R) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    change COrdRing.zero < ofNatR m + COrdRing.one
    exact r_add_nonneg_pos (r_ofNatR_nn m) COrdRing.zero_lt_one

private theorem r_ofIntR_nat_nn (n : Nat) : COrdRing.zero ≤ (ofIntR (n : Int) : R) :=
  r_ofNatR_nn n

private theorem r_pow3 (x : R) : powR x 3 = x * x * x := by
  change ((COrdRing.one * x) * x) * x = x * x * x; rw [r_one_mul]

private theorem r_pow4 (x : R) : powR x 4 = x * x * x * x := by
  change (((COrdRing.one * x) * x) * x) * x = x * x * x * x; rw [r_one_mul]

private theorem r_pow_nn {x : R} (hx : COrdRing.zero ≤ x) : ∀ n, COrdRing.zero ≤ powR x n
  | 0 => COrdRing.le_of_lt COrdRing.zero_lt_one
  | n + 1 => COrdRing.mul_nonneg (r_pow_nn hx n) hx

private theorem r_eq_zero_of_mul_eq_zero {a b : R} (ha : a ≠ COrdRing.zero) (h : a * b = COrdRing.zero) :
    b = COrdRing.zero := by
  rcases COrdRing.le_or_gt a COrdRing.zero with hle | hgt
  · rcases COrdRing.le_or_gt COrdRing.zero a with hge | hlt
    · exact absurd (COrdRing.le_antisymm hle hge) ha
    · have hna : COrdRing.zero < -a := by
        have hp := (COrdRing.lt_iff_sub_pos).mp hlt
        have e : COrdRing.zero - a = -a :=
          poly_eq_of_norm [a] (e1 := PExpr.sub (pc 0) p0) (e2 := PExpr.neg p0) (by decide)
        rwa [e] at hp
      have hm : (-a) * b = COrdRing.zero := by rw [COrdRing.neg_mul, h, r_neg_zero]
      have h1 : b ≤ COrdRing.zero :=
        COrdRing.le_of_mul_le_mul_left hna (by rw [hm, COrdRing.mul_zero]; exact COrdRing.le_refl _)
      have hm2 : (-a) * (-b) = COrdRing.zero := by rw [r_mul_neg, hm, r_neg_zero]
      have h2 : -b ≤ COrdRing.zero :=
        COrdRing.le_of_mul_le_mul_left hna (by rw [hm2, COrdRing.mul_zero]; exact COrdRing.le_refl _)
      have h3 : COrdRing.zero ≤ b := by
        have := COrdRing.add_le_add h2 (COrdRing.le_refl b)
        rw [COrdRing.add_comm (-b) b, COrdRing.add_neg, r_zero_add] at this
        exact this
      exact COrdRing.le_antisymm h1 h3
  · have h1 : b ≤ COrdRing.zero :=
      COrdRing.le_of_mul_le_mul_left hgt (by rw [h, COrdRing.mul_zero]; exact COrdRing.le_refl _)
    have hm2 : a * (-b) = COrdRing.zero := by rw [r_mul_neg, h, r_neg_zero]
    have h2 : -b ≤ COrdRing.zero :=
      COrdRing.le_of_mul_le_mul_left hgt (by rw [hm2, COrdRing.mul_zero]; exact COrdRing.le_refl _)
    have h3 : COrdRing.zero ≤ b := by
      have := COrdRing.add_le_add h2 (COrdRing.le_refl b)
      rw [COrdRing.add_comm (-b) b, COrdRing.add_neg, r_zero_add] at this
      exact this
    exact COrdRing.le_antisymm h1 h3

private theorem r_lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  apply (COrdRing.lt_iff_sub_pos).mpr
  have heq : c - a = (c - b) + (b - a) :=
    poly_eq_of_norm [a, b, c] (e1 := PExpr.sub p2 p0)
      (e2 := PExpr.add (PExpr.sub p2 p1) (PExpr.sub p1 p0)) (by decide)
  rw [heq]
  exact r_add_pos_nonneg ((COrdRing.lt_iff_sub_pos).mp h2) ((COrdRing.le_iff_sub_nonneg).mp h1)

private theorem r_lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  apply (COrdRing.lt_iff_sub_pos).mpr
  have heq : c - a = (b - a) + (c - b) :=
    poly_eq_of_norm [a, b, c] (e1 := PExpr.sub p2 p0)
      (e2 := PExpr.add (PExpr.sub p1 p0) (PExpr.sub p2 p1)) (by decide)
  rw [heq]
  exact r_add_pos_nonneg ((COrdRing.lt_iff_sub_pos).mp h1) ((COrdRing.le_iff_sub_nonneg).mp h2)

private theorem r_ne_of_pos {a : R} (h : COrdRing.zero < a) : a ≠ COrdRing.zero :=
  fun e => COrdRing.lt_irrefl COrdRing.zero (e ▸ h)

private theorem r_pos_of_mul_pos_left {a b : R} (ha : COrdRing.zero < a) (h : COrdRing.zero < a * b) :
    COrdRing.zero < b := by
  rcases COrdRing.le_or_gt b COrdRing.zero with hle | hgt
  · exfalso
    have hmul : a * b ≤ a * COrdRing.zero := COrdRing.mul_le_mul_left (COrdRing.le_of_lt ha) hle
    rw [COrdRing.mul_zero] at hmul
    exact COrdRing.not_lt_of_le hmul h
  · exact hgt

private theorem r_nonneg_of_mul_nonneg_left {a b : R} (ha : COrdRing.zero < a) (h : COrdRing.zero ≤ a * b) :
    COrdRing.zero ≤ b :=
  COrdRing.le_of_mul_le_mul_left ha (by rwa [COrdRing.mul_zero])

/-! ## 1. Parallel 't Hooft instantons (`Parallel` / `ADHMThreshold`, 16 public theorems) -/

theorem sq_nonneg (z : R) : COrdRing.zero ≤ z * z := COrdRing.sq_nonneg z

def K (p q x : R) : R :=
  p * powR (x - COrdRing.one) 6 * (x + COrdRing.one) +
  q * powR (x + COrdRing.one) 6 * (x - COrdRing.one) +
  ofIntR 16 * p * q * x * (x * x - COrdRing.one) +
  ofIntR 4 * p * q * (p * (x - COrdRing.one) + q * (x + COrdRing.one))

theorem K_separated (p q x : R) :
    K p q x =
      p * (COrdRing.one + x) * sq (ofIntR 2 * q + powR (COrdRing.one - x) 3) -
      q * (COrdRing.one - x) * sq (ofIntR 2 * p + powR (COrdRing.one + x) 3) := by
  unfold K sq
  simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [p, q, x]
    (e1 := PExpr.add (PExpr.add (PExpr.add
      (PExpr.mul (PExpr.mul p0 (ppow (PExpr.sub p2 (pc 1)) 6)) (PExpr.add p2 (pc 1)))
      (PExpr.mul (PExpr.mul p1 (ppow (PExpr.add p2 (pc 1)) 6)) (PExpr.sub p2 (pc 1))))
      (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 16) p0) p1) p2) (PExpr.sub (psq p2) (pc 1))))
      (PExpr.mul (PExpr.mul (PExpr.mul (pc 4) p0) p1)
        (PExpr.add (PExpr.mul p0 (PExpr.sub p2 (pc 1))) (PExpr.mul p1 (PExpr.add p2 (pc 1))))))
    (e2 := PExpr.sub
      (PExpr.mul (PExpr.mul p0 (PExpr.add (pc 1) p2)) (psq (PExpr.add (PExpr.mul (pc 2) p1) (ppow (PExpr.sub (pc 1) p2) 3))))
      (PExpr.mul (PExpr.mul p1 (PExpr.sub (pc 1) p2)) (psq (PExpr.add (PExpr.mul (pc 2) p0) (ppow (PExpr.add (pc 1) p2) 3)))))
    (by decide +kernel)

theorem K_pos_right (p q x : R) (hp : COrdRing.zero < p) (hq : COrdRing.zero < q) (hx : COrdRing.one ≤ x) :
    COrdRing.zero < K p q x := by
  have he : K p q x =
      p * (COrdRing.one + x) * sq (ofIntR 2 * q + powR (COrdRing.one - x) 3) +
      q * (x - COrdRing.one) * sq (ofIntR 2 * p + powR (COrdRing.one + x) 3) := by
    rw [K_separated]
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [p, q, x]
      (e1 := PExpr.sub
        (PExpr.mul (PExpr.mul p0 (PExpr.add (pc 1) p2)) (psq (PExpr.add (PExpr.mul (pc 2) p1) (ppow (PExpr.sub (pc 1) p2) 3))))
        (PExpr.mul (PExpr.mul p1 (PExpr.sub (pc 1) p2)) (psq (PExpr.add (PExpr.mul (pc 2) p0) (ppow (PExpr.add (pc 1) p2) 3)))))
      (e2 := PExpr.add
        (PExpr.mul (PExpr.mul p0 (PExpr.add (pc 1) p2)) (psq (PExpr.add (PExpr.mul (pc 2) p1) (ppow (PExpr.sub (pc 1) p2) 3))))
        (PExpr.mul (PExpr.mul p1 (PExpr.sub p2 (pc 1))) (psq (PExpr.add (PExpr.mul (pc 2) p0) (ppow (PExpr.add (pc 1) p2) 3)))))
      (by decide +kernel)
  rw [he]
  rcases COrdRing.le_or_gt x COrdRing.one with hx1 | hxgt
  · have hxe : x = COrdRing.one := COrdRing.le_antisymm hx1 hx
    rw [hxe]
    have hval : p * (COrdRing.one + COrdRing.one) * sq (ofIntR 2 * q + powR (COrdRing.one - COrdRing.one) 3) +
          q * (COrdRing.one - COrdRing.one) * sq (ofIntR 2 * p + powR (COrdRing.one + COrdRing.one) 3) =
        ofIntR 8 * (p * (q * q)) :=
      by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [p, q]
          (e1 := PExpr.add
          (PExpr.mul (PExpr.mul p0 (PExpr.add (pc 1) (pc 1))) (psq (PExpr.add (PExpr.mul (pc 2) p1) (ppow (PExpr.sub (pc 1) (pc 1)) 3))))
          (PExpr.mul (PExpr.mul p1 (PExpr.sub (pc 1) (pc 1))) (psq (PExpr.add (PExpr.mul (pc 2) p0) (ppow (PExpr.add (pc 1) (pc 1)) 3)))))
          (e2 := PExpr.mul (pc 8) (PExpr.mul p0 (PExpr.mul p1 p1)))
          (by decide +kernel)
    rw [hval]
    exact r_mul_pos (r_ofIntR_nat_pos 8 (by decide)) (r_mul_pos hp (r_mul_pos hq hq))
  · have h1x : COrdRing.zero < COrdRing.one + x :=
      COrdRing.add_pos COrdRing.zero_lt_one (r_lt_of_lt_of_le COrdRing.zero_lt_one hx)
    have hxm1 : COrdRing.zero < x - COrdRing.one := (COrdRing.lt_iff_sub_pos).mp hxgt
    have ha1 : COrdRing.zero ≤ p * (COrdRing.one + x) * sq (ofIntR 2 * q + powR (COrdRing.one - x) 3) :=
      COrdRing.mul_nonneg (COrdRing.mul_nonneg (COrdRing.le_of_lt hp) (COrdRing.le_of_lt h1x)) (COrdRing.sq_nonneg _)
    have hcube : COrdRing.zero < powR (COrdRing.one + x) 3 := by
      rw [r_pow3]; exact r_mul_pos (r_mul_pos h1x h1x) h1x
    have hc1 : COrdRing.zero < ofIntR 2 * p + powR (COrdRing.one + x) 3 :=
      COrdRing.add_pos (r_mul_pos (r_ofIntR_nat_pos 2 (by decide)) hp) hcube
    have ha2 : COrdRing.zero < q * (x - COrdRing.one) * sq (ofIntR 2 * p + powR (COrdRing.one + x) 3) :=
      r_mul_pos (r_mul_pos hq hxm1) (r_mul_pos hc1 hc1)
    exact r_add_nonneg_pos ha1 ha2

theorem product_law (u v : R) (hu : COrdRing.zero < u) (hv : COrdRing.zero < v)
    (slope : ofIntR 2 * u * v * (u + v) = ofIntR 5 * (u + v)) :
    ofIntR 2 * u * v = ofIntR 5 := by
  have hfac : (u + v) * (ofIntR 2 * u * v - ofIntR 5) = COrdRing.zero := by
    have e : (u + v) * (ofIntR 2 * u * v - ofIntR 5) = ofIntR 2 * u * v * (u + v) - ofIntR 5 * (u + v) :=
      by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [u, v]
          (e1 := PExpr.mul (PExpr.add p0 p1) (PExpr.sub (PExpr.mul (PExpr.mul (pc 2) p0) p1) (pc 5)))
          (e2 := PExpr.sub (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p1) (PExpr.add p0 p1)) (PExpr.mul (pc 5) (PExpr.add p0 p1)))
          (by decide)
    rw [e, slope, r_sub_self]
  have hz : ofIntR 2 * u * v - ofIntR 5 = COrdRing.zero :=
    r_eq_zero_of_mul_eq_zero (r_ne_of_pos (COrdRing.add_pos hu hv)) hfac
  have := congrArg (· + ofIntR 5) hz
  have hl : ofIntR 2 * u * v - ofIntR 5 + ofIntR 5 = ofIntR 2 * u * v :=
    by
      simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [u, v]
        (e1 := PExpr.add (PExpr.sub (PExpr.mul (PExpr.mul (pc 2) p0) p1) (pc 5)) (pc 5))
        (e2 := PExpr.mul (PExpr.mul (pc 2) p0) p1) (by decide)
  rwa [hl, r_zero_add] at this

theorem scale_law (u v x : R) (law : ofIntR 2 * u * v = ofIntR 5)
    (value : (COrdRing.one + x) * (ofIntR 2 * u * u + COrdRing.one) * v =
      (COrdRing.one - x) * (ofIntR 2 * v * v + COrdRing.one) * u) :
    u * u * (ofIntR 2 * (ofIntR 2 + ofIntR 3 * x)) = ofIntR 5 * (ofIntR 2 - ofIntR 3 * x) := by
  have h1 : (COrdRing.one + x) * (ofIntR 2 * u * u + COrdRing.one) * (ofIntR 2 * u * v) =
      (COrdRing.one - x) * (sq (ofIntR 2 * u * v) + ofIntR 2 * u * u) := by
    have e1 : (COrdRing.one + x) * (ofIntR 2 * u * u + COrdRing.one) * (ofIntR 2 * u * v) =
        ofIntR 2 * u * ((COrdRing.one + x) * (ofIntR 2 * u * u + COrdRing.one) * v) :=
      by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [u, v, x]
          (e1 := PExpr.mul (PExpr.mul (PExpr.add (pc 1) p2) (PExpr.add (PExpr.mul (pc 2) (psq p0)) (pc 1))) (PExpr.mul (PExpr.mul (pc 2) p0) p1))
          (e2 := PExpr.mul (PExpr.mul (pc 2) p0) (PExpr.mul (PExpr.mul (PExpr.add (pc 1) p2) (PExpr.add (PExpr.mul (pc 2) (psq p0)) (pc 1))) p1))
          (by decide)
    rw [e1, value]
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [u, v, x]
      (e1 := PExpr.mul (PExpr.mul (pc 2) p0) (PExpr.mul (PExpr.mul (PExpr.sub (pc 1) p2) (PExpr.add (PExpr.mul (pc 2) (psq p1)) (pc 1))) p0))
      (e2 := PExpr.mul (PExpr.sub (pc 1) p2) (PExpr.add (psq (PExpr.mul (PExpr.mul (pc 2) p0) p1)) (PExpr.mul (pc 2) (psq p0))))
      (by decide)
  rw [law] at h1
  have hdiff : ofIntR 2 * (u * u * (ofIntR 2 * (ofIntR 2 + ofIntR 3 * x)) - ofIntR 5 * (ofIntR 2 - ofIntR 3 * x)) =
      (COrdRing.one + x) * (ofIntR 2 * u * u + COrdRing.one) * ofIntR 5 -
        (COrdRing.one - x) * (sq (ofIntR 5) + ofIntR 2 * u * u) := by
    unfold sq
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8,
      List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero,
      r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using
      by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [u, x]
          (e1 := PExpr.mul (pc 2) (PExpr.sub
          (PExpr.mul (psq p0) (PExpr.mul (pc 2) (PExpr.add (pc 2) (PExpr.mul (pc 3) p1))))
          (PExpr.mul (pc 5) (PExpr.sub (pc 2) (PExpr.mul (pc 3) p1)))))
          (e2 := PExpr.sub
          (PExpr.mul (PExpr.mul (PExpr.add (pc 1) p1) (PExpr.add (PExpr.mul (pc 2) (psq p0)) (pc 1))) (pc 5))
          (PExpr.mul (PExpr.sub (pc 1) p1) (PExpr.add (psq (pc 5)) (PExpr.mul (pc 2) (psq p0)))))
          (by decide)
  have hzero2 : ofIntR 2 * (u * u * (ofIntR 2 * (ofIntR 2 + ofIntR 3 * x)) - ofIntR 5 * (ofIntR 2 - ofIntR 3 * x)) = COrdRing.zero := by
    rw [hdiff, h1, r_sub_self]
  have hzero : u * u * (ofIntR 2 * (ofIntR 2 + ofIntR 3 * x)) - ofIntR 5 * (ofIntR 2 - ofIntR 3 * x) = COrdRing.zero :=
    r_eq_zero_of_mul_eq_zero (r_ne_of_pos (r_ofIntR_nat_pos 2 (by decide))) hzero2
  have := congrArg (· + ofIntR 5 * (ofIntR 2 - ofIntR 3 * x)) hzero
  have hl : u * u * (ofIntR 2 * (ofIntR 2 + ofIntR 3 * x)) - ofIntR 5 * (ofIntR 2 - ofIntR 3 * x) +
        ofIntR 5 * (ofIntR 2 - ofIntR 3 * x) = u * u * (ofIntR 2 * (ofIntR 2 + ofIntR 3 * x)) :=
    by
      simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [u, x]
        (e1 := PExpr.add (PExpr.sub (PExpr.mul (psq p0) (PExpr.mul (pc 2) (PExpr.add (pc 2) (PExpr.mul (pc 3) p1)))) (PExpr.mul (pc 5) (PExpr.sub (pc 2) (PExpr.mul (pc 3) p1)))) (PExpr.mul (pc 5) (PExpr.sub (pc 2) (PExpr.mul (pc 3) p1))))
        (e2 := PExpr.mul (psq p0) (PExpr.mul (pc 2) (PExpr.add (pc 2) (PExpr.mul (pc 3) p1))))
        (by decide)
  rwa [hl, r_zero_add] at this

theorem cancel_two (w y c : R) (hw : w ≠ COrdRing.zero) (hy : y ≠ COrdRing.zero)
    (h : w * (y * c) = COrdRing.zero) : c = COrdRing.zero :=
  r_eq_zero_of_mul_eq_zero hy (r_eq_zero_of_mul_eq_zero hw h)

theorem balance (p q a b w y Y Z : R)
    (hp : ofIntR 2 * p * w = ofIntR 5 * powR a 3 * y)
    (hq : ofIntR 2 * q * y = ofIntR 5 * powR b 3 * w)
    (hY : y * Y = ofIntR 12 * powR b 3 * a)
    (hZ : w * Z = ofIntR 12 * powR a 3 * b) :
    w * (y * (p * a * sq Y - q * b * sq Z)) = COrdRing.zero := by
  have h2 : ofIntR 2 * (w * (y * (p * a * sq Y - q * b * sq Z))) = COrdRing.zero := by
    have l : ofIntR 2 * (w * (y * (p * a * sq Y))) = a * ((ofIntR 2 * p * w) * ((y * Y) * Y)) :=
      by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [p, q, a, b, w, y, Y, Z]
          (e1 := PExpr.mul (pc 2) (PExpr.mul p4 (PExpr.mul p5 (PExpr.mul (PExpr.mul p0 p2) (psq p6)))))
          (e2 := PExpr.mul p2 (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) p4) (PExpr.mul (PExpr.mul p5 p6) p6)))
          (by decide)
    have l2 : a * ((ofIntR 5 * powR a 3 * y) * ((ofIntR 12 * powR b 3 * a) * Y)) =
        ofIntR 60 * powR a 5 * powR b 3 * (y * Y) :=
      by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [a, b, y, Y]
          (e1 := PExpr.mul p0 (PExpr.mul (PExpr.mul (PExpr.mul (pc 5) (ppow p0 3)) p2) (PExpr.mul (PExpr.mul (PExpr.mul (pc 12) (ppow p1 3)) p0) p3)))
          (e2 := PExpr.mul (PExpr.mul (PExpr.mul (pc 60) (ppow p0 5)) (ppow p1 3)) (PExpr.mul p2 p3))
          (by decide)
    have r : ofIntR 2 * (w * (y * (q * b * sq Z))) = b * ((ofIntR 2 * q * y) * ((w * Z) * Z)) :=
      by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [p, q, a, b, w, y, Y, Z]
          (e1 := PExpr.mul (pc 2) (PExpr.mul p4 (PExpr.mul p5 (PExpr.mul (PExpr.mul p1 p3) (psq p7)))))
          (e2 := PExpr.mul p3 (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p1) p5) (PExpr.mul (PExpr.mul p4 p7) p7)))
          (by decide)
    have r2 : b * ((ofIntR 5 * powR b 3 * w) * ((ofIntR 12 * powR a 3 * b) * Z)) =
        ofIntR 60 * powR b 5 * powR a 3 * (w * Z) :=
      by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [a, b, w, Z]
          (e1 := PExpr.mul p1 (PExpr.mul (PExpr.mul (PExpr.mul (pc 5) (ppow p1 3)) p2) (PExpr.mul (PExpr.mul (PExpr.mul (pc 12) (ppow p0 3)) p1) p3)))
          (e2 := PExpr.mul (PExpr.mul (PExpr.mul (pc 60) (ppow p1 5)) (ppow p0 3)) (PExpr.mul p2 p3))
          (by decide)
    have e : ofIntR 2 * (w * (y * (p * a * sq Y - q * b * sq Z))) =
        ofIntR 2 * (w * (y * (p * a * sq Y))) - ofIntR 2 * (w * (y * (q * b * sq Z))) :=
      by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [p, q, a, b, w, y, Y, Z]
          (e1 := PExpr.mul (pc 2) (PExpr.mul p4 (PExpr.mul p5 (PExpr.sub (PExpr.mul (PExpr.mul p0 p2) (psq p6)) (PExpr.mul (PExpr.mul p1 p3) (psq p7))))))
          (e2 := PExpr.sub (PExpr.mul (pc 2) (PExpr.mul p4 (PExpr.mul p5 (PExpr.mul (PExpr.mul p0 p2) (psq p6))))) (PExpr.mul (pc 2) (PExpr.mul p4 (PExpr.mul p5 (PExpr.mul (PExpr.mul p1 p3) (psq p7))))))
          (by decide)
    rw [e, l, r, hp, hq, hY, hZ, l2, r2, hY, hZ]
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [a, b]
      (e1 := PExpr.sub
        (PExpr.mul (PExpr.mul (PExpr.mul (pc 60) (ppow p0 5)) (ppow p1 3)) (PExpr.mul (PExpr.mul (pc 12) (ppow p1 3)) p0))
        (PExpr.mul (PExpr.mul (PExpr.mul (pc 60) (ppow p1 5)) (ppow p0 3)) (PExpr.mul (PExpr.mul (pc 12) (ppow p0 3)) p1)))
      (e2 := pc 0) (by decide)
  exact r_eq_zero_of_mul_eq_zero (r_ne_of_pos (r_ofIntR_nat_pos 2 (by decide))) h2

theorem curve_zero (p q x : R)
    (hw : ofIntR 2 + ofIntR 3 * x ≠ COrdRing.zero)
    (hy : ofIntR 2 - ofIntR 3 * x ≠ COrdRing.zero)
    (hp : ofIntR 2 * p * (ofIntR 2 + ofIntR 3 * x) = ofIntR 5 * powR (COrdRing.one + x) 3 * (ofIntR 2 - ofIntR 3 * x))
    (hq : ofIntR 2 * q * (ofIntR 2 - ofIntR 3 * x) = ofIntR 5 * powR (COrdRing.one - x) 3 * (ofIntR 2 + ofIntR 3 * x)) :
    ofIntR 4 * p * q = ofIntR 25 * powR (COrdRing.one - x * x) 3 ∧ K p q x = COrdRing.zero := by
  constructor
  · have e : (ofIntR 2 + ofIntR 3 * x) * ((ofIntR 2 - ofIntR 3 * x) *
          (ofIntR 4 * p * q - ofIntR 25 * powR (COrdRing.one - x * x) 3)) =
        (ofIntR 2 * p * (ofIntR 2 + ofIntR 3 * x)) * (ofIntR 2 * q * (ofIntR 2 - ofIntR 3 * x)) -
        ofIntR 25 * powR (COrdRing.one - x * x) 3 * ((ofIntR 2 + ofIntR 3 * x) * (ofIntR 2 - ofIntR 3 * x)) :=
      by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [p, q, x]
          (e1 := PExpr.mul (PExpr.add (pc 2) (PExpr.mul (pc 3) p2)) (PExpr.mul (PExpr.sub (pc 2) (PExpr.mul (pc 3) p2))
          (PExpr.sub (PExpr.mul (PExpr.mul (pc 4) p0) p1) (PExpr.mul (pc 25) (ppow (PExpr.sub (pc 1) (psq p2)) 3)))))
          (e2 := PExpr.sub
          (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p0) (PExpr.add (pc 2) (PExpr.mul (pc 3) p2)))
            (PExpr.mul (PExpr.mul (pc 2) p1) (PExpr.sub (pc 2) (PExpr.mul (pc 3) p2))))
          (PExpr.mul (PExpr.mul (pc 25) (ppow (PExpr.sub (pc 1) (psq p2)) 3))
            (PExpr.mul (PExpr.add (pc 2) (PExpr.mul (pc 3) p2)) (PExpr.sub (pc 2) (PExpr.mul (pc 3) p2)))))
          (by decide +kernel)
    have h0 : (ofIntR 2 + ofIntR 3 * x) * ((ofIntR 2 - ofIntR 3 * x) *
          (ofIntR 4 * p * q - ofIntR 25 * powR (COrdRing.one - x * x) 3)) = COrdRing.zero := by
      rw [e, hp, hq]
      simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [x]
        (e1 := PExpr.sub
          (PExpr.mul (PExpr.mul (PExpr.mul (pc 5) (ppow (PExpr.add (pc 1) p0) 3)) (PExpr.sub (pc 2) (PExpr.mul (pc 3) p0)))
            (PExpr.mul (PExpr.mul (pc 5) (ppow (PExpr.sub (pc 1) p0) 3)) (PExpr.add (pc 2) (PExpr.mul (pc 3) p0))))
          (PExpr.mul (PExpr.mul (pc 25) (ppow (PExpr.sub (pc 1) (psq p0)) 3))
            (PExpr.mul (PExpr.add (pc 2) (PExpr.mul (pc 3) p0)) (PExpr.sub (pc 2) (PExpr.mul (pc 3) p0)))))
        (e2 := pc 0) (by decide +kernel)
    have hsub := cancel_two _ _ _ hw hy h0
    have := congrArg (· + ofIntR 25 * powR (COrdRing.one - x * x) 3) hsub
    have hl : ofIntR 4 * p * q - ofIntR 25 * powR (COrdRing.one - x * x) 3 + ofIntR 25 * powR (COrdRing.one - x * x) 3 =
        ofIntR 4 * p * q :=
      by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [p, q, x]
          (e1 := PExpr.add (PExpr.sub (PExpr.mul (PExpr.mul (pc 4) p0) p1) (PExpr.mul (pc 25) (ppow (PExpr.sub (pc 1) (psq p2)) 3)))
          (PExpr.mul (pc 25) (ppow (PExpr.sub (pc 1) (psq p2)) 3)))
          (e2 := PExpr.mul (PExpr.mul (pc 4) p0) p1) (by decide +kernel)
    rwa [hl, r_zero_add] at this
  · rw [K_separated]
    have hY : (ofIntR 2 - ofIntR 3 * x) * (ofIntR 2 * q + powR (COrdRing.one - x) 3) =
        ofIntR 12 * powR (COrdRing.one - x) 3 * (COrdRing.one + x) := by
      have e : (ofIntR 2 - ofIntR 3 * x) * (ofIntR 2 * q + powR (COrdRing.one - x) 3) =
          ofIntR 2 * q * (ofIntR 2 - ofIntR 3 * x) + (ofIntR 2 - ofIntR 3 * x) * powR (COrdRing.one - x) 3 :=
        by
          simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [q, x]
            (e1 := PExpr.mul (PExpr.sub (pc 2) (PExpr.mul (pc 3) p1)) (PExpr.add (PExpr.mul (pc 2) p0) (ppow (PExpr.sub (pc 1) p1) 3)))
            (e2 := PExpr.add (PExpr.mul (PExpr.mul (pc 2) p0) (PExpr.sub (pc 2) (PExpr.mul (pc 3) p1)))
            (PExpr.mul (PExpr.sub (pc 2) (PExpr.mul (pc 3) p1)) (ppow (PExpr.sub (pc 1) p1) 3)))
            (by decide +kernel)
      rw [e, hq]
      simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [x]
        (e1 := PExpr.add (PExpr.mul (PExpr.mul (pc 5) (ppow (PExpr.sub (pc 1) p0) 3)) (PExpr.add (pc 2) (PExpr.mul (pc 3) p0)))
          (PExpr.mul (PExpr.sub (pc 2) (PExpr.mul (pc 3) p0)) (ppow (PExpr.sub (pc 1) p0) 3)))
        (e2 := PExpr.mul (PExpr.mul (pc 12) (ppow (PExpr.sub (pc 1) p0) 3)) (PExpr.add (pc 1) p0))
        (by decide +kernel)
    have hZ : (ofIntR 2 + ofIntR 3 * x) * (ofIntR 2 * p + powR (COrdRing.one + x) 3) =
        ofIntR 12 * powR (COrdRing.one + x) 3 * (COrdRing.one - x) := by
      have e : (ofIntR 2 + ofIntR 3 * x) * (ofIntR 2 * p + powR (COrdRing.one + x) 3) =
          ofIntR 2 * p * (ofIntR 2 + ofIntR 3 * x) + (ofIntR 2 + ofIntR 3 * x) * powR (COrdRing.one + x) 3 :=
        by
          simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [p, x]
            (e1 := PExpr.mul (PExpr.add (pc 2) (PExpr.mul (pc 3) p1)) (PExpr.add (PExpr.mul (pc 2) p0) (ppow (PExpr.add (pc 1) p1) 3)))
            (e2 := PExpr.add (PExpr.mul (PExpr.mul (pc 2) p0) (PExpr.add (pc 2) (PExpr.mul (pc 3) p1)))
            (PExpr.mul (PExpr.add (pc 2) (PExpr.mul (pc 3) p1)) (ppow (PExpr.add (pc 1) p1) 3)))
            (by decide +kernel)
      rw [e, hp]
      simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [x]
        (e1 := PExpr.add (PExpr.mul (PExpr.mul (pc 5) (ppow (PExpr.add (pc 1) p0) 3)) (PExpr.sub (pc 2) (PExpr.mul (pc 3) p0)))
          (PExpr.mul (PExpr.add (pc 2) (PExpr.mul (pc 3) p0)) (ppow (PExpr.add (pc 1) p0) 3)))
        (e2 := PExpr.mul (PExpr.mul (pc 12) (ppow (PExpr.add (pc 1) p0) 3)) (PExpr.sub (pc 1) p0))
        (by decide +kernel)
    exact cancel_two _ _ _ hw hy
      (balance p q (COrdRing.one + x) (COrdRing.one - x) (ofIntR 2 + ofIntR 3 * x) (ofIntR 2 - ofIntR 3 * x)
        (ofIntR 2 * q + powR (COrdRing.one - x) 3) (ofIntR 2 * p + powR (COrdRing.one + x) 3)
        hp hq hY hZ)

theorem product_bounds (z : R) (h0 : COrdRing.zero ≤ z) (h1 : ofIntR 9 * z < ofIntR 4) :
    ofIntR 3125 < ofIntR 729 * (ofIntR 25 * powR (COrdRing.one - z) 3) ∧
    powR (COrdRing.one - z) 3 ≤ COrdRing.one := by
  have hd : COrdRing.zero < ofIntR 4 - ofIntR 9 * z := (COrdRing.lt_iff_sub_pos).mp h1
  have ha : COrdRing.zero < COrdRing.one - z := by
    have h9 : ofIntR 9 * (COrdRing.one - z) = (ofIntR 4 - ofIntR 9 * z) + ofIntR 5 :=
      by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [z]
          (e1 := PExpr.mul (pc 9) (PExpr.sub (pc 1) p0))
          (e2 := PExpr.add (PExpr.sub (pc 4) (PExpr.mul (pc 9) p0)) (pc 5)) (by decide)
    exact r_pos_of_mul_pos_left (show COrdRing.zero < (ofIntR 9 : R) from r_ofIntR_nat_pos 9 (by decide))
      (by rw [h9]; exact COrdRing.add_pos hd (r_ofIntR_nat_pos 5 (by decide)))
  constructor
  · apply (COrdRing.lt_iff_sub_pos).mpr
    have hpos_fac : ofIntR 729 * (ofIntR 25 * powR (COrdRing.one - z) 3) - ofIntR 3125 =
        ofIntR 25 * ((ofIntR 4 - ofIntR 9 * z) *
          (ofIntR 81 * sq (COrdRing.one - z) + ofIntR 45 * (COrdRing.one - z) + ofIntR 25)) :=
      by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [z]
          (e1 := PExpr.sub (PExpr.mul (pc 729) (PExpr.mul (pc 25) (ppow (PExpr.sub (pc 1) p0) 3))) (pc 3125))
          (e2 := PExpr.mul (pc 25) (PExpr.mul (PExpr.sub (pc 4) (PExpr.mul (pc 9) p0))
          (PExpr.add (PExpr.add (PExpr.mul (pc 81) (psq (PExpr.sub (pc 1) p0))) (PExpr.mul (pc 45) (PExpr.sub (pc 1) p0))) (pc 25))))
          (by decide +kernel)
    rw [hpos_fac]
    have hq_pos : COrdRing.zero < ofIntR 81 * sq (COrdRing.one - z) + ofIntR 45 * (COrdRing.one - z) + ofIntR 25 :=
      r_add_nonneg_pos
        (COrdRing.add_nonneg
          (COrdRing.mul_nonneg (r_ofIntR_nat_nn 81) (COrdRing.sq_nonneg _))
          (COrdRing.mul_nonneg (r_ofIntR_nat_nn 45) (COrdRing.le_of_lt ha)))
        (r_ofIntR_nat_pos 25 (by decide))
    exact r_mul_pos (r_ofIntR_nat_pos 25 (by decide)) (r_mul_pos hd hq_pos)
  · apply (COrdRing.le_iff_sub_nonneg).mpr
    have heq : COrdRing.one - powR (COrdRing.one - z) 3 =
        z * (sq (COrdRing.one - z) + (COrdRing.one - z) + COrdRing.one) :=
      by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [z]
          (e1 := PExpr.sub (pc 1) (ppow (PExpr.sub (pc 1) p0) 3))
          (e2 := PExpr.mul p0 (PExpr.add (PExpr.add (psq (PExpr.sub (pc 1) p0)) (PExpr.sub (pc 1) p0)) (pc 1)))
          (by decide +kernel)
    rw [heq]
    exact COrdRing.mul_nonneg h0
      (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.sq_nonneg _) (COrdRing.le_of_lt ha))
        (COrdRing.le_of_lt COrdRing.zero_lt_one))

theorem total_identity (E z : R)
    (h : E * (ofIntR 4 - ofIntR 9 * z) = ofIntR 5 * (ofIntR 4 - ofIntR 15 * z + ofIntR 15 * z * z)) :
    sq (ofIntR 4 - ofIntR 9 * z) * (ofIntR 27 * sq E - ofIntR 50 * E - ofIntR 125) =
    ofIntR 75 * sq (ofIntR 45 * z * z - ofIntR 40 * z + ofIntR 8) := by
  have h2 : sq (E * (ofIntR 4 - ofIntR 9 * z)) =
      sq (ofIntR 5 * (ofIntR 4 - ofIntR 15 * z + ofIntR 15 * z * z)) := by rw [h]
  have e : sq (ofIntR 4 - ofIntR 9 * z) * (ofIntR 27 * sq E - ofIntR 50 * E - ofIntR 125) =
      ofIntR 27 * sq (E * (ofIntR 4 - ofIntR 9 * z)) -
      ofIntR 50 * (E * (ofIntR 4 - ofIntR 9 * z)) * (ofIntR 4 - ofIntR 9 * z) -
      ofIntR 125 * sq (ofIntR 4 - ofIntR 9 * z) :=
    by
      simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [E, z]
        (e1 := PExpr.mul (psq (PExpr.sub (pc 4) (PExpr.mul (pc 9) p1)))
        (PExpr.sub (PExpr.sub (PExpr.mul (pc 27) (psq p0)) (PExpr.mul (pc 50) p0)) (pc 125)))
        (e2 := PExpr.sub (PExpr.sub
        (PExpr.mul (pc 27) (psq (PExpr.mul p0 (PExpr.sub (pc 4) (PExpr.mul (pc 9) p1)))))
        (PExpr.mul (PExpr.mul (pc 50) (PExpr.mul p0 (PExpr.sub (pc 4) (PExpr.mul (pc 9) p1)))) (PExpr.sub (pc 4) (PExpr.mul (pc 9) p1))))
        (PExpr.mul (pc 125) (psq (PExpr.sub (pc 4) (PExpr.mul (pc 9) p1)))))
        (by decide +kernel)
  rw [e, h2, h]
  simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [z]
    (e1 := PExpr.sub (PExpr.sub
      (PExpr.mul (pc 27) (psq (PExpr.mul (pc 5) (PExpr.add (PExpr.sub (pc 4) (PExpr.mul (pc 15) p0)) (PExpr.mul (pc 15) (psq p0))))))
      (PExpr.mul (PExpr.mul (pc 50) (PExpr.mul (pc 5) (PExpr.add (PExpr.sub (pc 4) (PExpr.mul (pc 15) p0)) (PExpr.mul (pc 15) (psq p0))))) (PExpr.sub (pc 4) (PExpr.mul (pc 9) p0))))
      (PExpr.mul (pc 125) (psq (PExpr.sub (pc 4) (PExpr.mul (pc 9) p0)))))
    (e2 := PExpr.mul (pc 75) (psq (PExpr.add (PExpr.sub (PExpr.mul (pc 45) (psq p0)) (PExpr.mul (pc 40) p0)) (pc 8))))
    (by decide +kernel)

theorem total_bound (E z : R) (hz : ofIntR 9 * z < ofIntR 4)
    (h : E * (ofIntR 4 - ofIntR 9 * z) = ofIntR 5 * (ofIntR 4 - ofIntR 15 * z + ofIntR 15 * z * z)) :
    COrdRing.zero ≤ ofIntR 27 * sq E - ofIntR 50 * E - ofIntR 125 := by
  have hd : COrdRing.zero < ofIntR 4 - ofIntR 9 * z := (COrdRing.lt_iff_sub_pos).mp hz
  have hsq : COrdRing.zero < sq (ofIntR 4 - ofIntR 9 * z) := r_mul_pos hd hd
  have hi := total_identity E z h
  have hnn : COrdRing.zero ≤ ofIntR 75 * sq (ofIntR 45 * z * z - ofIntR 40 * z + ofIntR 8) :=
    COrdRing.mul_nonneg (r_ofIntR_nat_nn 75) (COrdRing.sq_nonneg _)
  rw [← hi] at hnn
  exact r_nonneg_of_mul_nonneg_left hsq hnn

def Phi (E n : R) : R :=
  ofIntR 2916 * n * powR E 3 + ofIntR 32400 * n * sq E - ofIntR 270000 * sq n +
  ofIntR 108000 * n * E + ofIntR 337500 * n - ofIntR 3125 * powR (E + ofIntR 4) 3

theorem Phi_diagonal (S : R) :
    Phi (ofIntR 2 * S) (S * S) = ofIntR 4 * powR (ofIntR 2 * S - ofIntR 5) 3 * sq (ofIntR 27 * S + ofIntR 20) := by
  unfold Phi sq
  simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [S]
    (e1 := PExpr.sub
      (PExpr.add (PExpr.add (PExpr.sub (PExpr.add
        (PExpr.mul (PExpr.mul (pc 2916) (psq p0)) (ppow (PExpr.mul (pc 2) p0) 3))
        (PExpr.mul (PExpr.mul (pc 32400) (psq p0)) (psq (PExpr.mul (pc 2) p0))))
        (PExpr.mul (pc 270000) (psq (psq p0))))
        (PExpr.mul (PExpr.mul (pc 108000) (psq p0)) (PExpr.mul (pc 2) p0)))
        (PExpr.mul (pc 337500) (psq p0)))
      (PExpr.mul (pc 3125) (ppow (PExpr.add (PExpr.mul (pc 2) p0) (pc 4)) 3)))
    (e2 := PExpr.mul (PExpr.mul (pc 4) (ppow (PExpr.sub (PExpr.mul (pc 2) p0) (pc 5)) 3))
      (psq (PExpr.add (PExpr.mul (pc 27) p0) (pc 20))))
    (by decide +kernel)

theorem transverse_coefficient (x : R) :
    ofIntR 6 * powR x 10 - ofIntR 10 * powR x 8 - ofIntR 20 * powR x 6 +
      ofIntR 60 * powR x 4 - ofIntR 50 * powR x 2 + ofIntR 14 =
      ofIntR 2 * (sq (x * x - COrdRing.one) * sq (x * x - COrdRing.one)) * (ofIntR 3 * (x * x) + ofIntR 7) ∧
    COrdRing.zero ≤ ofIntR 6 * powR x 10 - ofIntR 10 * powR x 8 - ofIntR 20 * powR x 6 +
      ofIntR 60 * powR x 4 - ofIntR 50 * powR x 2 + ofIntR 14 := by
  have e : ofIntR 6 * powR x 10 - ofIntR 10 * powR x 8 - ofIntR 20 * powR x 6 +
        ofIntR 60 * powR x 4 - ofIntR 50 * powR x 2 + ofIntR 14 =
      ofIntR 2 * (sq (x * x - COrdRing.one) * sq (x * x - COrdRing.one)) * (ofIntR 3 * (x * x) + ofIntR 7) :=
    by
      simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [x]
        (e1 := PExpr.add (PExpr.sub (PExpr.add (PExpr.sub (PExpr.sub
        (PExpr.mul (pc 6) (ppow p0 10)) (PExpr.mul (pc 10) (ppow p0 8)))
        (PExpr.mul (pc 20) (ppow p0 6))) (PExpr.mul (pc 60) (ppow p0 4)))
        (PExpr.mul (pc 50) (ppow p0 2))) (pc 14))
        (e2 := PExpr.mul (PExpr.mul (pc 2) (psq (psq (PExpr.sub (psq p0) (pc 1)))))
        (PExpr.add (PExpr.mul (pc 3) (psq p0)) (pc 7)))
        (by decide +kernel)
  refine ⟨e, ?_⟩
  rw [e]
  have h1 : COrdRing.zero ≤ sq (x * x - COrdRing.one) := COrdRing.sq_nonneg _
  have h2 : COrdRing.zero ≤ ofIntR 3 * (x * x) + ofIntR 7 :=
    COrdRing.add_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 3) (COrdRing.sq_nonneg _)) (r_ofIntR_nat_nn 7)
  exact COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 2) (COrdRing.mul_nonneg h1 h1)) h2

theorem gram_merged (X : R) :
    COrdRing.zero ≤
      (sq (X + ofIntR 150) + sq (ofIntR 238) - ofIntR 19520) *
      (sq (X - ofIntR 150) + sq (ofIntR 199) - ofIntR 19520) -
      sq (ofIntR 238) * sq (ofIntR 199) := by
  have e :
      (sq (X + ofIntR 150) + sq (ofIntR 238) - ofIntR 19520) *
      (sq (X - ofIntR 150) + sq (ofIntR 199) - ofIntR 19520) -
      sq (ofIntR 238) * sq (ofIntR 199) =
      sq (X - ofIntR 90) * (sq (X + ofIntR 90) + ofIntR 28405) :=
    by
      simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [X]
        (e1 := PExpr.sub
        (PExpr.mul
          (PExpr.sub (PExpr.add (psq (PExpr.add p0 (pc 150))) (psq (pc 238))) (pc 19520))
          (PExpr.sub (PExpr.add (psq (PExpr.sub p0 (pc 150))) (psq (pc 199))) (pc 19520)))
        (PExpr.mul (psq (pc 238)) (psq (pc 199))))
        (e2 := PExpr.mul (psq (PExpr.sub p0 (pc 90))) (PExpr.add (psq (PExpr.add p0 (pc 90))) (pc 28405)))
        (by decide +kernel)
  rw [e]
  exact COrdRing.mul_nonneg (COrdRing.sq_nonneg _)
    (COrdRing.add_nonneg (COrdRing.sq_nonneg _) (r_ofIntR_nat_nn 28405))

theorem gram_separated (X : R) :
    COrdRing.zero ≤
      (sq (X + ofIntR 3125) + sq (ofIntR 4207) - ofIntR 2176825) *
      (sq (X - ofIntR 3125) + sq (ofIntR 1801) - ofIntR 2176825) -
      sq (ofIntR 4207) * sq (ofIntR 1801) := by
  have e :
      (sq (X + ofIntR 3125) + sq (ofIntR 4207) - ofIntR 2176825) *
      (sq (X - ofIntR 3125) + sq (ofIntR 1801) - ofIntR 2176825) -
      sq (ofIntR 4207) * sq (ofIntR 1801) =
      sq (X - ofIntR 3000) * (sq (X + ofIntR 3000) + ofIntR 15057550) :=
    by
      simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [X]
        (e1 := PExpr.sub
        (PExpr.mul
          (PExpr.sub (PExpr.add (psq (PExpr.add p0 (pc 3125))) (psq (pc 4207))) (pc 2176825))
          (PExpr.sub (PExpr.add (psq (PExpr.sub p0 (pc 3125))) (psq (pc 1801))) (pc 2176825)))
        (PExpr.mul (psq (pc 4207)) (psq (pc 1801))))
        (e2 := PExpr.mul (psq (PExpr.sub p0 (pc 3000))) (PExpr.add (psq (PExpr.add p0 (pc 3000))) (pc 15057550)))
        (by decide +kernel)
  rw [e]
  exact COrdRing.mul_nonneg (COrdRing.sq_nonneg _)
    (COrdRing.add_nonneg (COrdRing.sq_nonneg _) (r_ofIntR_nat_nn 15057550))

theorem gram_signs :
    let d1 : Int := 150 * 150
    let E1 : Int := 238 * 238 + 199 * 199
    let n1 : Int := (238 * 199) * (238 * 199)
    let P1 : Int := 2916 * n1 * E1 * E1 * E1 + 32400 * n1 * E1 * E1 * d1 - 270000 * n1 * n1 * d1
      + 108000 * n1 * E1 * d1 * d1 + 337500 * n1 * d1 * d1 * d1 - 3125 * (E1 + 4 * d1) * (E1 + 4 * d1) * (E1 + 4 * d1) * d1 * d1
    let d2 : Int := 3125 * 3125
    let E2 : Int := 4207 * 4207 + 1801 * 1801
    let n2 : Int := (4207 * 1801) * (4207 * 1801)
    let P2 : Int := 2916 * n2 * E2 * E2 * E2 + 32400 * n2 * E2 * E2 * d2 - 270000 * n2 * n2 * d2
      + 108000 * n2 * E2 * d2 * d2 + 337500 * n2 * d2 * d2 * d2 - 3125 * (E2 + 4 * d2) * (E2 + 4 * d2) * (E2 + 4 * d2) * d2 * d2
    0 < P1 ∧ P2 < 0 ∧
    2 * (119 * 199) * 1125 < 5 * 976 * (75 * 150) ∧
    5 * 87073 * (3125 * 3125) < 2 * (4207 * 1801) * 390625 := by
  decide +kernel

/-! ## 2. Density polynomial engine (`DensityCore`, 18 public theorems, 6 zero-axiom) -/


structure Mono where
  c : Int
  h : Nat
  t : Nat
  p : Nat
  q : Nat
deriving DecidableEq

abbrev Poly := List Mono

def Mono.eval {R : Type} [COrdRing R] (m : Mono) (H T p q : R) : R :=
  ofIntR m.c * powR H m.h * powR T m.t * powR p m.p * powR q m.q

def eval {R : Type} [COrdRing R] : Poly → R → R → R → R → R
  | [], _, _, _, _ => COrdRing.zero
  | m :: r, H, T, p, q => m.eval H T p q + eval r H T p q

/-- Exponent key. All exponents occurring here are below 64. -/
def Mono.key (m : Mono) : Nat := ((m.h * 64 + m.t) * 64 + m.p) * 64 + m.q

def insert (a : Mono) : Poly → Poly
  | [] => if a.c = 0 then [] else [a]
  | b :: r =>
    if a.c = 0 then b :: r
    else if a.key = b.key then
      if a.c + b.c = 0 then r else { b with c := a.c + b.c } :: r
    else if b.key < a.key then a :: b :: r
    else b :: insert a r

/-- Sum in normal form: strictly decreasing keys and nonzero coefficients. -/
def add (a b : Poly) : Poly := a.foldr insert b
def norm (a : Poly) : Poly := add a []
def smul (k : Int) (a : Poly) : Poly := norm (a.map fun m => { m with c := k * m.c })
def mulMono (a : Mono) (b : Poly) : Poly :=
  b.map fun m => ⟨a.c * m.c, a.h + m.h, a.t + m.t, a.p + m.p, a.q + m.q⟩
def mul (a b : Poly) : Poly := a.foldr (fun m r => add (mulMono m b) r) []
def dH (a : Poly) : Poly := norm (a.map fun m => { m with c := m.c * m.h, h := m.h - 1 })
def dT (a : Poly) : Poly := norm (a.map fun m => { m with c := m.c * m.t, t := m.t - 1 })

def vH : Poly := [⟨1,1,0,0,0⟩]
def vT : Poly := [⟨1,0,1,0,0⟩]
def vp : Poly := [⟨1,0,0,1,0⟩]
def vq : Poly := [⟨1,0,0,0,1⟩]
def con (k : Int) : Poly := [⟨k,0,0,0,0⟩]

/-- G = HT + pT + qH. -/
def G : Poly := add (mul vH vT) (add (mul vp vT) (mul vq vH))

/-- Numerator over G^(k+1) of the derivative of n/G^k. -/
def quotH (n : Poly) (k : Int) : Poly := add (mul G (dH n)) (smul (-k) (mul n (dH G)))
def quotT (n : Poly) (k : Int) : Poly := add (mul G (dT n)) (smul (-k) (mul n (dT G)))

/-- Coefficient 4(H+T-4) of the mixed derivative in the Laplacian. -/
def mixed : Poly := add (smul 4 vH) (add (smul 4 vT) (con (-16)))

/-- Numerator over G^(k+2) of the flat Laplacian of n/G^k in the coordinates H, T. -/
def lap (n : Poly) (k : Int) : Poly :=
  let a := quotH n k
  let b := quotT n k
  add (smul 8 (mul G (add a b)))
    (add (smul 4 (mul vH (quotH a (k+1))))
      (add (smul 4 (mul vT (quotT b (k+1)))) (mul mixed (quotT a (k+1)))))

/-- Numerator over G^2 of the Laplacian of log G. -/
def logLap : Poly :=
  let a := dH G
  let b := dT G
  add (smul 8 (mul G (add a b)))
    (add (smul 4 (mul vH (quotH a 1)))
      (add (smul 4 (mul vT (quotT b 1))) (mul mixed (quotT a 1))))

/-- The density polynomial m, with Q = 32 m / G^4. -/
def mP : Poly := norm
  [⟨48,0,0,2,2⟩, ⟨3,0,4,2,0⟩, ⟨3,4,0,0,2⟩,
   ⟨2,2,1,2,1⟩, ⟨-4,1,2,2,1⟩, ⟨2,0,3,2,1⟩, ⟨-16,1,1,2,1⟩, ⟨8,0,2,2,1⟩, ⟨32,0,1,2,1⟩,
   ⟨2,1,2,1,2⟩, ⟨-4,2,1,1,2⟩, ⟨2,3,0,1,2⟩, ⟨-16,1,1,1,2⟩, ⟨8,2,0,1,2⟩, ⟨32,1,0,1,2⟩,
   ⟨2,3,1,1,1⟩, ⟨2,2,2,1,1⟩, ⟨2,1,3,1,1⟩, ⟨-16,2,1,1,1⟩, ⟨-16,1,2,1,1⟩, ⟨32,1,1,1,1⟩]

/-- The Laplacian of log G is 4((H+T+p+q)G + pT^2 + qH^2 + 4pq)/G^2. -/
theorem first_laplacian :
    logLap = smul 4 (add (mul (add vH (add vT (add vp vq))) G)
      (add (mul vp (mul vT vT)) (add (mul vq (mul vH vH)) (smul 4 (mul vp vq))))) := by
  decide +kernel

/-- Minus the bilaplacian of log G is 32 m / G^4. -/
theorem density_formula : smul (-1) (lap logLap 2) = smul 32 mP := by
  decide +kernel


private def monoToPExpr (mo : Mono) (eH eT ep eq : PExpr) : PExpr :=
  PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc mo.c) (ppow eH mo.h)) (ppow eT mo.t)) (ppow ep mo.p)) (ppow eq mo.q)

private def polyToPExpr (eH eT ep eq : PExpr) : List Mono → PExpr
  | [] => pc 0
  | mo :: ms => PExpr.add (monoToPExpr mo eH eT ep eq) (polyToPExpr eH eT ep eq ms)

private theorem ppow_eval (env : List R) (e : PExpr) : ∀ n, (ppow e n).eval env = powR (e.eval env) n
  | 0 => r_ofIntR_one
  | n + 1 => by simp only [ppow, PExpr.eval, powR, ppow_eval env e n]

private theorem polyToPExpr_eval (env : List R) (eH eT ep eq : PExpr) :
    ∀ ms : List Mono, (polyToPExpr eH eT ep eq ms).eval env =
      eval ms (eH.eval env) (eT.eval env) (ep.eval env) (eq.eval env)
  | [] => r_ofIntR_zero
  | mo :: ms => by
    simp only [polyToPExpr, monoToPExpr, eval, Mono.eval, PExpr.eval, ppow_eval,
      polyToPExpr_eval env eH eT ep eq ms, pc]

private theorem mP_eq_lit : mP = norm mP := by decide +kernel

def m (H T p q : R) : R :=
  ofIntR 48 * sq p * sq q + ofIntR 3 * sq p * powR T 4 + ofIntR 3 * sq q * powR H 4 +
  ofIntR 2 * sq p * q * T * (sq (H - T) - ofIntR 8 * H + ofIntR 4 * T + ofIntR 16) +
  ofIntR 2 * p * sq q * H * (sq (H - T) + ofIntR 4 * H - ofIntR 8 * T + ofIntR 16) +
  ofIntR 2 * p * q * H * T * (sq H + H * T + sq T - ofIntR 8 * H - ofIntR 8 * T + ofIntR 16)

theorem m_eval (H T p q : R) : eval mP H T p q = m H T p q := by
  rw [← (show (polyToPExpr p0 p1 p2 p3 mP).eval [H, T, p, q] = eval mP H T p q from polyToPExpr_eval [H, T, p, q] p0 p1 p2 p3 mP)]
  unfold m
  simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, sq, powR,
    List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero,
    r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using
    poly_eq_of_norm [H, T, p, q]
      (e1 := polyToPExpr p0 p1 p2 p3 mP)
      (e2 := (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (pc 48) (psq p2)) (psq p3)) (PExpr.mul (PExpr.mul (pc 3) (psq p2)) (ppow p1 4))) (PExpr.mul (PExpr.mul (pc 3) (psq p3)) (ppow p0 4))) (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (psq p2)) p3) p1) (PExpr.add (PExpr.add (PExpr.sub (psq (PExpr.sub p0 p1)) (PExpr.mul (pc 8) p0)) (PExpr.mul (pc 4) p1)) (pc 16)))) (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p2) (psq p3)) p0) (PExpr.add (PExpr.sub (PExpr.add (psq (PExpr.sub p0 p1)) (PExpr.mul (pc 4) p0)) (PExpr.mul (pc 8) p1)) (pc 16)))) (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p2) p3) p0) p1) (PExpr.add (PExpr.sub (PExpr.sub (PExpr.add (PExpr.add (psq p0) (PExpr.mul p0 p1)) (psq p1)) (PExpr.mul (pc 8) p0)) (PExpr.mul (pc 8) p1)) (pc 16)))))
      (by decide +kernel)

def D (n : Poly) : Poly := add (mul (add vH vp) (dH n)) (smul (-1) (mul (add vT vq) (dT n)))

theorem D_G : D G = [] := by decide +kernel

def ddP : Poly :=
  [⟨48,4,0,0,2⟩, ⟨8,3,1,1,1⟩, ⟨92,3,0,1,2⟩, ⟨20,2,1,2,1⟩,
   ⟨-8,2,1,1,2⟩, ⟨-16,2,1,1,1⟩, ⟨48,2,0,2,2⟩, ⟨16,2,0,1,3⟩,
   ⟨80,2,0,1,2⟩, ⟨8,1,3,1,1⟩, ⟨-8,1,2,2,1⟩, ⟨20,1,2,1,2⟩,
   ⟨-16,1,2,1,1⟩, ⟨16,1,1,3,1⟩, ⟨-32,1,1,2,2⟩, ⟨-32,1,1,2,1⟩,
   ⟨16,1,1,1,3⟩, ⟨-32,1,1,1,2⟩, ⟨4,1,0,3,2⟩, ⟨8,1,0,2,3⟩,
   ⟨128,1,0,2,2⟩, ⟨4,1,0,1,4⟩, ⟨-16,1,0,1,3⟩, ⟨48,0,4,2,0⟩,
   ⟨92,0,3,2,1⟩, ⟨16,0,2,3,1⟩, ⟨48,0,2,2,2⟩, ⟨80,0,2,2,1⟩,
   ⟨4,0,1,4,1⟩, ⟨8,0,1,3,2⟩, ⟨-16,0,1,3,1⟩, ⟨4,0,1,2,3⟩,
   ⟨128,0,1,2,2⟩, ⟨48,0,0,3,2⟩, ⟨48,0,0,2,3⟩]

theorem ddP_eq : D (D mP) = ddP := by decide +kernel

def C (a b : R) : R := sq (a - ofIntR 3 * b) + ofIntR 14 * sq b + ofIntR 20 * b + ofIntR 4 * a * (a + b - ofIntR 2)

theorem second_variation (H T p q : R) : eval (D (D mP)) H T p q =
    ofIntR 48 * sq (p * sq T - q * sq H) +
    ofIntR 8 * p * q * H * T * ((H + T) * (H + T - ofIntR 2) + ofIntR 10 * H * T) +
    ofIntR 4 * (sq p * q * T * C H T + sq q * p * H * C T H) +
    ofIntR 16 * ((powR p 3 * q * T + powR q 3 * p * H) * (H + T - COrdRing.one) +
      sq p * sq q * (sq (H - T) + ofIntR 2 * sq H + ofIntR 2 * sq T + ofIntR 8 * H + ofIntR 8 * T)) +
    ofIntR 4 * (powR p 4 * q * T + powR q 4 * p * H +
      powR p 3 * sq q * (H + ofIntR 2 * T + ofIntR 12) +
      powR q 3 * sq p * (T + ofIntR 2 * H + ofIntR 12)) := by
  rw [ddP_eq, ← (show (polyToPExpr p0 p1 p2 p3 ddP).eval [H, T, p, q] = eval ddP H T p q from polyToPExpr_eval [H, T, p, q] p0 p1 p2 p3 ddP)]
  unfold C
  simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, sq, powR,
    List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero,
    r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using
    poly_eq_of_norm [H, T, p, q]
      (e1 := polyToPExpr p0 p1 p2 p3 ddP)
      (e2 := (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (pc 48) (psq (PExpr.sub (PExpr.mul p2 (psq p1)) (PExpr.mul p3 (psq p0))))) (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 8) p2) p3) p0) p1) (PExpr.add (PExpr.mul (PExpr.add p0 p1) (PExpr.sub (PExpr.add p0 p1) (pc 2))) (PExpr.mul (PExpr.mul (pc 10) p0) p1)))) (PExpr.mul (pc 4) (PExpr.add (PExpr.mul (PExpr.mul (PExpr.mul (psq p2) p3) p1) (PExpr.add (PExpr.add (PExpr.add (psq (PExpr.sub p0 (PExpr.mul (pc 3) p1))) (PExpr.mul (pc 14) (psq p1))) (PExpr.mul (pc 20) p1)) (PExpr.mul (PExpr.mul (pc 4) p0) (PExpr.sub (PExpr.add p0 p1) (pc 2))))) (PExpr.mul (PExpr.mul (PExpr.mul (psq p3) p2) p0) (PExpr.add (PExpr.add (PExpr.add (psq (PExpr.sub p1 (PExpr.mul (pc 3) p0))) (PExpr.mul (pc 14) (psq p0))) (PExpr.mul (pc 20) p0)) (PExpr.mul (PExpr.mul (pc 4) p1) (PExpr.sub (PExpr.add p1 p0) (pc 2)))))))) (PExpr.mul (pc 16) (PExpr.add (PExpr.mul (PExpr.add (PExpr.mul (PExpr.mul (ppow p2 3) p3) p1) (PExpr.mul (PExpr.mul (ppow p3 3) p2) p0)) (PExpr.sub (PExpr.add p0 p1) (pc 1))) (PExpr.mul (PExpr.mul (psq p2) (psq p3)) (PExpr.add (PExpr.add (PExpr.add (PExpr.add (psq (PExpr.sub p0 p1)) (PExpr.mul (pc 2) (psq p0))) (PExpr.mul (pc 2) (psq p1))) (PExpr.mul (pc 8) p0)) (PExpr.mul (pc 8) p1)))))) (PExpr.mul (pc 4) (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (ppow p2 4) p3) p1) (PExpr.mul (PExpr.mul (ppow p3 4) p2) p0)) (PExpr.mul (PExpr.mul (ppow p2 3) (psq p3)) (PExpr.add (PExpr.add p0 (PExpr.mul (pc 2) p1)) (pc 12)))) (PExpr.mul (PExpr.mul (ppow p3 3) (psq p2)) (PExpr.add (PExpr.add p1 (PExpr.mul (pc 2) p0)) (pc 12)))))))
      (by decide +kernel)

theorem C_nonneg (a b : R) (ha : COrdRing.zero < a) (hb : COrdRing.zero < b)
    (h : ofIntR 2 ≤ a + b) : COrdRing.zero ≤ C a b := by
  unfold C
  exact COrdRing.add_nonneg
    (COrdRing.add_nonneg
      (COrdRing.add_nonneg (COrdRing.sq_nonneg _)
        (COrdRing.mul_nonneg (r_ofIntR_nat_nn 14) (COrdRing.sq_nonneg _)))
      (COrdRing.mul_nonneg (r_ofIntR_nat_nn 20) (COrdRing.le_of_lt hb)))
    (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 4) (COrdRing.le_of_lt ha))
      ((COrdRing.le_iff_sub_nonneg).mp h))

theorem second_variation_pos (H T p q : R) (hH : COrdRing.zero < H) (hT : COrdRing.zero < T)
    (hp : COrdRing.zero < p) (hq : COrdRing.zero < q) (h : ofIntR 2 ≤ H + T) :
    COrdRing.zero < eval (D (D mP)) H T p q := by
  rw [second_variation]
  have h1 : COrdRing.zero ≤ H + T - COrdRing.one :=
    (COrdRing.le_iff_sub_nonneg).mp (COrdRing.le_trans (COrdRing.le_of_lt ((COrdRing.lt_iff_sub_pos).mpr (by
      have e : ofIntR 2 - COrdRing.one = (COrdRing.one : R) := by
        simpa only [PExpr.eval, pc, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero] using
          poly_eq_of_norm [] (e1 := PExpr.sub (pc 2) (pc 1)) (e2 := pc 1) (by decide)
      rw [e]; exact COrdRing.zero_lt_one))) h)
  have p3 : COrdRing.zero < powR p 3 := by rw [r_pow3]; exact r_mul_pos (r_mul_pos hp hp) hp
  have q3 : COrdRing.zero < powR q 3 := by rw [r_pow3]; exact r_mul_pos (r_mul_pos hq hq) hq
  have p4 : COrdRing.zero < powR p 4 := by rw [r_pow4]; exact r_mul_pos (r_mul_pos (r_mul_pos hp hp) hp) hp
  have q4 : COrdRing.zero < powR q 4 := by rw [r_pow4]; exact r_mul_pos (r_mul_pos (r_mul_pos hq hq) hq) hq
  have t1 : COrdRing.zero ≤ ofIntR 48 * sq (p * sq T - q * sq H) :=
    COrdRing.mul_nonneg (r_ofIntR_nat_nn 48) (COrdRing.sq_nonneg _)
  have t2 : COrdRing.zero ≤ ofIntR 8 * p * q * H * T * ((H + T) * (H + T - ofIntR 2) + ofIntR 10 * H * T) :=
    COrdRing.mul_nonneg
      (COrdRing.le_of_lt (r_mul_pos (r_mul_pos (r_mul_pos (r_mul_pos (r_ofIntR_nat_pos 8 (by decide)) hp) hq) hH) hT))
      (COrdRing.add_nonneg
        (COrdRing.mul_nonneg (COrdRing.le_of_lt (COrdRing.add_pos hH hT)) ((COrdRing.le_iff_sub_nonneg).mp h))
        (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 10) (COrdRing.le_of_lt hH)) (COrdRing.le_of_lt hT)))
  have t3 : COrdRing.zero ≤ ofIntR 4 * (sq p * q * T * C H T + sq q * p * H * C T H) :=
    COrdRing.mul_nonneg (r_ofIntR_nat_nn 4)
      (COrdRing.add_nonneg
        (COrdRing.mul_nonneg (COrdRing.le_of_lt (r_mul_pos (r_mul_pos (r_mul_pos hp hp) hq) hT)) (C_nonneg H T hH hT h))
        (COrdRing.mul_nonneg (COrdRing.le_of_lt (r_mul_pos (r_mul_pos (r_mul_pos hq hq) hp) hH))
          (C_nonneg T H hT hH (by rwa [COrdRing.add_comm]))))
  have t4 : COrdRing.zero ≤ ofIntR 16 * ((powR p 3 * q * T + powR q 3 * p * H) * (H + T - COrdRing.one) +
      sq p * sq q * (sq (H - T) + ofIntR 2 * sq H + ofIntR 2 * sq T + ofIntR 8 * H + ofIntR 8 * T)) :=
    COrdRing.mul_nonneg (r_ofIntR_nat_nn 16)
      (COrdRing.add_nonneg
        (COrdRing.mul_nonneg
          (COrdRing.le_of_lt (COrdRing.add_pos (r_mul_pos (r_mul_pos p3 hq) hT) (r_mul_pos (r_mul_pos q3 hp) hH))) h1)
        (COrdRing.mul_nonneg (COrdRing.le_of_lt (r_mul_pos (r_mul_pos hp hp) (r_mul_pos hq hq)))
          (COrdRing.add_nonneg
            (COrdRing.add_nonneg
              (COrdRing.add_nonneg
                (COrdRing.add_nonneg (COrdRing.sq_nonneg _) (COrdRing.mul_nonneg (r_ofIntR_nat_nn 2) (COrdRing.sq_nonneg _)))
                (COrdRing.mul_nonneg (r_ofIntR_nat_nn 2) (COrdRing.sq_nonneg _)))
              (COrdRing.mul_nonneg (r_ofIntR_nat_nn 8) (COrdRing.le_of_lt hH)))
            (COrdRing.mul_nonneg (r_ofIntR_nat_nn 8) (COrdRing.le_of_lt hT)))))
  have t5 : COrdRing.zero < ofIntR 4 * (powR p 4 * q * T + powR q 4 * p * H +
      powR p 3 * sq q * (H + ofIntR 2 * T + ofIntR 12) +
      powR q 3 * sq p * (T + ofIntR 2 * H + ofIntR 12)) :=
    r_mul_pos (r_ofIntR_nat_pos 4 (by decide))
      (COrdRing.add_pos
        (COrdRing.add_pos
          (COrdRing.add_pos (r_mul_pos (r_mul_pos p4 hq) hT) (r_mul_pos (r_mul_pos q4 hp) hH))
          (r_mul_pos (r_mul_pos p3 (r_mul_pos hq hq))
            (COrdRing.add_pos (COrdRing.add_pos hH (r_mul_pos (r_ofIntR_nat_pos 2 (by decide)) hT)) (r_ofIntR_nat_pos 12 (by decide)))))
        (r_mul_pos (r_mul_pos q3 (r_mul_pos hp hp))
          (COrdRing.add_pos (COrdRing.add_pos hT (r_mul_pos (r_ofIntR_nat_pos 2 (by decide)) hH)) (r_ofIntR_nat_pos 12 (by decide)))))
  exact r_add_nonneg_pos (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg t1 t2) t3) t4) t5

def mHP : Poly :=
  [⟨12,3,0,0,2⟩, ⟨6,2,1,1,1⟩, ⟨6,2,0,1,2⟩, ⟨4,1,2,1,1⟩,
   ⟨4,1,1,2,1⟩, ⟨-8,1,1,1,2⟩, ⟨-32,1,1,1,1⟩, ⟨16,1,0,1,2⟩,
   ⟨2,0,3,1,1⟩, ⟨-4,0,2,2,1⟩, ⟨2,0,2,1,2⟩, ⟨-16,0,2,1,1⟩,
   ⟨-16,0,1,2,1⟩, ⟨-16,0,1,1,2⟩, ⟨32,0,1,1,1⟩, ⟨32,0,0,1,2⟩]
def mTP : Poly :=
  [⟨2,3,0,1,1⟩, ⟨4,2,1,1,1⟩, ⟨2,2,0,2,1⟩, ⟨-4,2,0,1,2⟩,
   ⟨-16,2,0,1,1⟩, ⟨6,1,2,1,1⟩, ⟨-8,1,1,2,1⟩, ⟨4,1,1,1,2⟩,
   ⟨-32,1,1,1,1⟩, ⟨-16,1,0,2,1⟩, ⟨-16,1,0,1,2⟩, ⟨32,1,0,1,1⟩,
   ⟨12,0,3,2,0⟩, ⟨6,0,2,2,1⟩, ⟨16,0,1,2,1⟩, ⟨32,0,0,2,1⟩]
theorem mHP_eq : dH mP = mHP := by decide +kernel
theorem mTP_eq : dT mP = mTP := by decide +kernel

theorem axial_derivative (x p q : R) :
    (sq (COrdRing.one + x) * sq (COrdRing.one - x) + p * sq (COrdRing.one - x) + q * sq (COrdRing.one + x)) *
      ((COrdRing.one + x) * eval (dH mP) (sq (COrdRing.one + x)) (sq (COrdRing.one - x)) p q -
       (COrdRing.one - x) * eval (dT mP) (sq (COrdRing.one + x)) (sq (COrdRing.one - x)) p q) -
    ofIntR 4 * m (sq (COrdRing.one + x)) (sq (COrdRing.one - x)) p q *
      ((COrdRing.one + x) * (sq (COrdRing.one - x) + q) - (COrdRing.one - x) * (sq (COrdRing.one + x) + p)) =
    ofIntR (-12) * (ofIntR 4 * p * q + p * powR (COrdRing.one - x) 4 + q * powR (COrdRing.one + x) 4) *
      (p * (COrdRing.one + x) * sq (ofIntR 2 * q + powR (COrdRing.one - x) 3) -
       q * (COrdRing.one - x) * sq (ofIntR 2 * p + powR (COrdRing.one + x) 3)) := by
  have hHP : (polyToPExpr (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)) p1 p2 mHP).eval [x, p, q] = eval mHP (sq (COrdRing.one + x)) (sq (COrdRing.one - x)) p q := by
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using polyToPExpr_eval [x, p, q] (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)) p1 p2 mHP
  have hTP : (polyToPExpr (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)) p1 p2 mTP).eval [x, p, q] = eval mTP (sq (COrdRing.one + x)) (sq (COrdRing.one - x)) p q := by
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using polyToPExpr_eval [x, p, q] (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)) p1 p2 mTP
  rw [mHP_eq, mTP_eq, ← hHP, ← hTP]
  unfold m
  simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [x, p, q]
      (e1 := (PExpr.sub (PExpr.mul (PExpr.add (PExpr.add (PExpr.mul (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0))) (PExpr.mul p1 (psq (PExpr.sub (pc 1) p0)))) (PExpr.mul p2 (psq (PExpr.add (pc 1) p0)))) (PExpr.sub (PExpr.mul (PExpr.add (pc 1) p0) (polyToPExpr (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)) p1 p2 mHP)) (PExpr.mul (PExpr.sub (pc 1) p0) (polyToPExpr (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)) p1 p2 mTP)))) (PExpr.mul (PExpr.mul (pc 4) (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (pc 48) (psq p1)) (psq p2)) (PExpr.mul (PExpr.mul (pc 3) (psq p1)) (ppow (psq (PExpr.sub (pc 1) p0)) 4))) (PExpr.mul (PExpr.mul (pc 3) (psq p2)) (ppow (psq (PExpr.add (pc 1) p0)) 4))) (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (psq p1)) p2) (psq (PExpr.sub (pc 1) p0))) (PExpr.add (PExpr.add (PExpr.sub (psq (PExpr.sub (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)))) (PExpr.mul (pc 8) (psq (PExpr.add (pc 1) p0)))) (PExpr.mul (pc 4) (psq (PExpr.sub (pc 1) p0)))) (pc 16)))) (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p1) (psq p2)) (psq (PExpr.add (pc 1) p0))) (PExpr.add (PExpr.sub (PExpr.add (psq (PExpr.sub (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)))) (PExpr.mul (pc 4) (psq (PExpr.add (pc 1) p0)))) (PExpr.mul (pc 8) (psq (PExpr.sub (pc 1) p0)))) (pc 16)))) (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p1) p2) (psq (PExpr.add (pc 1) p0))) (psq (PExpr.sub (pc 1) p0))) (PExpr.add (PExpr.sub (PExpr.sub (PExpr.add (PExpr.add (psq (psq (PExpr.add (pc 1) p0))) (PExpr.mul (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)))) (psq (psq (PExpr.sub (pc 1) p0)))) (PExpr.mul (pc 8) (psq (PExpr.add (pc 1) p0)))) (PExpr.mul (pc 8) (psq (PExpr.sub (pc 1) p0)))) (pc 16))))) (PExpr.sub (PExpr.mul (PExpr.add (pc 1) p0) (PExpr.add (psq (PExpr.sub (pc 1) p0)) p2)) (PExpr.mul (PExpr.sub (pc 1) p0) (PExpr.add (psq (PExpr.add (pc 1) p0)) p1))))))
      (e2 := (PExpr.mul (PExpr.mul (pc (-12)) (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (pc 4) p1) p2) (PExpr.mul p1 (ppow (PExpr.sub (pc 1) p0) 4))) (PExpr.mul p2 (ppow (PExpr.add (pc 1) p0) 4)))) (PExpr.sub (PExpr.mul (PExpr.mul p1 (PExpr.add (pc 1) p0)) (psq (PExpr.add (PExpr.mul (pc 2) p2) (ppow (PExpr.sub (pc 1) p0) 3)))) (PExpr.mul (PExpr.mul p2 (PExpr.sub (pc 1) p0)) (psq (PExpr.add (PExpr.mul (pc 2) p1) (ppow (PExpr.add (pc 1) p0) 3)))))))
      (by decide +kernel)

def W (x p q : R) : R :=
  ofIntR 48 * sq p * sq q * (p + q) +
  ofIntR 20 * p * q * (sq p * powR (COrdRing.one - x) 4 + sq q * powR (COrdRing.one + x) 4) +
  ofIntR 8 * sq p * sq q * (ofIntR 5 * powR x 4 + ofIntR 50 * sq x + ofIntR 17) +
  ofIntR 4 * p * q * (p * powR (COrdRing.one - x) 4 * (ofIntR 25 * sq x + ofIntR 2 * x + ofIntR 13) +
                      q * powR (COrdRing.one + x) 4 * (ofIntR 25 * sq x - ofIntR 2 * x + ofIntR 13)) +
  ofIntR 3 * sq p * powR (COrdRing.one - x) 10 +
  ofIntR 3 * sq q * powR (COrdRing.one + x) 10 +
  ofIntR 2 * p * q * powR (sq x - COrdRing.one) 4 * (ofIntR 3 * sq x + ofIntR 7)

theorem transverse_derivative (x p q : R) :
    (sq (COrdRing.one + x) * sq (COrdRing.one - x) + p * sq (COrdRing.one - x) + q * sq (COrdRing.one + x)) *
      (eval (dH mP) (sq (COrdRing.one + x)) (sq (COrdRing.one - x)) p q +
       eval (dT mP) (sq (COrdRing.one + x)) (sq (COrdRing.one - x)) p q) -
    ofIntR 4 * m (sq (COrdRing.one + x)) (sq (COrdRing.one - x)) p q *
      (sq (COrdRing.one + x) + sq (COrdRing.one - x) + p + q) =
    ofIntR (-4) * W x p q := by
  have hHP : (polyToPExpr (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)) p1 p2 mHP).eval [x, p, q] = eval mHP (sq (COrdRing.one + x)) (sq (COrdRing.one - x)) p q := by
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using polyToPExpr_eval [x, p, q] (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)) p1 p2 mHP
  have hTP : (polyToPExpr (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)) p1 p2 mTP).eval [x, p, q] = eval mTP (sq (COrdRing.one + x)) (sq (COrdRing.one - x)) p q := by
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using polyToPExpr_eval [x, p, q] (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)) p1 p2 mTP
  rw [mHP_eq, mTP_eq, ← hHP, ← hTP]
  unfold m W
  simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [x, p, q]
      (e1 := (PExpr.sub (PExpr.mul (PExpr.add (PExpr.add (PExpr.mul (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0))) (PExpr.mul p1 (psq (PExpr.sub (pc 1) p0)))) (PExpr.mul p2 (psq (PExpr.add (pc 1) p0)))) (PExpr.add (polyToPExpr (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)) p1 p2 mHP) (polyToPExpr (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)) p1 p2 mTP))) (PExpr.mul (PExpr.mul (pc 4) (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (pc 48) (psq p1)) (psq p2)) (PExpr.mul (PExpr.mul (pc 3) (psq p1)) (ppow (psq (PExpr.sub (pc 1) p0)) 4))) (PExpr.mul (PExpr.mul (pc 3) (psq p2)) (ppow (psq (PExpr.add (pc 1) p0)) 4))) (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (psq p1)) p2) (psq (PExpr.sub (pc 1) p0))) (PExpr.add (PExpr.add (PExpr.sub (psq (PExpr.sub (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)))) (PExpr.mul (pc 8) (psq (PExpr.add (pc 1) p0)))) (PExpr.mul (pc 4) (psq (PExpr.sub (pc 1) p0)))) (pc 16)))) (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p1) (psq p2)) (psq (PExpr.add (pc 1) p0))) (PExpr.add (PExpr.sub (PExpr.add (psq (PExpr.sub (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)))) (PExpr.mul (pc 4) (psq (PExpr.add (pc 1) p0)))) (PExpr.mul (pc 8) (psq (PExpr.sub (pc 1) p0)))) (pc 16)))) (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p1) p2) (psq (PExpr.add (pc 1) p0))) (psq (PExpr.sub (pc 1) p0))) (PExpr.add (PExpr.sub (PExpr.sub (PExpr.add (PExpr.add (psq (psq (PExpr.add (pc 1) p0))) (PExpr.mul (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0)))) (psq (psq (PExpr.sub (pc 1) p0)))) (PExpr.mul (pc 8) (psq (PExpr.add (pc 1) p0)))) (PExpr.mul (pc 8) (psq (PExpr.sub (pc 1) p0)))) (pc 16))))) (PExpr.add (PExpr.add (PExpr.add (psq (PExpr.add (pc 1) p0)) (psq (PExpr.sub (pc 1) p0))) p1) p2))))
      (e2 := (PExpr.mul (pc (-4)) (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (PExpr.mul (pc 48) (psq p1)) (psq p2)) (PExpr.add p1 p2)) (PExpr.mul (PExpr.mul (PExpr.mul (pc 20) p1) p2) (PExpr.add (PExpr.mul (psq p1) (ppow (PExpr.sub (pc 1) p0) 4)) (PExpr.mul (psq p2) (ppow (PExpr.add (pc 1) p0) 4))))) (PExpr.mul (PExpr.mul (PExpr.mul (pc 8) (psq p1)) (psq p2)) (PExpr.add (PExpr.add (PExpr.mul (pc 5) (ppow p0 4)) (PExpr.mul (pc 50) (psq p0))) (pc 17)))) (PExpr.mul (PExpr.mul (PExpr.mul (pc 4) p1) p2) (PExpr.add (PExpr.mul (PExpr.mul p1 (ppow (PExpr.sub (pc 1) p0) 4)) (PExpr.add (PExpr.add (PExpr.mul (pc 25) (psq p0)) (PExpr.mul (pc 2) p0)) (pc 13))) (PExpr.mul (PExpr.mul p2 (ppow (PExpr.add (pc 1) p0) 4)) (PExpr.add (PExpr.sub (PExpr.mul (pc 25) (psq p0)) (PExpr.mul (pc 2) p0)) (pc 13)))))) (PExpr.mul (PExpr.mul (pc 3) (psq p1)) (ppow (PExpr.sub (pc 1) p0) 10))) (PExpr.mul (PExpr.mul (pc 3) (psq p2)) (ppow (PExpr.add (pc 1) p0) 10))) (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p1) p2) (ppow (PExpr.sub (psq p0) (pc 1)) 4)) (PExpr.add (PExpr.mul (pc 3) (psq p0)) (pc 7))))))
      (by decide +kernel)

theorem W_pos (x p q : R) (hp : COrdRing.zero < p) (hq : COrdRing.zero < q) : COrdRing.zero < W x p q := by
  have h1 : W x p q =
      ofIntR 48 * sq p * sq q * (p + q) +
      ofIntR 20 * p * q * (sq p * sq (sq (COrdRing.one - x)) + sq q * sq (sq (COrdRing.one + x))) +
      ofIntR 8 * sq p * sq q * (ofIntR 5 * sq (sq x) + ofIntR 50 * sq x + ofIntR 17) +
      ofIntR 4 * p * q * (p * sq (sq (COrdRing.one - x)) * (ofIntR 24 * sq x + sq (x + COrdRing.one) + ofIntR 12) +
                          q * sq (sq (COrdRing.one + x)) * (ofIntR 24 * sq x + sq (x - COrdRing.one) + ofIntR 12)) +
      ofIntR 3 * sq p * sq (powR (COrdRing.one - x) 5) +
      ofIntR 3 * sq q * sq (powR (COrdRing.one + x) 5) +
      ofIntR 2 * p * q * sq (sq (sq x - COrdRing.one)) * (ofIntR 3 * sq x + ofIntR 7) := by
    unfold W sq
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [x, p, q] (e1 := (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (PExpr.mul (pc 48) (psq p1)) (psq p2)) (PExpr.add p1 p2)) (PExpr.mul (PExpr.mul (PExpr.mul (pc 20) p1) p2) (PExpr.add (PExpr.mul (psq p1) (ppow (PExpr.sub (pc 1) p0) 4)) (PExpr.mul (psq p2) (ppow (PExpr.add (pc 1) p0) 4))))) (PExpr.mul (PExpr.mul (PExpr.mul (pc 8) (psq p1)) (psq p2)) (PExpr.add (PExpr.add (PExpr.mul (pc 5) (ppow p0 4)) (PExpr.mul (pc 50) (psq p0))) (pc 17)))) (PExpr.mul (PExpr.mul (PExpr.mul (pc 4) p1) p2) (PExpr.add (PExpr.mul (PExpr.mul p1 (ppow (PExpr.sub (pc 1) p0) 4)) (PExpr.add (PExpr.add (PExpr.mul (pc 25) (psq p0)) (PExpr.mul (pc 2) p0)) (pc 13))) (PExpr.mul (PExpr.mul p2 (ppow (PExpr.add (pc 1) p0) 4)) (PExpr.add (PExpr.sub (PExpr.mul (pc 25) (psq p0)) (PExpr.mul (pc 2) p0)) (pc 13)))))) (PExpr.mul (PExpr.mul (pc 3) (psq p1)) (ppow (PExpr.sub (pc 1) p0) 10))) (PExpr.mul (PExpr.mul (pc 3) (psq p2)) (ppow (PExpr.add (pc 1) p0) 10))) (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p1) p2) (ppow (PExpr.sub (psq p0) (pc 1)) 4)) (PExpr.add (PExpr.mul (pc 3) (psq p0)) (pc 7))))) (e2 := (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (PExpr.mul (pc 48) (psq p1)) (psq p2)) (PExpr.add p1 p2)) (PExpr.mul (PExpr.mul (PExpr.mul (pc 20) p1) p2) (PExpr.add (PExpr.mul (psq p1) (psq (psq (PExpr.sub (pc 1) p0)))) (PExpr.mul (psq p2) (psq (psq (PExpr.add (pc 1) p0))))))) (PExpr.mul (PExpr.mul (PExpr.mul (pc 8) (psq p1)) (psq p2)) (PExpr.add (PExpr.add (PExpr.mul (pc 5) (psq (psq p0))) (PExpr.mul (pc 50) (psq p0))) (pc 17)))) (PExpr.mul (PExpr.mul (PExpr.mul (pc 4) p1) p2) (PExpr.add (PExpr.mul (PExpr.mul p1 (psq (psq (PExpr.sub (pc 1) p0)))) (PExpr.add (PExpr.add (PExpr.mul (pc 24) (psq p0)) (psq (PExpr.add p0 (pc 1)))) (pc 12))) (PExpr.mul (PExpr.mul p2 (psq (psq (PExpr.add (pc 1) p0)))) (PExpr.add (PExpr.add (PExpr.mul (pc 24) (psq p0)) (psq (PExpr.sub p0 (pc 1)))) (pc 12)))))) (PExpr.mul (PExpr.mul (pc 3) (psq p1)) (psq (ppow (PExpr.sub (pc 1) p0) 5)))) (PExpr.mul (PExpr.mul (pc 3) (psq p2)) (psq (ppow (PExpr.add (pc 1) p0) 5)))) (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) p1) p2) (psq (psq (PExpr.sub (psq p0) (pc 1))))) (PExpr.add (PExpr.mul (pc 3) (psq p0)) (pc 7))))) (by decide +kernel)
  rw [h1]
  have t1 : COrdRing.zero < ofIntR 48 * sq p * sq q * (p + q) :=
    r_mul_pos (r_mul_pos (r_mul_pos (r_ofIntR_nat_pos 48 (by decide)) (r_mul_pos hp hp)) (r_mul_pos hq hq)) (COrdRing.add_pos hp hq)
  have t2 : COrdRing.zero ≤ ofIntR 20 * p * q * (sq p * sq (sq (COrdRing.one - x)) + sq q * sq (sq (COrdRing.one + x))) :=
    COrdRing.mul_nonneg (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 20) (COrdRing.le_of_lt hp)) (COrdRing.le_of_lt hq))
      (COrdRing.add_nonneg (COrdRing.mul_nonneg (COrdRing.sq_nonneg _) (COrdRing.sq_nonneg _))
        (COrdRing.mul_nonneg (COrdRing.sq_nonneg _) (COrdRing.sq_nonneg _)))
  have t3 : COrdRing.zero ≤ ofIntR 8 * sq p * sq q * (ofIntR 5 * sq (sq x) + ofIntR 50 * sq x + ofIntR 17) :=
    COrdRing.mul_nonneg
      (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 8) (COrdRing.sq_nonneg _)) (COrdRing.sq_nonneg _))
      (COrdRing.add_nonneg
        (COrdRing.add_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 5) (COrdRing.sq_nonneg _))
          (COrdRing.mul_nonneg (r_ofIntR_nat_nn 50) (COrdRing.sq_nonneg _)))
        (r_ofIntR_nat_nn 17))
  have t4 : COrdRing.zero ≤ ofIntR 4 * p * q * (p * sq (sq (COrdRing.one - x)) * (ofIntR 24 * sq x + sq (x + COrdRing.one) + ofIntR 12) +
      q * sq (sq (COrdRing.one + x)) * (ofIntR 24 * sq x + sq (x - COrdRing.one) + ofIntR 12)) :=
    COrdRing.mul_nonneg
      (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 4) (COrdRing.le_of_lt hp)) (COrdRing.le_of_lt hq))
      (COrdRing.add_nonneg
        (COrdRing.mul_nonneg (COrdRing.mul_nonneg (COrdRing.le_of_lt hp) (COrdRing.sq_nonneg _))
          (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 24) (COrdRing.sq_nonneg _)) (COrdRing.sq_nonneg _)) (r_ofIntR_nat_nn 12)))
        (COrdRing.mul_nonneg (COrdRing.mul_nonneg (COrdRing.le_of_lt hq) (COrdRing.sq_nonneg _))
          (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 24) (COrdRing.sq_nonneg _)) (COrdRing.sq_nonneg _)) (r_ofIntR_nat_nn 12))))
  have t5 : COrdRing.zero ≤ ofIntR 3 * sq p * sq (powR (COrdRing.one - x) 5) :=
    COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 3) (COrdRing.sq_nonneg _)) (COrdRing.sq_nonneg _)
  have t6 : COrdRing.zero ≤ ofIntR 3 * sq q * sq (powR (COrdRing.one + x) 5) :=
    COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 3) (COrdRing.sq_nonneg _)) (COrdRing.sq_nonneg _)
  have t7 : COrdRing.zero ≤ ofIntR 2 * p * q * sq (sq (sq x - COrdRing.one)) * (ofIntR 3 * sq x + ofIntR 7) :=
    COrdRing.mul_nonneg
      (COrdRing.mul_nonneg (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 2) (COrdRing.le_of_lt hp)) (COrdRing.le_of_lt hq)) (COrdRing.sq_nonneg _))
      (COrdRing.add_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 3) (COrdRing.sq_nonneg _)) (r_ofIntR_nat_nn 7))
  exact r_add_pos_nonneg (r_add_pos_nonneg (r_add_pos_nonneg (r_add_pos_nonneg (r_add_pos_nonneg (r_add_pos_nonneg t1 t2) t3) t4) t5) t6) t7

theorem Phi_on_curve (E n z : R) (hz : ofIntR 4 - ofIntR 9 * z ≠ COrdRing.zero)
    (hE : E * (ofIntR 4 - ofIntR 9 * z) = ofIntR 5 * (ofIntR 4 - ofIntR 15 * z + ofIntR 15 * z * z))
    (hn : ofIntR 4 * n = ofIntR 25 * powR (COrdRing.one - z) 3) :
    Phi E n = COrdRing.zero := by
  have h : ofIntR 16 * ((ofIntR 4 - ofIntR 9 * z) * ((ofIntR 4 - ofIntR 9 * z) * ((ofIntR 4 - ofIntR 9 * z) * Phi E n))) = COrdRing.zero := by
    have e : ofIntR 16 * ((ofIntR 4 - ofIntR 9 * z) * ((ofIntR 4 - ofIntR 9 * z) * ((ofIntR 4 - ofIntR 9 * z) * Phi E n))) =
        ofIntR 16 * ((ofIntR 2916 * n - ofIntR 3125) * powR (E * (ofIntR 4 - ofIntR 9 * z)) 3 +
          (ofIntR 32400 * n - ofIntR 37500) * sq (E * (ofIntR 4 - ofIntR 9 * z)) * (ofIntR 4 - ofIntR 9 * z) +
          (ofIntR 108000 * n - ofIntR 150000) * (E * (ofIntR 4 - ofIntR 9 * z)) * sq (ofIntR 4 - ofIntR 9 * z) +
          (ofIntR 337500 * n - ofIntR 270000 * sq n - ofIntR 200000) * powR (ofIntR 4 - ofIntR 9 * z) 3) := by
      unfold Phi sq
      simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [E, n, z] (e1 := (PExpr.mul (pc 16) (PExpr.mul (PExpr.sub (pc 4) (PExpr.mul (pc 9) p2)) (PExpr.mul (PExpr.sub (pc 4) (PExpr.mul (pc 9) p2)) (PExpr.mul (PExpr.sub (pc 4) (PExpr.mul (pc 9) p2)) (PExpr.sub (PExpr.add (PExpr.add (PExpr.sub (PExpr.add (PExpr.mul (PExpr.mul (pc 2916) p1) (ppow p0 3)) (PExpr.mul (PExpr.mul (pc 32400) p1) (psq p0))) (PExpr.mul (pc 270000) (psq p1))) (PExpr.mul (PExpr.mul (pc 108000) p1) p0)) (PExpr.mul (pc 337500) p1)) (PExpr.mul (pc 3125) (ppow (PExpr.add p0 (pc 4)) 3)))))))) (e2 := (PExpr.mul (pc 16) (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.sub (PExpr.mul (pc 2916) p1) (pc 3125)) (ppow (PExpr.mul p0 (PExpr.sub (pc 4) (PExpr.mul (pc 9) p2))) 3)) (PExpr.mul (PExpr.mul (PExpr.sub (PExpr.mul (pc 32400) p1) (pc 37500)) (psq (PExpr.mul p0 (PExpr.sub (pc 4) (PExpr.mul (pc 9) p2))))) (PExpr.sub (pc 4) (PExpr.mul (pc 9) p2)))) (PExpr.mul (PExpr.mul (PExpr.sub (PExpr.mul (pc 108000) p1) (pc 150000)) (PExpr.mul p0 (PExpr.sub (pc 4) (PExpr.mul (pc 9) p2)))) (psq (PExpr.sub (pc 4) (PExpr.mul (pc 9) p2))))) (PExpr.mul (PExpr.sub (PExpr.sub (PExpr.mul (pc 337500) p1) (PExpr.mul (pc 270000) (psq p1))) (pc 200000)) (ppow (PExpr.sub (pc 4) (PExpr.mul (pc 9) p2)) 3))))) (by decide +kernel)
    rw [e, hE]
    have e3 : ofIntR 16 * ((ofIntR 2916 * n - ofIntR 3125) * powR (ofIntR 5 * (ofIntR 4 - ofIntR 15 * z + ofIntR 15 * z * z)) 3 +
          (ofIntR 32400 * n - ofIntR 37500) * sq (ofIntR 5 * (ofIntR 4 - ofIntR 15 * z + ofIntR 15 * z * z)) * (ofIntR 4 - ofIntR 9 * z) +
          (ofIntR 108000 * n - ofIntR 150000) * (ofIntR 5 * (ofIntR 4 - ofIntR 15 * z + ofIntR 15 * z * z)) * sq (ofIntR 4 - ofIntR 9 * z) +
          (ofIntR 337500 * n - ofIntR 270000 * sq n - ofIntR 200000) * powR (ofIntR 4 - ofIntR 9 * z) 3) =
        ofIntR 4 * ((ofIntR 2916 * (ofIntR 4 * n) - ofIntR 12500) * powR (ofIntR 5 * (ofIntR 4 - ofIntR 15 * z + ofIntR 15 * z * z)) 3 +
          (ofIntR 32400 * (ofIntR 4 * n) - ofIntR 150000) * sq (ofIntR 5 * (ofIntR 4 - ofIntR 15 * z + ofIntR 15 * z * z)) * (ofIntR 4 - ofIntR 9 * z) +
          (ofIntR 108000 * (ofIntR 4 * n) - ofIntR 600000) * (ofIntR 5 * (ofIntR 4 - ofIntR 15 * z + ofIntR 15 * z * z)) * sq (ofIntR 4 - ofIntR 9 * z) +
          (ofIntR 337500 * (ofIntR 4 * n) - ofIntR 67500 * sq (ofIntR 4 * n) - ofIntR 800000) * powR (ofIntR 4 - ofIntR 9 * z) 3) := by
      simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [n, z]
        (e1 := (PExpr.mul (pc 16) (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.sub (PExpr.mul (pc 2916) p0) (pc 3125)) (ppow (PExpr.mul (pc 5) (PExpr.add (PExpr.sub (pc 4) (PExpr.mul (pc 15) p1)) (PExpr.mul (PExpr.mul (pc 15) p1) p1))) 3)) (PExpr.mul (PExpr.mul (PExpr.sub (PExpr.mul (pc 32400) p0) (pc 37500)) (psq (PExpr.mul (pc 5) (PExpr.add (PExpr.sub (pc 4) (PExpr.mul (pc 15) p1)) (PExpr.mul (PExpr.mul (pc 15) p1) p1))))) (PExpr.sub (pc 4) (PExpr.mul (pc 9) p1)))) (PExpr.mul (PExpr.mul (PExpr.sub (PExpr.mul (pc 108000) p0) (pc 150000)) (PExpr.mul (pc 5) (PExpr.add (PExpr.sub (pc 4) (PExpr.mul (pc 15) p1)) (PExpr.mul (PExpr.mul (pc 15) p1) p1)))) (psq (PExpr.sub (pc 4) (PExpr.mul (pc 9) p1))))) (PExpr.mul (PExpr.sub (PExpr.sub (PExpr.mul (pc 337500) p0) (PExpr.mul (pc 270000) (psq p0))) (pc 200000)) (ppow (PExpr.sub (pc 4) (PExpr.mul (pc 9) p1)) 3)))))
        (e2 := (PExpr.mul (pc 4) (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.sub (PExpr.mul (pc 2916) (PExpr.mul (pc 4) p0)) (pc 12500)) (ppow (PExpr.mul (pc 5) (PExpr.add (PExpr.sub (pc 4) (PExpr.mul (pc 15) p1)) (PExpr.mul (PExpr.mul (pc 15) p1) p1))) 3)) (PExpr.mul (PExpr.mul (PExpr.sub (PExpr.mul (pc 32400) (PExpr.mul (pc 4) p0)) (pc 150000)) (psq (PExpr.mul (pc 5) (PExpr.add (PExpr.sub (pc 4) (PExpr.mul (pc 15) p1)) (PExpr.mul (PExpr.mul (pc 15) p1) p1))))) (PExpr.sub (pc 4) (PExpr.mul (pc 9) p1)))) (PExpr.mul (PExpr.mul (PExpr.sub (PExpr.mul (pc 108000) (PExpr.mul (pc 4) p0)) (pc 600000)) (PExpr.mul (pc 5) (PExpr.add (PExpr.sub (pc 4) (PExpr.mul (pc 15) p1)) (PExpr.mul (PExpr.mul (pc 15) p1) p1)))) (psq (PExpr.sub (pc 4) (PExpr.mul (pc 9) p1))))) (PExpr.mul (PExpr.sub (PExpr.sub (PExpr.mul (pc 337500) (PExpr.mul (pc 4) p0)) (PExpr.mul (pc 67500) (psq (PExpr.mul (pc 4) p0)))) (pc 800000)) (ppow (PExpr.sub (pc 4) (PExpr.mul (pc 9) p1)) 3)))))
        (by decide +kernel)
    rw [e3, hn]
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [z]
      (e1 := (PExpr.mul (pc 4) (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.sub (PExpr.mul (pc 2916) (PExpr.mul (pc 25) (ppow (PExpr.sub (pc 1) p0) 3))) (pc 12500)) (ppow (PExpr.mul (pc 5) (PExpr.add (PExpr.sub (pc 4) (PExpr.mul (pc 15) p0)) (PExpr.mul (PExpr.mul (pc 15) p0) p0))) 3)) (PExpr.mul (PExpr.mul (PExpr.sub (PExpr.mul (pc 32400) (PExpr.mul (pc 25) (ppow (PExpr.sub (pc 1) p0) 3))) (pc 150000)) (psq (PExpr.mul (pc 5) (PExpr.add (PExpr.sub (pc 4) (PExpr.mul (pc 15) p0)) (PExpr.mul (PExpr.mul (pc 15) p0) p0))))) (PExpr.sub (pc 4) (PExpr.mul (pc 9) p0)))) (PExpr.mul (PExpr.mul (PExpr.sub (PExpr.mul (pc 108000) (PExpr.mul (pc 25) (ppow (PExpr.sub (pc 1) p0) 3))) (pc 600000)) (PExpr.mul (pc 5) (PExpr.add (PExpr.sub (pc 4) (PExpr.mul (pc 15) p0)) (PExpr.mul (PExpr.mul (pc 15) p0) p0)))) (psq (PExpr.sub (pc 4) (PExpr.mul (pc 9) p0))))) (PExpr.mul (PExpr.sub (PExpr.sub (PExpr.mul (pc 337500) (PExpr.mul (pc 25) (ppow (PExpr.sub (pc 1) p0) 3))) (PExpr.mul (pc 67500) (psq (PExpr.mul (pc 25) (ppow (PExpr.sub (pc 1) p0) 3))))) (pc 800000)) (ppow (PExpr.sub (pc 4) (PExpr.mul (pc 9) p0)) 3)))))
      (e2 := pc 0)
      (by decide +kernel)
  have h1 := r_eq_zero_of_mul_eq_zero (r_ne_of_pos (r_ofIntR_nat_pos 16 (by decide))) h
  exact r_eq_zero_of_mul_eq_zero hz (r_eq_zero_of_mul_eq_zero hz (r_eq_zero_of_mul_eq_zero hz h1))

def trial47 (w : R) : R :=
  ofIntR 235 * powR w 3 * (ofIntR 5 * sq w - COrdRing.one) * sq (ofIntR 961 + ofIntR 36 * sq (ofIntR 5 - sq w)) -
  ofIntR 96100 * powR (sq w + COrdRing.one) 3 * ofIntR 36 * sq (ofIntR 5 - sq w) * (ofIntR 5 * sq w - COrdRing.one) -
  ofIntR 500 * (ofIntR 5 - sq w) * (ofIntR 961 + ofIntR 36 * sq (ofIntR 5 - sq w)) *
    sq (ofIntR 31 * powR w 3 - ofIntR 6 * (ofIntR 5 * sq w - COrdRing.one))

def R_scaled (u : R) : R := ofIntR (295558065121645141683385) + ofIntR (2433018548462906540176859) * powR u 1 + ofIntR (7129052871597251571429375) * powR u 2 + ofIntR (9434157762879406935102231) * powR u 3 + ofIntR (4881436896453292352498724) * powR u 4 + ofIntR (-965769735537900819103032) * powR u 5 + ofIntR (-2140019438528473476195780) * powR u 6 + ofIntR (-823758904098515508818760) * powR u 7 + ofIntR (-82954886400432299444256) * powR u 8 + ofIntR (19869874632758502494064) * powR u 9 + ofIntR (5580845334511756536240) * powR u 10 + ofIntR (397903049444165456880) * powR u 11

theorem trial_split (u : R) :
    ofIntR (1987163574351771933) * trial47 (COrdRing.one + u) =
    ofIntR (5) * sq (ofIntR 39 * u - ofIntR 20) * R_scaled u +
    (ofIntR (2421133489927788610810780) + ofIntR (2192010434066814210168410) * u) := by
  unfold trial47 R_scaled sq
  simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [u] (e1 := (PExpr.mul (pc 1987163574351771933) (PExpr.sub (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.mul (pc 235) (ppow (PExpr.add (pc 1) p0) 3)) (PExpr.sub (PExpr.mul (pc 5) (psq (PExpr.add (pc 1) p0))) (pc 1))) (psq (PExpr.add (pc 961) (PExpr.mul (pc 36) (psq (PExpr.sub (pc 5) (psq (PExpr.add (pc 1) p0)))))))) (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (pc 96100) (ppow (PExpr.add (psq (PExpr.add (pc 1) p0)) (pc 1)) 3)) (pc 36)) (psq (PExpr.sub (pc 5) (psq (PExpr.add (pc 1) p0))))) (PExpr.sub (PExpr.mul (pc 5) (psq (PExpr.add (pc 1) p0))) (pc 1)))) (PExpr.mul (PExpr.mul (PExpr.mul (pc 500) (PExpr.sub (pc 5) (psq (PExpr.add (pc 1) p0)))) (PExpr.add (pc 961) (PExpr.mul (pc 36) (psq (PExpr.sub (pc 5) (psq (PExpr.add (pc 1) p0))))))) (psq (PExpr.sub (PExpr.mul (pc 31) (ppow (PExpr.add (pc 1) p0) 3)) (PExpr.mul (pc 6) (PExpr.sub (PExpr.mul (pc 5) (psq (PExpr.add (pc 1) p0))) (pc 1))))))))) (e2 := (PExpr.add (PExpr.mul (PExpr.mul (pc 5) (psq (PExpr.sub (PExpr.mul (pc 39) p0) (pc 20)))) (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (pc 295558065121645141683385) (PExpr.mul (pc 2433018548462906540176859) (ppow p0 1))) (PExpr.mul (pc 7129052871597251571429375) (ppow p0 2))) (PExpr.mul (pc 9434157762879406935102231) (ppow p0 3))) (PExpr.mul (pc 4881436896453292352498724) (ppow p0 4))) (PExpr.mul (pc (-965769735537900819103032)) (ppow p0 5))) (PExpr.mul (pc (-2140019438528473476195780)) (ppow p0 6))) (PExpr.mul (pc (-823758904098515508818760)) (ppow p0 7))) (PExpr.mul (pc (-82954886400432299444256)) (ppow p0 8))) (PExpr.mul (pc 19869874632758502494064) (ppow p0 9))) (PExpr.mul (pc 5580845334511756536240) (ppow p0 10))) (PExpr.mul (pc 397903049444165456880) (ppow p0 11)))) (PExpr.add (pc 2421133489927788610810780) (PExpr.mul (pc 2192010434066814210168410) p0)))) (by decide +kernel)

theorem R_nonneg (u : R) (h0 : COrdRing.zero ≤ u) (h1 : ofIntR 4 * u ≤ ofIntR 5) :
    COrdRing.zero ≤ R_scaled u := by
  have hs : COrdRing.zero ≤ ofIntR 4 * u := COrdRing.mul_nonneg (r_ofIntR_nat_nn 4) h0
  have ht : COrdRing.zero ≤ ofIntR 5 - ofIntR 4 * u := (COrdRing.le_iff_sub_nonneg).mp h1
  have hbern : ofIntR (204800000000000) * R_scaled u = ofIntR (1239660374771976704343188439040) * powR (ofIntR 5 - ofIntR 4 * u) 11 + ofIntR (26392288409856947189137523343360) * powR (ofIntR 4 * u) 1 * powR (ofIntR 5 - ofIntR 4 * u) 10 + ofIntR (242462524385410501051019421286400) * powR (ofIntR 4 * u) 2 * powR (ofIntR 5 - ofIntR 4 * u) 9 + ofIntR (1276338323256016143776969809920000) * powR (ofIntR 4 * u) 3 * powR (ofIntR 5 - ofIntR 4 * u) 8 + ofIntR (4290028307501114176331896863129600) * powR (ofIntR 4 * u) 4 * powR (ofIntR 5 - ofIntR 4 * u) 7 + ofIntR (9677557824173638494056909099335680) * powR (ofIntR 4 * u) 5 * powR (ofIntR 5 - ofIntR 4 * u) 6 + ofIntR (14943313792416456059090453087416320) * powR (ofIntR 4 * u) 6 * powR (ofIntR 5 - ofIntR 4 * u) 5 + ofIntR (15761019986180115216793576627046400) * powR (ofIntR 4 * u) 7 * powR (ofIntR 5 - ofIntR 4 * u) 4 + ofIntR (11079658570637542648010015687424000) * powR (ofIntR 4 * u) 8 * powR (ofIntR 5 - ofIntR 4 * u) 3 + ofIntR (4905547916372813336801486612089600) * powR (ofIntR 4 * u) 9 * powR (ofIntR 5 - ofIntR 4 * u) 2 + ofIntR (1213828384331602765703024510504640) * powR (ofIntR 4 * u) 10 * powR (ofIntR 5 - ofIntR 4 * u) 1 + ofIntR (123694330114294129164122305214960) * powR (ofIntR 4 * u) 11 := by
    unfold R_scaled
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [u] (e1 := (PExpr.mul (pc 204800000000000) (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (pc 295558065121645141683385) (PExpr.mul (pc 2433018548462906540176859) (ppow p0 1))) (PExpr.mul (pc 7129052871597251571429375) (ppow p0 2))) (PExpr.mul (pc 9434157762879406935102231) (ppow p0 3))) (PExpr.mul (pc 4881436896453292352498724) (ppow p0 4))) (PExpr.mul (pc (-965769735537900819103032)) (ppow p0 5))) (PExpr.mul (pc (-2140019438528473476195780)) (ppow p0 6))) (PExpr.mul (pc (-823758904098515508818760)) (ppow p0 7))) (PExpr.mul (pc (-82954886400432299444256)) (ppow p0 8))) (PExpr.mul (pc 19869874632758502494064) (ppow p0 9))) (PExpr.mul (pc 5580845334511756536240) (ppow p0 10))) (PExpr.mul (pc 397903049444165456880) (ppow p0 11))))) (e2 := (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (pc 1239660374771976704343188439040) (ppow (PExpr.sub (pc 5) (PExpr.mul (pc 4) p0)) 11)) (PExpr.mul (PExpr.mul (pc 26392288409856947189137523343360) (ppow (PExpr.mul (pc 4) p0) 1)) (ppow (PExpr.sub (pc 5) (PExpr.mul (pc 4) p0)) 10))) (PExpr.mul (PExpr.mul (pc 242462524385410501051019421286400) (ppow (PExpr.mul (pc 4) p0) 2)) (ppow (PExpr.sub (pc 5) (PExpr.mul (pc 4) p0)) 9))) (PExpr.mul (PExpr.mul (pc 1276338323256016143776969809920000) (ppow (PExpr.mul (pc 4) p0) 3)) (ppow (PExpr.sub (pc 5) (PExpr.mul (pc 4) p0)) 8))) (PExpr.mul (PExpr.mul (pc 4290028307501114176331896863129600) (ppow (PExpr.mul (pc 4) p0) 4)) (ppow (PExpr.sub (pc 5) (PExpr.mul (pc 4) p0)) 7))) (PExpr.mul (PExpr.mul (pc 9677557824173638494056909099335680) (ppow (PExpr.mul (pc 4) p0) 5)) (ppow (PExpr.sub (pc 5) (PExpr.mul (pc 4) p0)) 6))) (PExpr.mul (PExpr.mul (pc 14943313792416456059090453087416320) (ppow (PExpr.mul (pc 4) p0) 6)) (ppow (PExpr.sub (pc 5) (PExpr.mul (pc 4) p0)) 5))) (PExpr.mul (PExpr.mul (pc 15761019986180115216793576627046400) (ppow (PExpr.mul (pc 4) p0) 7)) (ppow (PExpr.sub (pc 5) (PExpr.mul (pc 4) p0)) 4))) (PExpr.mul (PExpr.mul (pc 11079658570637542648010015687424000) (ppow (PExpr.mul (pc 4) p0) 8)) (ppow (PExpr.sub (pc 5) (PExpr.mul (pc 4) p0)) 3))) (PExpr.mul (PExpr.mul (pc 4905547916372813336801486612089600) (ppow (PExpr.mul (pc 4) p0) 9)) (ppow (PExpr.sub (pc 5) (PExpr.mul (pc 4) p0)) 2))) (PExpr.mul (PExpr.mul (pc 1213828384331602765703024510504640) (ppow (PExpr.mul (pc 4) p0) 10)) (ppow (PExpr.sub (pc 5) (PExpr.mul (pc 4) p0)) 1))) (PExpr.mul (pc 123694330114294129164122305214960) (ppow (PExpr.mul (pc 4) p0) 11)))) (by decide +kernel)
  have hpos : COrdRing.zero ≤ ofIntR (204800000000000) * R_scaled u := by
    rw [hbern]
    exact COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 1239660374771976704343188439040) (r_pow_nn ht 11)) (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 26392288409856947189137523343360) (r_pow_nn hs 1)) (r_pow_nn ht 10))) (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 242462524385410501051019421286400) (r_pow_nn hs 2)) (r_pow_nn ht 9))) (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 1276338323256016143776969809920000) (r_pow_nn hs 3)) (r_pow_nn ht 8))) (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 4290028307501114176331896863129600) (r_pow_nn hs 4)) (r_pow_nn ht 7))) (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 9677557824173638494056909099335680) (r_pow_nn hs 5)) (r_pow_nn ht 6))) (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 14943313792416456059090453087416320) (r_pow_nn hs 6)) (r_pow_nn ht 5))) (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 15761019986180115216793576627046400) (r_pow_nn hs 7)) (r_pow_nn ht 4))) (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 11079658570637542648010015687424000) (r_pow_nn hs 8)) (r_pow_nn ht 3))) (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 4905547916372813336801486612089600) (r_pow_nn hs 9)) (r_pow_nn ht 2))) (COrdRing.mul_nonneg (COrdRing.mul_nonneg (r_ofIntR_nat_nn 1213828384331602765703024510504640) (r_pow_nn hs 10)) (r_pow_nn ht 1))) (COrdRing.mul_nonneg (r_ofIntR_nat_nn 123694330114294129164122305214960) (r_pow_nn hs 11))
  exact r_nonneg_of_mul_nonneg_left (r_ofIntR_nat_pos (204800000000000) (by decide)) hpos

theorem gram_upper (w : R) (h1 : COrdRing.one ≤ w) (h5 : w * w < ofIntR 5) :
    COrdRing.zero < trial47 w := by
  have hb : ofIntR 4 * w ≤ ofIntR 9 := by
    rcases COrdRing.le_or_gt (ofIntR 4 * w) (ofIntR 9) with hle | hgt
    · exact hle
    · exfalso
      have hd1 : COrdRing.zero < ofIntR 4 * w - ofIntR 9 := (COrdRing.lt_iff_sub_pos).mp hgt
      have hd2 : COrdRing.zero < ofIntR 4 * w + ofIntR 9 :=
        COrdRing.add_pos (r_mul_pos (r_ofIntR_nat_pos 4 (by decide)) (r_lt_of_lt_of_le COrdRing.zero_lt_one h1))
          (r_ofIntR_nat_pos 9 (by decide))
      have hprod : COrdRing.zero < (ofIntR 4 * w - ofIntR 9) * (ofIntR 4 * w + ofIntR 9) := r_mul_pos hd1 hd2
      have h16 : COrdRing.zero < ofIntR 16 * (w * w) - ofIntR 81 := by
        have e : ofIntR 16 * (w * w) - ofIntR 81 = (ofIntR 4 * w - ofIntR 9) * (ofIntR 4 * w + ofIntR 9) := by
          simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [w] (e1 := (PExpr.sub (PExpr.mul (pc 16) (PExpr.mul p0 p0)) (pc 81))) (e2 := (PExpr.mul (PExpr.sub (PExpr.mul (pc 4) p0) (pc 9)) (PExpr.add (PExpr.mul (pc 4) p0) (pc 9)))) (by decide)
        rwa [e]
      have h16le : ofIntR 16 * (w * w) ≤ ofIntR 80 := by
        have := COrdRing.mul_le_mul_left (show COrdRing.zero ≤ (ofIntR 16 : R) from r_ofIntR_nat_nn 16) (COrdRing.le_of_lt h5)
        rwa [show ofIntR 16 * ofIntR 5 = (ofIntR 80 : R) from (by simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [] (e1 := (PExpr.mul (pc 16) (pc 5))) (e2 := (pc 80)) (by decide))] at this
      have hbad : ofIntR 81 < ofIntR 80 := r_lt_of_lt_of_le ((COrdRing.lt_iff_sub_pos).mpr h16) h16le
      exact COrdRing.not_lt_of_le (by
        apply (COrdRing.le_iff_sub_nonneg).mpr
        have : ofIntR 81 - ofIntR 80 = (ofIntR 1 : R) := (by simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [] (e1 := (PExpr.sub (pc 81) (pc 80))) (e2 := (pc 1)) (by decide))
        rw [this]; exact r_ofIntR_nat_nn 1) hbad
  have e := trial_split (w - COrdRing.one)
  have ew : COrdRing.one + (w - COrdRing.one) = w := (by simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [w] (e1 := (PExpr.add (pc 1) (PExpr.sub p0 (pc 1)))) (e2 := p0) (by decide))
  rw [ew] at e
  have hu0 : COrdRing.zero ≤ w - COrdRing.one := (COrdRing.le_iff_sub_nonneg).mp h1
  have hu1 : ofIntR 4 * (w - COrdRing.one) ≤ ofIntR 5 := by
    apply (COrdRing.le_iff_sub_nonneg).mpr
    have ex : ofIntR 5 - ofIntR 4 * (w - COrdRing.one) = ofIntR 9 - ofIntR 4 * w := by
      simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [w] (e1 := (PExpr.sub (pc 5) (PExpr.mul (pc 4) (PExpr.sub p0 (pc 1))))) (e2 := (PExpr.sub (pc 9) (PExpr.mul (pc 4) p0))) (by decide)
    rw [ex]; exact (COrdRing.le_iff_sub_nonneg).mp hb
  have hterm : COrdRing.zero ≤ ofIntR (5) * sq (ofIntR 39 * (w - COrdRing.one) - ofIntR 20) * R_scaled (w - COrdRing.one) :=
    COrdRing.mul_nonneg
      (COrdRing.mul_nonneg (r_ofIntR_nat_nn 5) (COrdRing.sq_nonneg _))
      (R_nonneg (w - COrdRing.one) hu0 hu1)
  have hlin : COrdRing.zero < ofIntR (2421133489927788610810780) + ofIntR (2192010434066814210168410) * (w - COrdRing.one) :=
    r_add_pos_nonneg (r_ofIntR_nat_pos 2421133489927788610810780 (by decide))
      (COrdRing.mul_nonneg (r_ofIntR_nat_nn 2192010434066814210168410) hu0)
  have hpos : COrdRing.zero < ofIntR (1987163574351771933) * trial47 w := by
    rw [e]; exact r_add_nonneg_pos hterm hlin
  exact r_pos_of_mul_pos_left (r_ofIntR_nat_pos (1987163574351771933) (by decide)) hpos

theorem gram_lower (y : R) :
    ofIntR (141060450782522499571906871442750000) * sq (COrdRing.one + sq y) <
    ofIntR (610929376452270423910217310812500000) * sq y + ofIntR (3082864339561357222205937500000) * sq (ofIntR 297 - ofIntR 328 * y) * (COrdRing.one + sq y) := by
  apply (COrdRing.lt_iff_sub_pos).mpr
  have heq :
      (ofIntR (610929376452270423910217310812500000) * sq y + ofIntR (3082864339561357222205937500000) * sq (ofIntR 297 - ofIntR 328 * y) * (COrdRing.one + sq y)) -
      ofIntR (141060450782522499571906871442750000) * sq (COrdRing.one + sq y) =
      ofIntR (214574924416323509) * sq (ofIntR (942495500) * sq y + ofIntR (-1485000000) * y + ofIntR (525912489)) +
      ofIntR (9000) * sq (ofIntR (5233534741861549) * y + ofIntR (-2818184069415000)) +
      ofIntR (48497377695330788747597731530411) := by
    unfold sq
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [y] (e1 := (PExpr.sub (PExpr.add (PExpr.mul (pc 610929376452270423910217310812500000) (psq p0)) (PExpr.mul (PExpr.mul (pc 3082864339561357222205937500000) (psq (PExpr.sub (pc 297) (PExpr.mul (pc 328) p0)))) (PExpr.add (pc 1) (psq p0)))) (PExpr.mul (pc 141060450782522499571906871442750000) (psq (PExpr.add (pc 1) (psq p0)))))) (e2 := (PExpr.add (PExpr.add (PExpr.mul (pc 214574924416323509) (psq (PExpr.add (PExpr.add (PExpr.mul (pc 942495500) (psq p0)) (PExpr.mul (pc (-1485000000)) p0)) (pc 525912489)))) (PExpr.mul (pc 9000) (psq (PExpr.add (PExpr.mul (pc 5233534741861549) p0) (pc (-2818184069415000)))))) (pc 48497377695330788747597731530411))) (by decide +kernel)
  rw [heq]
  exact r_add_nonneg_pos
    (COrdRing.add_nonneg
      (COrdRing.mul_nonneg (r_ofIntR_nat_nn 214574924416323509) (COrdRing.sq_nonneg _))
      (COrdRing.mul_nonneg (r_ofIntR_nat_nn 9000) (COrdRing.sq_nonneg _)))
    (r_ofIntR_nat_pos 48497377695330788747597731530411 (by decide))

/-! ## 3. Orthogonal-pair peak threshold (`Gap`, 6 public theorems) -/

def low (A s u v y : R) : R := u + v + A + s - y

theorem central (A s u v y : R) (hy : y * y = ofIntR 4 * A * u + s * s) :
    ofIntR 4 * A * (low A s u v y - A - v) = sq (y - s) + ofIntR 2 * (s - ofIntR 2 * A) * (y - s) := by
  unfold low sq
  have e : ofIntR 4 * A * (u + v + A + s - y - A - v) =
      (ofIntR 4 * A * u + s * s) - s * s + ofIntR 4 * A * (s - y) := by
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [A, s, u, v, y] (e1 := (PExpr.mul (PExpr.mul (pc 4) p0) (PExpr.sub (PExpr.sub (PExpr.sub (PExpr.add (PExpr.add (PExpr.add p2 p3) p0) p1) p4) p0) p3))) (e2 := (PExpr.add (PExpr.sub (PExpr.add (PExpr.mul (PExpr.mul (pc 4) p0) p2) (PExpr.mul p1 p1)) (PExpr.mul p1 p1)) (PExpr.mul (PExpr.mul (pc 4) p0) (PExpr.sub p1 p4)))) (by decide)
  rw [e, ← hy]
  simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, sq, powR,
    List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero,
    r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using
    poly_eq_of_norm [A, s, y]
      (e1 := PExpr.add (PExpr.sub (PExpr.mul p2 p2) (PExpr.mul p1 p1))
        (PExpr.mul (PExpr.mul (pc 4) p0) (PExpr.sub p1 p2)))
      (e2 := PExpr.add (psq (PExpr.sub p2 p1))
        (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p1 (PExpr.mul (pc 2) p0))) (PExpr.sub p2 p1)))
      (by decide)

theorem split (A s u v y : R) (hy : y * y = ofIntR 4 * A * u + s * s) :
    ofIntR 4 * A * (low A s u v y - s - v) + s * s = sq (y - ofIntR 2 * A) := by
  unfold low sq
  have e : ofIntR 4 * A * (u + v + A + s - y - s - v) + s * s =
      (ofIntR 4 * A * u + s * s) + ofIntR 4 * A * (A - y) := by
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [A, s, u, v, y] (e1 := (PExpr.add (PExpr.mul (PExpr.mul (pc 4) p0) (PExpr.sub (PExpr.sub (PExpr.sub (PExpr.add (PExpr.add (PExpr.add p2 p3) p0) p1) p4) p1) p3)) (PExpr.mul p1 p1))) (e2 := (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (pc 4) p0) p2) (PExpr.mul p1 p1)) (PExpr.mul (PExpr.mul (pc 4) p0) (PExpr.sub p0 p4)))) (by decide)
  rw [e, ← hy]
  simpa only [PExpr.eval, psq, ppow, pc, p0, p1, sq, powR,
    List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero,
    r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using
    poly_eq_of_norm [A, y]
      (e1 := PExpr.add (PExpr.mul p1 p1)
        (PExpr.mul (PExpr.mul (pc 4) p0) (PExpr.sub p0 p1)))
      (e2 := psq (PExpr.sub p1 (PExpr.mul (pc 2) p0)))
      (by decide)

theorem central_bound (A s u v y : R) (hy : y * y = ofIntR 4 * A * u + s * s)
    (hA : COrdRing.zero < A) (hs : ofIntR 2 * A ≤ s) (hr : s ≤ y) (hv : COrdRing.zero ≤ v) :
    A ≤ low A s u v y := by
  have heq := central A s u v y hy
  have h4A : COrdRing.zero < ofIntR 4 * A := r_mul_pos (r_ofIntR_nat_pos 4 (by decide)) hA
  have hnn : COrdRing.zero ≤ ofIntR 4 * A * (low A s u v y - A - v) := by
    rw [heq]
    exact COrdRing.add_nonneg (COrdRing.sq_nonneg _)
      (COrdRing.mul_nonneg
        (COrdRing.mul_nonneg (r_ofIntR_nat_nn 2) ((COrdRing.le_iff_sub_nonneg).mp hs))
        ((COrdRing.le_iff_sub_nonneg).mp hr))
  have hvnn := COrdRing.mul_nonneg (COrdRing.le_of_lt h4A) hv
  have hsum : COrdRing.zero ≤ ofIntR 4 * A * (low A s u v y - A) := by
    have e : ofIntR 4 * A * (low A s u v y - A) =
        ofIntR 4 * A * (low A s u v y - A - v) + ofIntR 4 * A * v := by
      simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [A, low A s u v y, v] (e1 := (PExpr.mul (PExpr.mul (pc 4) p0) (PExpr.sub p1 p0))) (e2 := (PExpr.add (PExpr.mul (PExpr.mul (pc 4) p0) (PExpr.sub (PExpr.sub p1 p0) p2)) (PExpr.mul (PExpr.mul (pc 4) p0) p2))) (by decide)
    rw [e]; exact COrdRing.add_nonneg hnn hvnn
  exact (COrdRing.le_iff_sub_nonneg).mpr (r_nonneg_of_mul_nonneg_left h4A hsum)

theorem split_bound (A s u v y : R) (hy : y * y = ofIntR 4 * A * u + s * s)
    (hA : COrdRing.zero < A) (hv : COrdRing.zero ≤ v) :
    ofIntR 4 * A * s - s * s ≤ ofIntR 4 * A * low A s u v y := by
  have heq := split A s u v y hy
  have h4A : COrdRing.zero < ofIntR 4 * A := r_mul_pos (r_ofIntR_nat_pos 4 (by decide)) hA
  have hsq : COrdRing.zero ≤ sq (y - ofIntR 2 * A) := COrdRing.sq_nonneg _
  rw [← heq] at hsq
  apply (COrdRing.le_iff_sub_nonneg).mpr
  have e : ofIntR 4 * A * low A s u v y - (ofIntR 4 * A * s - s * s) =
      (ofIntR 4 * A * (low A s u v y - s - v) + s * s) + ofIntR 4 * A * v := by
    simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [A, s, low A s u v y, v] (e1 := (PExpr.sub (PExpr.mul (PExpr.mul (pc 4) p0) p2) (PExpr.sub (PExpr.mul (PExpr.mul (pc 4) p0) p1) (PExpr.mul p1 p1)))) (e2 := (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (pc 4) p0) (PExpr.sub (PExpr.sub p2 p1) p3)) (PExpr.mul p1 p1)) (PExpr.mul (PExpr.mul (pc 4) p0) p3))) (by decide)
  rw [e]
  exact COrdRing.add_nonneg hsq (COrdRing.mul_nonneg (COrdRing.le_of_lt h4A) hv)

theorem peak_threshold (A s g : R) (hA : COrdRing.zero < A) (hs : COrdRing.zero < s)
    (hc : ofIntR 2 * A ≤ s → g = A)
    (hd : s < ofIntR 2 * A → ofIntR 4 * A * g = ofIntR 4 * A * s - s * s) :
    (ofIntR 2 * s < ofIntR 5 * g ↔ ofIntR 2 * s < ofIntR 5 * A) := by
  rcases COrdRing.le_or_gt (ofIntR 2 * A) s with h | hlt
  · rw [hc h]
  · have hg := hd hlt
    have h2A : COrdRing.zero < ofIntR 2 * A := r_mul_pos (r_ofIntR_nat_pos 2 (by decide)) hA
    have h2g : s ≤ ofIntR 2 * g := by
      apply (COrdRing.le_iff_sub_nonneg).mpr
      refine r_nonneg_of_mul_nonneg_left h2A ?_
      have e : ofIntR 2 * A * (ofIntR 2 * g - s) =
          ofIntR 4 * A * g - ofIntR 2 * A * s := by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [A, g, s] (e1 := (PExpr.mul (PExpr.mul (pc 2) p0) (PExpr.sub (PExpr.mul (pc 2) p1) p2))) (e2 := (PExpr.sub (PExpr.mul (PExpr.mul (pc 4) p0) p1) (PExpr.mul (PExpr.mul (pc 2) p0) p2))) (by decide)
      rw [e, hg]
      have e2 : ofIntR 4 * A * s - s * s - ofIntR 2 * A * s = s * (ofIntR 2 * A - s) := by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [A, s] (e1 := (PExpr.sub (PExpr.sub (PExpr.mul (PExpr.mul (pc 4) p0) p1) (PExpr.mul p1 p1)) (PExpr.mul (PExpr.mul (pc 2) p0) p1))) (e2 := (PExpr.mul p1 (PExpr.sub (PExpr.mul (pc 2) p0) p1))) (by decide)
      rw [e2]
      exact COrdRing.mul_nonneg (COrdRing.le_of_lt hs) (COrdRing.le_of_lt ((COrdRing.lt_iff_sub_pos).mp hlt))
    constructor
    · intro _
      apply (COrdRing.lt_iff_sub_pos).mpr
      have e : ofIntR 5 * A - ofIntR 2 * s =
          ofIntR 2 * (ofIntR 2 * A - s) + A := by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [A, s] (e1 := (PExpr.sub (PExpr.mul (pc 5) p0) (PExpr.mul (pc 2) p1))) (e2 := (PExpr.add (PExpr.mul (pc 2) (PExpr.sub (PExpr.mul (pc 2) p0) p1)) p0)) (by decide)
      rw [e]
      exact r_add_nonneg_pos
        (COrdRing.mul_nonneg (r_ofIntR_nat_nn 2) (COrdRing.le_of_lt ((COrdRing.lt_iff_sub_pos).mp hlt))) hA
    · intro _
      apply (COrdRing.lt_iff_sub_pos).mpr
      have e : ofIntR 5 * g - ofIntR 2 * s =
          ofIntR 2 * (ofIntR 2 * g - s) + g := by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [g, s] (e1 := (PExpr.sub (PExpr.mul (pc 5) p0) (PExpr.mul (pc 2) p1))) (e2 := (PExpr.add (PExpr.mul (pc 2) (PExpr.sub (PExpr.mul (pc 2) p0) p1)) p0)) (by decide)
      rw [e]
      have hgpos : COrdRing.zero < g :=
        r_pos_of_mul_pos_left (r_ofIntR_nat_pos 2 (by decide)) (r_lt_of_lt_of_le hs h2g)
      exact r_add_nonneg_pos
        (COrdRing.mul_nonneg (r_ofIntR_nat_nn 2) ((COrdRing.le_iff_sub_nonneg).mp h2g)) hgpos

def c1 (S : R) : R := ofIntR 240 * sq S - ofIntR 300 * S - ofIntR 210
def c2 (S : R) : R := ofIntR 24 * sq S + ofIntR 348 * S - ofIntR 156

theorem signs (S : R) (hs : COrdRing.zero < S) :
    (c1 S < COrdRing.zero ∨ COrdRing.zero < c2 S) ∧
    (ofIntR 5 ≤ ofIntR 2 * S → COrdRing.zero < c1 S ∧ COrdRing.zero < c2 S) := by
  unfold c1 c2 sq
  rcases COrdRing.le_or_gt S COrdRing.one with h1 | hgt
  · constructor
    · left
      apply (COrdRing.lt_iff_sub_pos).mpr
      have e : COrdRing.zero - (ofIntR 240 * (S * S) - ofIntR 300 * S - ofIntR 210) =
          ofIntR 240 * (S * (COrdRing.one - S)) + ofIntR 60 * S + ofIntR 210 := by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [S] (e1 := (PExpr.sub (pc 0) (PExpr.sub (PExpr.sub (PExpr.mul (pc 240) (PExpr.mul p0 p0)) (PExpr.mul (pc 300) p0)) (pc 210)))) (e2 := (PExpr.add (PExpr.add (PExpr.mul (pc 240) (PExpr.mul p0 (PExpr.sub (pc 1) p0))) (PExpr.mul (pc 60) p0)) (pc 210))) (by decide)
      rw [e]
      exact r_add_nonneg_pos
        (COrdRing.add_nonneg
          (COrdRing.mul_nonneg (r_ofIntR_nat_nn 240)
            (COrdRing.mul_nonneg (COrdRing.le_of_lt hs) ((COrdRing.le_iff_sub_nonneg).mp h1)))
          (COrdRing.mul_nonneg (r_ofIntR_nat_nn 60) (COrdRing.le_of_lt hs)))
        (r_ofIntR_nat_pos 210 (by decide))
    · intro h5
      exfalso
      have : ofIntR 2 * S ≤ ofIntR 2 := by
        have := COrdRing.mul_le_mul_left (r_ofIntR_nat_nn 2) h1
        rwa [COrdRing.mul_one] at this
      have hbad : ofIntR 5 ≤ ofIntR 2 := COrdRing.le_trans h5 this
      exact COrdRing.not_lt_of_le hbad (by
        apply (COrdRing.lt_iff_sub_pos).mpr
        have : ofIntR 5 - ofIntR 2 = (ofIntR 3 : R) := (by simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [] (e1 := (PExpr.sub (pc 5) (pc 2))) (e2 := (pc 3)) (by decide))
        rw [this]; exact r_ofIntR_nat_pos 3 (by decide))
  · constructor
    · right
      apply (COrdRing.lt_iff_sub_pos).mpr
      have e : (ofIntR 24 * (S * S) + ofIntR 348 * S - ofIntR 156) - COrdRing.zero =
          ofIntR 24 * (S * S) + ofIntR 348 * (S - COrdRing.one) + ofIntR 192 := by
        simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [S] (e1 := (PExpr.sub (PExpr.sub (PExpr.add (PExpr.mul (pc 24) (PExpr.mul p0 p0)) (PExpr.mul (pc 348) p0)) (pc 156)) (pc 0))) (e2 := (PExpr.add (PExpr.add (PExpr.mul (pc 24) (PExpr.mul p0 p0)) (PExpr.mul (pc 348) (PExpr.sub p0 (pc 1)))) (pc 192))) (by decide)
      rw [e]
      exact r_add_nonneg_pos
        (COrdRing.add_nonneg
          (COrdRing.mul_nonneg (r_ofIntR_nat_nn 24) (COrdRing.sq_nonneg _))
          (COrdRing.mul_nonneg (r_ofIntR_nat_nn 348) (COrdRing.le_of_lt ((COrdRing.lt_iff_sub_pos).mp hgt))))
        (r_ofIntR_nat_pos 192 (by decide))
    · intro h5
      have h5s : COrdRing.zero ≤ ofIntR 2 * S - ofIntR 5 := (COrdRing.le_iff_sub_nonneg).mp h5
      constructor
      · apply (COrdRing.lt_iff_sub_pos).mpr
        have e : (ofIntR 240 * (S * S) - ofIntR 300 * S - ofIntR 210) - COrdRing.zero =
            ofIntR 120 * (S * (ofIntR 2 * S - ofIntR 5)) + ofIntR 300 * (S - COrdRing.one) + ofIntR 90 := by
          simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [S] (e1 := (PExpr.sub (PExpr.sub (PExpr.sub (PExpr.mul (pc 240) (PExpr.mul p0 p0)) (PExpr.mul (pc 300) p0)) (pc 210)) (pc 0))) (e2 := (PExpr.add (PExpr.add (PExpr.mul (pc 120) (PExpr.mul p0 (PExpr.sub (PExpr.mul (pc 2) p0) (pc 5)))) (PExpr.mul (pc 300) (PExpr.sub p0 (pc 1)))) (pc 90))) (by decide)
        rw [e]
        exact r_add_nonneg_pos
          (COrdRing.add_nonneg
            (COrdRing.mul_nonneg (r_ofIntR_nat_nn 120) (COrdRing.mul_nonneg (COrdRing.le_of_lt hs) h5s))
            (COrdRing.mul_nonneg (r_ofIntR_nat_nn 300) (COrdRing.le_of_lt ((COrdRing.lt_iff_sub_pos).mp hgt))))
          (r_ofIntR_nat_pos 90 (by decide))
      · apply (COrdRing.lt_iff_sub_pos).mpr
        have e : (ofIntR 24 * (S * S) + ofIntR 348 * S - ofIntR 156) - COrdRing.zero =
            ofIntR 24 * (S * S) + ofIntR 348 * (S - COrdRing.one) + ofIntR 192 := by
          simpa only [PExpr.eval, psq, ppow, pc, p0, p1, p2, p3, p4, p5, p6, p7, p8, sq, powR, List.getD_cons_zero, List.getD_cons_succ, r_ofIntR_one, r_ofIntR_zero, r_one_mul, r_zero_add, COrdRing.mul_one, COrdRing.add_zero, COrdRing.mul_assoc] using poly_eq_of_norm [S] (e1 := (PExpr.sub (PExpr.sub (PExpr.add (PExpr.mul (pc 24) (PExpr.mul p0 p0)) (PExpr.mul (pc 348) p0)) (pc 156)) (pc 0))) (e2 := (PExpr.add (PExpr.add (PExpr.mul (pc 24) (PExpr.mul p0 p0)) (PExpr.mul (pc 348) (PExpr.sub p0 (pc 1)))) (pc 192))) (by decide)
        rw [e]
        exact r_add_nonneg_pos
          (COrdRing.add_nonneg
            (COrdRing.mul_nonneg (r_ofIntR_nat_nn 24) (COrdRing.sq_nonneg _))
            (COrdRing.mul_nonneg (r_ofIntR_nat_nn 348) (COrdRing.le_of_lt ((COrdRing.lt_iff_sub_pos).mp hgt))))
          (r_ofIntR_nat_pos 192 (by decide))

end OrderedRing
end ADHMK2Instantons
