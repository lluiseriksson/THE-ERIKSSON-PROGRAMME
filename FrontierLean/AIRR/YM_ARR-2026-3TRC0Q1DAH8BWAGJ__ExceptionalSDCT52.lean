/-
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE:
  https://airr.science/papers/ARR-2026-3TRC0Q1DAH8BWAGJ/
  Paper: Projection Norms of the Exceptional Lie Algebras and Explicit Strong-Coupling Mass Gaps for Lattice Yang-Mills Theory
  Source: papers/2026/12/3T/ARR-2026-3TRC0Q1DAH8BWAGJ/src/lean/ExceptionalSDCT52.lean (2026-12-26)
  Constructive pure-Init Lean 4.36.0 port (TEP-BUILDER v2 Sprint 16): replaces Lean.Grind,
  open Classical / Classical.em, and omega with an explicit constructive decidable linearly
  ordered commutative ring (COrdRing, satisfied by Z and Q without Classical.choice) +
  verified multivariate polynomial normalizer over Int + general list pair-sum & Cauchy-Schwarz
  identities (0 sorry, 0 warnings, 0 Classical.choice, 0 Lean.ofReduceBool).
  Covers all 66 theorems (65 public + 1 private) from the original file: E_7(56) and E_6(27)
  exact projection-norm upper bounds, Pinsker subhomogeneity steps, star linear system &
  SU(N) gradient factorizations, Weingarten mu_{0,N} < 1/2 for all N >= 3, SU(4) AM-GM,
  all 15 4D cleared-denominator threshold certificates, and rational consistency checks.
-/
import Init

namespace ExceptionalSDCT52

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

private theorem r_sub_self (a : R) : a - a = COrdRing.zero := by
  rw [COrdRing.sub_eq, COrdRing.add_neg]

private theorem r_sub_zero (a : R) : a - COrdRing.zero = a :=
  poly_eq_of_norm [a] (e1 := PExpr.sub p0 (pc 0)) (e2 := p0) (by decide)

private theorem r_zero_sub (a : R) : COrdRing.zero - a = -a :=
  poly_eq_of_norm [a] (e1 := PExpr.sub (pc 0) p0) (e2 := PExpr.neg p0) (by decide)

private theorem r_add_sub_cancel (a b : R) : (a + b) - b = a :=
  poly_eq_of_norm [a, b] (e1 := PExpr.sub (PExpr.add p0 p1) p1) (e2 := p0) (by decide)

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

private theorem r_lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  apply (COrdRing.lt_iff_sub_pos).mpr
  have h1' := (COrdRing.le_iff_sub_nonneg).mp h1
  have h2' := (COrdRing.lt_iff_sub_pos).mp h2
  have heq : c - a = (c - b) + (b - a) :=
    poly_eq_of_norm [a, b, c] (e1 := PExpr.sub p2 p0)
      (e2 := PExpr.add (PExpr.sub p2 p1) (PExpr.sub p1 p0)) (by decide)
  rw [heq]
  rcases COrdRing.le_or_gt (b - a) COrdRing.zero with hle | hgt
  · have hz : b - a = COrdRing.zero := COrdRing.le_antisymm hle h1'
    rwa [hz, COrdRing.add_zero]
  · exact COrdRing.add_pos h2' hgt

private theorem r_lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  apply (COrdRing.lt_iff_sub_pos).mpr
  have h1' := (COrdRing.lt_iff_sub_pos).mp h1
  have h2' := (COrdRing.le_iff_sub_nonneg).mp h2
  have heq : c - a = (b - a) + (c - b) :=
    poly_eq_of_norm [a, b, c] (e1 := PExpr.sub p2 p0)
      (e2 := PExpr.add (PExpr.sub p1 p0) (PExpr.sub p2 p1)) (by decide)
  rw [heq]
  rcases COrdRing.le_or_gt (c - b) COrdRing.zero with hle | hgt
  · have hz : c - b = COrdRing.zero := COrdRing.le_antisymm hle h2'
    rwa [hz, COrdRing.add_zero]
  · exact COrdRing.add_pos h1' hgt

private theorem r_lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_of_le_of_lt (COrdRing.le_of_lt h1) h2

private theorem r_nonneg_of_neg_nonpos {a : R} (h : a ≤ COrdRing.zero) : COrdRing.zero ≤ -a := by
  have := (COrdRing.le_iff_sub_nonneg).mp h
  rwa [r_zero_sub] at this

private theorem r_nonpos_of_nonneg_neg {a : R} (h : COrdRing.zero ≤ a) : -a ≤ COrdRing.zero := by
  apply (COrdRing.le_iff_sub_nonneg).mpr
  rwa [r_zero_sub, COrdRing.neg_neg]

private theorem r_le_of_sub_nonneg {a b : R} (h : COrdRing.zero ≤ b - a) : a ≤ b :=
  (COrdRing.le_iff_sub_nonneg).mpr h

private theorem r_sub_nonneg_of_le {a b : R} (h : a ≤ b) : COrdRing.zero ≤ b - a :=
  (COrdRing.le_iff_sub_nonneg).mp h

private theorem r_lt_of_sub_pos {a b : R} (h : COrdRing.zero < b - a) : a < b :=
  (COrdRing.lt_iff_sub_pos).mpr h

private theorem r_sub_pos_of_lt {a b : R} (h : a < b) : COrdRing.zero < b - a :=
  (COrdRing.lt_iff_sub_pos).mp h

private theorem r_neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  apply r_le_of_sub_nonneg
  have heq : -a - (-b) = b - a :=
    poly_eq_of_norm [a, b] (e1 := PExpr.sub (PExpr.neg p0) (PExpr.neg p1)) (e2 := PExpr.sub p1 p0) (by decide)
  rw [heq]; exact r_sub_nonneg_of_le h

private theorem r_le_of_not_lt {a b : R} (h : ¬ b < a) : a ≤ b := by
  rcases COrdRing.le_or_gt a b with h1 | h1
  · exact h1
  · exact absurd h1 h

private theorem r_lt_of_not_le {a b : R} (h : ¬ a ≤ b) : b < a := by
  rcases COrdRing.le_or_gt a b with h1 | h1
  · exact absurd h1 h
  · exact h1

private theorem r_pos_nat (n : Nat) (hn : 0 < n) : COrdRing.zero < (ofNatR n : R) := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero =>
      change COrdRing.zero < COrdRing.zero + COrdRing.one
      rw [r_zero_add]; exact COrdRing.zero_lt_one
    | succ m =>
      exact COrdRing.add_pos (ih (Nat.succ_pos m)) COrdRing.zero_lt_one

private theorem r_le_of_mul_nat_le {a b : R} (n : Nat) (hn : 0 < n)
    (h : ofNatR n * a ≤ ofNatR n * b) : a ≤ b :=
  COrdRing.le_of_mul_le_mul_left (r_pos_nat n hn) h

/-! ## 1. Exact projection-norm bounds for E_7(56) and E_6(27), over every constructive linearly
ordered commutative ring (in particular over Z and Q, 0 Classical.choice) -/

theorem mul_nn {a b : R} (ha : COrdRing.zero ≤ a) (hb : COrdRing.zero ≤ b) :
    COrdRing.zero ≤ a * b :=
  COrdRing.mul_nonneg ha hb

theorem sq_nn (a : R) : COrdRing.zero ≤ a * a :=
  COrdRing.sq_nonneg a

theorem add_le_add' {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  COrdRing.add_le_add h1 h2

/-- For `0 ≤ m`: `s^2 ≤ m^2` implies `s ≤ m`. -/
theorem le_of_sq_le {s m : R} (hm : COrdRing.zero ≤ m) (h : s * s ≤ m * m) : s ≤ m := by
  rcases COrdRing.le_or_gt s m with h1 | h1
  · exact h1
  · exfalso
    have h3 : COrdRing.zero < s - m := r_sub_pos_of_lt h1
    have h4 : COrdRing.zero < (s - m) * (s - m) := r_mul_pos h3 h3
    have h5 : COrdRing.zero ≤ ofNatR 2 * m * (s - m) :=
      mul_nn (mul_nn (ofNatR_nonneg 2) hm) (COrdRing.le_of_lt h3)
    have hdiff : s * s - m * m = (s - m) * (s - m) + ofNatR 2 * m * (s - m) :=
      poly_eq_of_norm [s, m]
        (e1 := PExpr.sub (psq p0) (psq p1))
        (e2 := PExpr.add (psq (PExpr.sub p0 p1)) (PExpr.mul (PExpr.mul (pc 2) p1) (PExpr.sub p0 p1)))
        (by decide)
    have hpos : COrdRing.zero < s * s - m * m := by
      rw [hdiff]
      exact r_lt_of_lt_of_le h4 (le_add_of_nonneg h5)
    exact COrdRing.not_lt_of_le h (r_lt_of_sub_pos hpos)

/-- Constructive absolute value in a constructive linearly ordered commutative ring. -/
def absR (x : R) : R := if COrdRing.zero ≤ x then x else -x

theorem absR_cases (x : R) :
    (COrdRing.zero ≤ x ∧ absR x = x) ∨ (x < COrdRing.zero ∧ absR x = -x) := by
  unfold absR
  by_cases h : COrdRing.zero ≤ x
  · exact Or.inl ⟨h, by simp [h]⟩
  · exact Or.inr ⟨r_lt_of_not_le h, by simp [h]⟩

theorem absR_sq (x : R) : absR x * absR x = x * x := by
  rcases absR_cases x with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]
  · rw [h, COrdRing.neg_mul, r_mul_neg, COrdRing.neg_neg]

theorem absR_nonneg (x : R) : COrdRing.zero ≤ absR x := by
  rcases absR_cases x with ⟨hx, h⟩ | ⟨hx, h⟩
  · rwa [h]
  · rw [h]; exact r_nonneg_of_neg_nonpos (COrdRing.le_of_lt hx)

private theorem absR_of_nonneg {x : R} (hx : COrdRing.zero ≤ x) : absR x = x := by
  unfold absR; simp [hx]

private theorem absR_of_nonpos {x : R} (hx : x ≤ COrdRing.zero) : absR x = -x := by
  rcases absR_cases x with ⟨h0, he⟩ | ⟨_, he⟩
  · rw [he, COrdRing.le_antisymm hx h0]; exact r_neg_zero.symm
  · exact he

/-- Pointwise quartic majorant: `(s-n)^2 (3n-s) (s+5n) ≥ 0` on `0 ≤ s ≤ 3n`. -/
theorem e7_pointwise (n s : R) (hn : COrdRing.zero ≤ n) (hs : COrdRing.zero ≤ s)
    (h : s ≤ ofNatR 3 * n) :
    ofNatR 32 * (n * n * n) * s ≤
      ofNatR 15 * ((n * n) * (n * n)) + ofNatR 18 * (n * n) * (s * s) - (s * s) * (s * s) := by
  have h1 := sq_nn (s - n)
  have h2 : COrdRing.zero ≤ ofNatR 3 * n - s := r_sub_nonneg_of_le h
  have h3 : COrdRing.zero ≤ s + ofNatR 5 * n :=
    COrdRing.add_nonneg hs (mul_nn (ofNatR_nonneg 5) hn)
  have h4 := mul_nn h1 (mul_nn h2 h3)
  apply le_of_sub_eq_nonneg ?_ h4
  exact poly_eq_of_norm [n, s]
    (e1 := PExpr.sub
      (PExpr.sub
        (PExpr.add (PExpr.mul (pc 15) (psq (psq p0)))
          (PExpr.mul (PExpr.mul (pc 18) (psq p0)) (psq p1)))
        (psq (psq p1)))
      (PExpr.mul (PExpr.mul (pc 32) (PExpr.mul (psq p0) p0)) p1))
    (e2 := PExpr.mul (psq (PExpr.sub p1 p0))
      (PExpr.mul (PExpr.sub (PExpr.mul (pc 3) p0) p1)
        (PExpr.add p1 (PExpr.mul (pc 5) p0))))
    (by decide)

/-! ### Constructive list sum, pair-sum, and Cauchy-Schwarz identities -/

private def sumL : List R → R
  | [] => COrdRing.zero
  | x :: xs => x + sumL xs

private def sumPairs (f : R → R → R) : List R → R
  | [] => COrdRing.zero
  | x :: xs => sumL (xs.map (f x)) + sumPairs f xs

private theorem sumL_map_add (xs : List R) (f g : R → R) :
    sumL (xs.map (fun y => f y + g y)) = sumL (xs.map f) + sumL (xs.map g) := by
  induction xs with
  | nil => simp only [List.map, sumL, COrdRing.add_zero]
  | cons y ys ih =>
    simp only [List.map, sumL, ih]
    ac_rfl

private theorem sumL_map_scale (xs : List R) (c : R) (f : R → R) :
    sumL (xs.map (fun y => c * f y)) = c * sumL (xs.map f) := by
  induction xs with
  | nil => simp only [List.map, sumL, COrdRing.mul_zero]
  | cons y ys ih =>
    simp only [List.map, sumL, ih, COrdRing.mul_add]

private theorem sumL_map_const (xs : List R) (c : R) :
    sumL (xs.map (fun _ => c)) = ofNatR xs.length * c := by
  induction xs with
  | nil => simp only [List.map, List.length, sumL, ofNatR, r_zero_mul]
  | cons y ys ih =>
    simp only [List.map, List.length, sumL, ih, ofNatR, r_add_mul, r_one_mul]
    rw [COrdRing.add_comm]

private theorem cs_step_identity (a s q : R) (n : Nat) :
    ofNatR n * (ofNatR (n + 1) * (a * a + q) - (a + s) * (a + s)) =
    ofNatR (n + 1) * (ofNatR n * q - s * s) + (ofNatR n * a - s) * (ofNatR n * a - s) := by
  have heq : ofNatR (n + 1) = (ofNatR n : R) + COrdRing.one := rfl
  rw [heq]
  have h := poly_eq_of_norm [a, s, q, ofNatR n]
    (e1 := PExpr.mul p3
      (PExpr.sub
        (PExpr.mul (PExpr.add p3 (pc 1)) (PExpr.add (psq p0) p2))
        (psq (PExpr.add p0 p1))))
    (e2 := PExpr.add
      (PExpr.mul (PExpr.add p3 (pc 1)) (PExpr.sub (PExpr.mul p3 p2) (psq p1)))
      (psq (PExpr.sub (PExpr.mul p3 p0) p1)))
    (by decide)
  change ofNatR n * ((ofNatR n + ofNatR 1) * (a * a + q) - (a + s) * (a + s)) =
    (ofNatR n + ofNatR 1) * (ofNatR n * q - s * s) + (ofNatR n * a - s) * (ofNatR n * a - s) at h
  rwa [ofNatR_one] at h

/-- General Cauchy-Schwarz over any constructive linearly ordered commutative ring. -/
private theorem cs_list (xs : List R) :
    sumL xs * sumL xs ≤ ofNatR xs.length * sumL (xs.map (fun x => x * x)) := by
  induction xs with
  | nil =>
    simp only [sumL, List.map, List.length, ofNatR, COrdRing.mul_zero]
    exact COrdRing.le_refl _
  | cons a rest ih =>
    cases hlen : rest.length with
    | zero =>
      cases rest with
      | nil =>
        simp only [sumL, List.map, List.length, ofNatR, r_zero_add, r_one_mul, COrdRing.add_zero]
        exact COrdRing.le_refl _
      | cons _ _ => simp only [List.length] at hlen; contradiction
    | succ m =>
      have hpos : 0 < rest.length := by rw [hlen]; exact Nat.succ_pos m
      have hdiff := cs_step_identity a (sumL rest) (sumL (rest.map (fun x => x * x))) rest.length
      have h1 : COrdRing.zero ≤ ofNatR (rest.length + 1) *
          (ofNatR rest.length * sumL (rest.map (fun x => x * x)) - sumL rest * sumL rest) :=
        mul_nn (ofNatR_nonneg _) (r_sub_nonneg_of_le ih)
      have h2 := sq_nn (ofNatR rest.length * a - sumL rest)
      have hprod : COrdRing.zero ≤ ofNatR rest.length *
          (ofNatR (rest.length + 1) * (a * a + sumL (rest.map (fun x => x * x))) -
            (a + sumL rest) * (a + sumL rest)) := by
        rw [hdiff]; exact COrdRing.add_nonneg h1 h2
      apply r_le_of_sub_nonneg
      exact r_le_of_mul_nat_le rest.length hpos (by rw [COrdRing.mul_zero]; exact hprod)

private theorem sumPairs_sq_eq (xs : List R) :
    sumPairs (fun a b => (a + b) * (a + b)) xs + ofNatR 2 * sumL (xs.map (fun x => x * x)) =
      ofNatR xs.length * sumL (xs.map (fun x => x * x)) + sumL xs * sumL xs := by
  induction xs with
  | nil =>
    simp only [sumPairs, sumL, List.map, List.length, ofNatR, COrdRing.mul_zero, COrdRing.add_zero]
  | cons a rest ih =>
    have hhead : sumL (rest.map (fun b => (a + b) * (a + b))) =
        ofNatR rest.length * (a * a) + ofNatR 2 * a * sumL rest +
          sumL (rest.map (fun b => b * b)) := by
      have : ∀ b : R, (a + b) * (a + b) = (a * a) + ((ofNatR 2 * a) * b + b * b) := fun b =>
        poly_eq_of_norm [a, b]
          (e1 := psq (PExpr.add p0 p1))
          (e2 := PExpr.add (psq p0) (PExpr.add (PExpr.mul (PExpr.mul (pc 2) p0) p1) (psq p1)))
          (by decide)
      calc sumL (rest.map (fun b => (a + b) * (a + b)))
          = sumL (rest.map (fun b => (a * a) + ((ofNatR 2 * a) * b + b * b))) := by
            congr 1; apply List.map_congr_left; intro b _; exact this b
        _ = sumL (rest.map (fun _ => a * a)) +
              (sumL (rest.map (fun b => (ofNatR 2 * a) * b)) +
                sumL (rest.map (fun b => b * b))) := by
            rw [sumL_map_add, sumL_map_add]
        _ = ofNatR rest.length * (a * a) + (ofNatR 2 * a * sumL rest +
              sumL (rest.map (fun b => b * b))) := by
            rw [sumL_map_const, sumL_map_scale]
            have : rest.map (fun b => b) = rest := List.map_id rest
            rw [this]
        _ = _ := (COrdRing.add_assoc _ _ _).symm
    change
      (sumL (rest.map (fun b => (a + b) * (a + b))) + sumPairs (fun x y => (x + y) * (x + y)) rest) +
        ofNatR 2 * (a * a + sumL (rest.map (fun x => x * x))) =
      ofNatR (rest.length + 1) * (a * a + sumL (rest.map (fun x => x * x))) +
        (a + sumL rest) * (a + sumL rest)
    rw [hhead]
    have hlen : ofNatR (rest.length + 1) = (ofNatR rest.length : R) + COrdRing.one := rfl
    rw [hlen]
    have step1 :
        ((ofNatR rest.length * (a * a) + ofNatR 2 * a * sumL rest + sumL (rest.map (fun b => b * b))) +
          sumPairs (fun x y => (x + y) * (x + y)) rest) +
        ofNatR 2 * (a * a + sumL (rest.map (fun x => x * x))) =
        (sumPairs (fun x y => (x + y) * (x + y)) rest + ofNatR 2 * sumL (rest.map (fun x => x * x))) +
          ((ofNatR rest.length + ofNatR 2) * (a * a) + ofNatR 2 * (a * sumL rest) + sumL (rest.map (fun b => b * b))) :=
      poly_eq_of_norm [a, sumL rest, sumL (rest.map (fun x => x * x)),
        sumPairs (fun x y => (x + y) * (x + y)) rest, ofNatR rest.length]
        (e1 := PExpr.add
          (PExpr.add
            (PExpr.add (PExpr.add (PExpr.mul p4 (psq p0)) (PExpr.mul (PExpr.mul (pc 2) p0) p1)) p2)
            p3)
          (PExpr.mul (pc 2) (PExpr.add (psq p0) p2)))
        (e2 := PExpr.add
          (PExpr.add p3 (PExpr.mul (pc 2) p2))
          (PExpr.add
            (PExpr.add (PExpr.mul (PExpr.add p4 (pc 2)) (psq p0))
              (PExpr.mul (pc 2) (PExpr.mul p0 p1)))
            p2))
        (by decide)
    rw [step1, ih]
    have hstep := poly_eq_of_norm [a, sumL rest, sumL (rest.map (fun x => x * x)), ofNatR rest.length]
      (e1 := PExpr.add
        (PExpr.add (PExpr.mul p3 p2) (psq p1))
        (PExpr.add
          (PExpr.add (PExpr.mul (PExpr.add p3 (pc 2)) (psq p0))
            (PExpr.mul (pc 2) (PExpr.mul p0 p1)))
          p2))
      (e2 := PExpr.add
        (PExpr.mul (PExpr.add p3 (pc 1)) (PExpr.add (psq p0) p2))
        (psq (PExpr.add p0 p1)))
      (by decide)
    change _ = (ofNatR rest.length + ofNatR 1) * (a * a + sumL (rest.map (fun x => x * x))) +
      (a + sumL rest) * (a + sumL rest) at hstep
    rw [ofNatR_one] at hstep
    exact hstep

private theorem sumPairs_fourth_eq (xs : List R) :
    sumPairs (fun a b => ((a + b) * (a + b)) * ((a + b) * (a + b))) xs +
      ofNatR 8 * sumL (xs.map (fun x => (x * x) * (x * x))) =
    ofNatR xs.length * sumL (xs.map (fun x => (x * x) * (x * x))) +
      ofNatR 4 * sumL xs * sumL (xs.map (fun x => x * x * x)) +
      ofNatR 3 * sumL (xs.map (fun x => x * x)) * sumL (xs.map (fun x => x * x)) := by
  induction xs with
  | nil =>
    simp only [sumPairs, sumL, List.map, List.length, ofNatR, COrdRing.mul_zero,
      COrdRing.add_zero]
  | cons a rest ih =>
    have hhead :
        sumL (rest.map (fun b => ((a + b) * (a + b)) * ((a + b) * (a + b)))) =
        ofNatR rest.length * ((a * a) * (a * a)) +
          ofNatR 4 * (a * a * a) * sumL rest +
          ofNatR 6 * (a * a) * sumL (rest.map (fun b => b * b)) +
          ofNatR 4 * a * sumL (rest.map (fun b => b * b * b)) +
          sumL (rest.map (fun b => (b * b) * (b * b))) := by
      have : ∀ b : R, ((a + b) * (a + b)) * ((a + b) * (a + b)) =
          ((a * a) * (a * a)) +
            (((ofNatR 4 * (a * a * a)) * b) +
              (((ofNatR 6 * (a * a)) * (b * b)) +
                (((ofNatR 4 * a) * (b * b * b)) + (b * b) * (b * b)))) := fun b =>
        poly_eq_of_norm [a, b]
          (e1 := psq (psq (PExpr.add p0 p1)))
          (e2 := PExpr.add (psq (psq p0))
            (PExpr.add (PExpr.mul (PExpr.mul (pc 4) (PExpr.mul (psq p0) p0)) p1)
              (PExpr.add (PExpr.mul (PExpr.mul (pc 6) (psq p0)) (psq p1))
                (PExpr.add (PExpr.mul (PExpr.mul (pc 4) p0) (PExpr.mul (psq p1) p1))
                  (psq (psq p1))))))
          (by decide)
      calc sumL (rest.map (fun b => ((a + b) * (a + b)) * ((a + b) * (a + b))))
          = sumL (rest.map (fun b =>
              ((a * a) * (a * a)) +
                (((ofNatR 4 * (a * a * a)) * b) +
                  (((ofNatR 6 * (a * a)) * (b * b)) +
                    (((ofNatR 4 * a) * (b * b * b)) + (b * b) * (b * b)))))) := by
            congr 1; apply List.map_congr_left; intro b _; exact this b
        _ = sumL (rest.map (fun _ => (a * a) * (a * a))) +
              (sumL (rest.map (fun b => (ofNatR 4 * (a * a * a)) * b)) +
                (sumL (rest.map (fun b => (ofNatR 6 * (a * a)) * (b * b))) +
                  (sumL (rest.map (fun b => (ofNatR 4 * a) * (b * b * b))) +
                    sumL (rest.map (fun b => (b * b) * (b * b)))))) := by
            rw [sumL_map_add, sumL_map_add, sumL_map_add, sumL_map_add]
        _ = ofNatR rest.length * ((a * a) * (a * a)) +
              (ofNatR 4 * (a * a * a) * sumL rest +
                (ofNatR 6 * (a * a) * sumL (rest.map (fun b => b * b)) +
                  (ofNatR 4 * a * sumL (rest.map (fun b => b * b * b)) +
                    sumL (rest.map (fun b => (b * b) * (b * b)))))) := by
            rw [sumL_map_const, sumL_map_scale, sumL_map_scale, sumL_map_scale]
            have : rest.map (fun b => b) = rest := List.map_id rest
            rw [this]
        _ = _ := by ac_rfl
    change
      (sumL (rest.map (fun b => ((a + b) * (a + b)) * ((a + b) * (a + b)))) +
        sumPairs (fun x y => ((x + y) * (x + y)) * ((x + y) * (x + y))) rest) +
        ofNatR 8 * ((a * a) * (a * a) + sumL (rest.map (fun x => (x * x) * (x * x)))) =
      ofNatR (rest.length + 1) * ((a * a) * (a * a) + sumL (rest.map (fun x => (x * x) * (x * x)))) +
        ofNatR 4 * (a + sumL rest) * (a * a * a + sumL (rest.map (fun x => x * x * x))) +
        ofNatR 3 * (a * a + sumL (rest.map (fun x => x * x))) *
          (a * a + sumL (rest.map (fun x => x * x)))
    rw [hhead]
    have hlen : ofNatR (rest.length + 1) = (ofNatR rest.length : R) + COrdRing.one := rfl
    rw [hlen]
    have step1 :
        ((ofNatR rest.length * (a * a * (a * a)) +
            ofNatR 4 * (a * a * a) * sumL rest +
            ofNatR 6 * (a * a) * sumL (rest.map (fun b => b * b)) +
            ofNatR 4 * a * sumL (rest.map (fun b => b * b * b)) +
            sumL (rest.map (fun b => b * b * (b * b)))) +
          sumPairs (fun x y => (x + y) * (x + y) * ((x + y) * (x + y))) rest) +
        ofNatR 8 * (a * a * (a * a) + sumL (rest.map (fun x => x * x * (x * x)))) =
        (sumPairs (fun x y => (x + y) * (x + y) * ((x + y) * (x + y))) rest +
          ofNatR 8 * sumL (rest.map (fun x => x * x * (x * x)))) +
        (((ofNatR rest.length + ofNatR 8) * (a * a * (a * a)) +
            ofNatR 4 * (a * a * a) * sumL rest +
            ofNatR 6 * (a * a) * sumL (rest.map (fun b => b * b))) +
          (ofNatR 4 * a * sumL (rest.map (fun b => b * b * b)) +
            sumL (rest.map (fun b => b * b * (b * b))))) :=
      poly_eq_of_norm [a, sumL rest, sumL (rest.map (fun x => x * x)),
        sumL (rest.map (fun x => x * x * x)), sumL (rest.map (fun x => (x * x) * (x * x))),
        sumPairs (fun x y => ((x + y) * (x + y)) * ((x + y) * (x + y))) rest,
        ofNatR rest.length]
        (e1 := PExpr.add
          (PExpr.add
            (PExpr.add
              (PExpr.add
                (PExpr.add
                  (PExpr.add
                    (PExpr.mul p6 (psq (psq p0)))
                    (PExpr.mul (PExpr.mul (pc 4) (PExpr.mul (psq p0) p0)) p1))
                  (PExpr.mul (PExpr.mul (pc 6) (psq p0)) p2))
                (PExpr.mul (PExpr.mul (pc 4) p0) p3))
              p4)
            p5)
          (PExpr.mul (pc 8) (PExpr.add (psq (psq p0)) p4)))
        (e2 := PExpr.add
          (PExpr.add p5 (PExpr.mul (pc 8) p4))
          (PExpr.add
            (PExpr.add
              (PExpr.add
                (PExpr.mul (PExpr.add p6 (pc 8)) (psq (psq p0)))
                (PExpr.mul (PExpr.mul (pc 4) (PExpr.mul (psq p0) p0)) p1))
              (PExpr.mul (PExpr.mul (pc 6) (psq p0)) p2))
            (PExpr.add (PExpr.mul (PExpr.mul (pc 4) p0) p3) p4)))
        (by decide)
    rw [step1, ih]
    have hstep := poly_eq_of_norm [a, sumL rest, sumL (rest.map (fun x => x * x)),
      sumL (rest.map (fun x => x * x * x)), sumL (rest.map (fun x => (x * x) * (x * x))),
      ofNatR rest.length]
      (e1 := PExpr.add
        (PExpr.add
          (PExpr.add
            (PExpr.mul p5 p4)
            (PExpr.mul (PExpr.mul (pc 4) p1) p3))
          (PExpr.mul (PExpr.mul (pc 3) p2) p2))
        (PExpr.add
          (PExpr.add
            (PExpr.add
              (PExpr.mul (PExpr.add p5 (pc 8)) (psq (psq p0)))
              (PExpr.mul (PExpr.mul (pc 4) (PExpr.mul (psq p0) p0)) p1))
            (PExpr.mul (PExpr.mul (pc 6) (psq p0)) p2))
          (PExpr.add (PExpr.mul (PExpr.mul (pc 4) p0) p3) p4)))
      (e2 := PExpr.add
        (PExpr.add
          (PExpr.mul (PExpr.add p5 (pc 1)) (PExpr.add (psq (psq p0)) p4))
          (PExpr.mul (PExpr.mul (pc 4) (PExpr.add p0 p1))
            (PExpr.add (PExpr.mul (psq p0) p0) p3)))
        (PExpr.mul (PExpr.mul (pc 3) (PExpr.add (psq p0) p2))
          (PExpr.add (psq p0) p2)))
      (by decide)
    change _ = (ofNatR rest.length + ofNatR 1) * (a * a * (a * a) + sumL (rest.map (fun x => x * x * (x * x)))) +
        ofNatR 4 * (a + sumL rest) * (a * a * a + sumL (rest.map (fun x => x * x * x))) +
      ofNatR 3 * (a * a + sumL (rest.map (fun x => x * x))) * (a * a + sumL (rest.map (fun x => x * x))) at hstep
    rw [ofNatR_one] at hstep
    exact hstep

/-- Every weight `a+b` of `56` satisfies `|a+b| ≤ 3n` when `sum = 0`, `sum of squares = 6 n^2`. -/
theorem e7_weight_bound (n a b c d e f g h : R) (hn : COrdRing.zero ≤ n)
    (h0 : a + b + c + d + e + f + g + h = COrdRing.zero)
    (h2 : a * a + b * b + c * c + d * d + e * e + f * f + g * g + h * h =
      ofNatR 6 * (n * n)) :
    absR (a + b) ≤ ofNatR 3 * n := by
  apply le_of_sq_le (mul_nn (ofNatR_nonneg 3) hn)
  rw [absR_sq]
  have hcs6 := cs_list [c, d, e, f, g, h]
  have hsum6 : sumL [c, d, e, f, g, h] = -(a + b) := by
    have : sumL [c, d, e, f, g, h] = c + d + e + f + g + h := by
      simp only [sumL, COrdRing.add_zero]; ac_rfl
    rw [this]
    have : (a + b) + (c + d + e + f + g + h) = COrdRing.zero := by
      rw [← h0]; ac_rfl
    have hadd := congrArg (fun t => -(a + b) + t) this
    rw [COrdRing.add_zero, (COrdRing.add_assoc _ _ _).symm,
      COrdRing.add_comm (-(a + b)) (a + b), COrdRing.add_neg, r_zero_add] at hadd
    exact hadd
  have hsq6 : sumL ([c, d, e, f, g, h].map (fun x => x * x)) =
      ofNatR 6 * (n * n) - (a * a + b * b) := by
    have : sumL ([c, d, e, f, g, h].map (fun x => x * x)) =
        c * c + d * d + e * e + f * f + g * g + h * h := by
      simp only [List.map, sumL, COrdRing.add_zero]; ac_rfl
    rw [this]
    have : (a * a + b * b) + (c * c + d * d + e * e + f * f + g * g + h * h) =
        ofNatR 6 * (n * n) := by rw [← h2]; ac_rfl
    rw [← this]
    exact poly_eq_of_norm [a * a + b * b, c * c + d * d + e * e + f * f + g * g + h * h]
      (e1 := p1) (e2 := PExpr.sub (PExpr.add p0 p1) p0) (by decide)
  rw [hsum6, hsq6, COrdRing.neg_mul, r_mul_neg, COrdRing.neg_neg] at hcs6
  have hlen6 : ([c, d, e, f, g, h] : List R).length = 6 := rfl
  rw [hlen6] at hcs6
  have hab : (a + b) * (a + b) ≤ ofNatR 2 * (a * a + b * b) := by
    apply le_of_sub_eq_nonneg ?_ (sq_nn (a - b))
    exact poly_eq_of_norm [a, b]
      (e1 := PExpr.sub (PExpr.mul (pc 2) (PExpr.add (psq p0) (psq p1))) (psq (PExpr.add p0 p1)))
      (e2 := psq (PExpr.sub p0 p1)) (by decide)
  have h3 := COrdRing.mul_le_mul_left (ofNatR_nonneg 3) hab
  have hcomb := COrdRing.add_le_add hcs6 h3
  have h4 : ofNatR 4 * ((a + b) * (a + b)) ≤ ofNatR 4 * ((ofNatR 3 * n) * (ofNatR 3 * n)) := by
    refine COrdRing.le_trans ?_ (COrdRing.le_trans hcomb ?_)
    · apply le_of_sub_eq_nonneg ?_ (COrdRing.le_refl _)
      exact poly_eq_of_norm [(a + b) * (a + b)]
        (e1 := PExpr.sub (PExpr.add p0 (PExpr.mul (pc 3) p0)) (PExpr.mul (pc 4) p0))
        (e2 := pc 0) (by decide)
    · apply le_of_sub_eq_nonneg ?_ (COrdRing.le_refl _)
      exact poly_eq_of_norm [a * a + b * b, n]
        (e1 := PExpr.sub
          (PExpr.mul (pc 4) (psq (PExpr.mul (pc 3) p1)))
          (PExpr.add (PExpr.mul (pc 6) (PExpr.sub (PExpr.mul (pc 6) (psq p1)) p0))
            (PExpr.mul (pc 3) (PExpr.mul (pc 2) p0))))
        (e2 := pc 0) (by decide)
  exact r_le_of_mul_nat_le 4 (by decide) h4

theorem e7_term (n a b c d e f g h : R) (hn : COrdRing.zero ≤ n)
    (h0 : a + b + c + d + e + f + g + h = COrdRing.zero)
    (h2 : a * a + b * b + c * c + d * d + e * e + f * f + g * g + h * h =
      ofNatR 6 * (n * n)) :
    ofNatR 32 * (n * n * n) * absR (a + b) ≤
      ofNatR 15 * ((n * n) * (n * n)) + ofNatR 18 * (n * n) * ((a + b) * (a + b)) -
        ((a + b) * (a + b)) * ((a + b) * (a + b)) := by
  have h3 := e7_pointwise n (absR (a + b)) hn (absR_nonneg _)
    (e7_weight_bound n a b c d e f g h hn h0 h2)
  rw [absR_sq] at h3
  exact h3

/-- `sum_(i<j) (a_i+a_j)^2 = 6 sum a_i^2 + (sum a_i)^2`. -/
theorem e7_quadratic_identity (a1 a2 a3 a4 a5 a6 a7 a8 : R) :
      (a1 + a2) * (a1 + a2) + (a1 + a3) * (a1 + a3) + (a1 + a4) * (a1 + a4) +
      (a1 + a5) * (a1 + a5) + (a1 + a6) * (a1 + a6) + (a1 + a7) * (a1 + a7) +
      (a1 + a8) * (a1 + a8) + (a2 + a3) * (a2 + a3) + (a2 + a4) * (a2 + a4) +
      (a2 + a5) * (a2 + a5) + (a2 + a6) * (a2 + a6) + (a2 + a7) * (a2 + a7) +
      (a2 + a8) * (a2 + a8) + (a3 + a4) * (a3 + a4) + (a3 + a5) * (a3 + a5) +
      (a3 + a6) * (a3 + a6) + (a3 + a7) * (a3 + a7) + (a3 + a8) * (a3 + a8) +
      (a4 + a5) * (a4 + a5) + (a4 + a6) * (a4 + a6) + (a4 + a7) * (a4 + a7) +
      (a4 + a8) * (a4 + a8) + (a5 + a6) * (a5 + a6) + (a5 + a7) * (a5 + a7) +
      (a5 + a8) * (a5 + a8) + (a6 + a7) * (a6 + a7) + (a6 + a8) * (a6 + a8) +
      (a7 + a8) * (a7 + a8) =
    ofNatR 6 * (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 + a7 * a7 + a8 * a8) +
      (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) * (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) := by
  have h := sumPairs_sq_eq [a1, a2, a3, a4, a5, a6, a7, a8]
  have hlen : ([a1, a2, a3, a4, a5, a6, a7, a8] : List R).length = 8 := rfl
  rw [hlen] at h
  have hsub := congrArg (fun t => t - ofNatR 2 * sumL ([a1, a2, a3, a4, a5, a6, a7, a8].map (fun x => x * x))) h
  have lhs_eq : sumPairs (fun a b => (a + b) * (a + b)) [a1, a2, a3, a4, a5, a6, a7, a8] =
      ofNatR 6 * sumL ([a1, a2, a3, a4, a5, a6, a7, a8].map (fun x => x * x)) +
        sumL [a1, a2, a3, a4, a5, a6, a7, a8] * sumL [a1, a2, a3, a4, a5, a6, a7, a8] := by
    rw [r_add_sub_cancel] at hsub
    rw [hsub]
    exact poly_eq_of_norm [sumL ([a1, a2, a3, a4, a5, a6, a7, a8].map (fun x => x * x)),
      sumL [a1, a2, a3, a4, a5, a6, a7, a8]]
      (e1 := PExpr.sub (PExpr.add (PExpr.mul (pc 8) p0) (psq p1)) (PExpr.mul (pc 2) p0))
      (e2 := PExpr.add (PExpr.mul (pc 6) p0) (psq p1)) (by decide)
  simp only [sumPairs, List.map, sumL, COrdRing.add_zero] at lhs_eq
  rw [show (a1 + a2) * (a1 + a2) + (a1 + a3) * (a1 + a3) + (a1 + a4) * (a1 + a4) +
      (a1 + a5) * (a1 + a5) + (a1 + a6) * (a1 + a6) + (a1 + a7) * (a1 + a7) +
      (a1 + a8) * (a1 + a8) + (a2 + a3) * (a2 + a3) + (a2 + a4) * (a2 + a4) +
      (a2 + a5) * (a2 + a5) + (a2 + a6) * (a2 + a6) + (a2 + a7) * (a2 + a7) +
      (a2 + a8) * (a2 + a8) + (a3 + a4) * (a3 + a4) + (a3 + a5) * (a3 + a5) +
      (a3 + a6) * (a3 + a6) + (a3 + a7) * (a3 + a7) + (a3 + a8) * (a3 + a8) +
      (a4 + a5) * (a4 + a5) + (a4 + a6) * (a4 + a6) + (a4 + a7) * (a4 + a7) +
      (a4 + a8) * (a4 + a8) + (a5 + a6) * (a5 + a6) + (a5 + a7) * (a5 + a7) +
      (a5 + a8) * (a5 + a8) + (a6 + a7) * (a6 + a7) + (a6 + a8) * (a6 + a8) +
      (a7 + a8) * (a7 + a8) =
    (((a1 + a2) * (a1 + a2) + ((a1 + a3) * (a1 + a3) + ((a1 + a4) * (a1 + a4) +
      ((a1 + a5) * (a1 + a5) + ((a1 + a6) * (a1 + a6) + ((a1 + a7) * (a1 + a7) +
        (a1 + a8) * (a1 + a8))))))) +
      (((a2 + a3) * (a2 + a3) + ((a2 + a4) * (a2 + a4) + ((a2 + a5) * (a2 + a5) +
        ((a2 + a6) * (a2 + a6) + ((a2 + a7) * (a2 + a7) + (a2 + a8) * (a2 + a8)))))) +
        (((a3 + a4) * (a3 + a4) + ((a3 + a5) * (a3 + a5) + ((a3 + a6) * (a3 + a6) +
          ((a3 + a7) * (a3 + a7) + (a3 + a8) * (a3 + a8))))) +
          (((a4 + a5) * (a4 + a5) + ((a4 + a6) * (a4 + a6) + ((a4 + a7) * (a4 + a7) +
            (a4 + a8) * (a4 + a8)))) +
            (((a5 + a6) * (a5 + a6) + ((a5 + a7) * (a5 + a7) + (a5 + a8) * (a5 + a8))) +
              (((a6 + a7) * (a6 + a7) + (a6 + a8) * (a6 + a8)) + (a7 + a8) * (a7 + a8))))))) by ac_rfl]
  rw [lhs_eq]
  congr 1
  · congr 1; ac_rfl
  · have : a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + a8)))))) =
        a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 := by ac_rfl
    rw [this]

/-- `sum_(i<j) (a_i+a_j)^4 = 3 (sum a_i^2)^2 + 4 (sum a_i)(sum a_i^3)`: the coefficient of
`sum a_i^4` is `8 - 8 = 0`. -/
theorem e7_quartic_identity (a1 a2 a3 a4 a5 a6 a7 a8 : R) :
      ((a1 + a2) * (a1 + a2)) * ((a1 + a2) * (a1 + a2)) + ((a1 + a3) * (a1 + a3)) * ((a1 + a3) * (a1 + a3)) +
      ((a1 + a4) * (a1 + a4)) * ((a1 + a4) * (a1 + a4)) + ((a1 + a5) * (a1 + a5)) * ((a1 + a5) * (a1 + a5)) +
      ((a1 + a6) * (a1 + a6)) * ((a1 + a6) * (a1 + a6)) + ((a1 + a7) * (a1 + a7)) * ((a1 + a7) * (a1 + a7)) +
      ((a1 + a8) * (a1 + a8)) * ((a1 + a8) * (a1 + a8)) + ((a2 + a3) * (a2 + a3)) * ((a2 + a3) * (a2 + a3)) +
      ((a2 + a4) * (a2 + a4)) * ((a2 + a4) * (a2 + a4)) + ((a2 + a5) * (a2 + a5)) * ((a2 + a5) * (a2 + a5)) +
      ((a2 + a6) * (a2 + a6)) * ((a2 + a6) * (a2 + a6)) + ((a2 + a7) * (a2 + a7)) * ((a2 + a7) * (a2 + a7)) +
      ((a2 + a8) * (a2 + a8)) * ((a2 + a8) * (a2 + a8)) + ((a3 + a4) * (a3 + a4)) * ((a3 + a4) * (a3 + a4)) +
      ((a3 + a5) * (a3 + a5)) * ((a3 + a5) * (a3 + a5)) + ((a3 + a6) * (a3 + a6)) * ((a3 + a6) * (a3 + a6)) +
      ((a3 + a7) * (a3 + a7)) * ((a3 + a7) * (a3 + a7)) + ((a3 + a8) * (a3 + a8)) * ((a3 + a8) * (a3 + a8)) +
      ((a4 + a5) * (a4 + a5)) * ((a4 + a5) * (a4 + a5)) + ((a4 + a6) * (a4 + a6)) * ((a4 + a6) * (a4 + a6)) +
      ((a4 + a7) * (a4 + a7)) * ((a4 + a7) * (a4 + a7)) + ((a4 + a8) * (a4 + a8)) * ((a4 + a8) * (a4 + a8)) +
      ((a5 + a6) * (a5 + a6)) * ((a5 + a6) * (a5 + a6)) + ((a5 + a7) * (a5 + a7)) * ((a5 + a7) * (a5 + a7)) +
      ((a5 + a8) * (a5 + a8)) * ((a5 + a8) * (a5 + a8)) + ((a6 + a7) * (a6 + a7)) * ((a6 + a7) * (a6 + a7)) +
      ((a6 + a8) * (a6 + a8)) * ((a6 + a8) * (a6 + a8)) + ((a7 + a8) * (a7 + a8)) * ((a7 + a8) * (a7 + a8)) =
    ofNatR 3 * ((a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 + a7 * a7 + a8 * a8) *
                (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 + a7 * a7 + a8 * a8)) +
      ofNatR 4 * (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) *
        (a1 * a1 * a1 + a2 * a2 * a2 + a3 * a3 * a3 + a4 * a4 * a4 +
         a5 * a5 * a5 + a6 * a6 * a6 + a7 * a7 * a7 + a8 * a8 * a8) := by
  have h := sumPairs_fourth_eq [a1, a2, a3, a4, a5, a6, a7, a8]
  have hlen : ([a1, a2, a3, a4, a5, a6, a7, a8] : List R).length = 8 := rfl
  rw [hlen] at h
  have hsub := congrArg (fun t => t - ofNatR 8 * sumL ([a1, a2, a3, a4, a5, a6, a7, a8].map (fun x => (x * x) * (x * x)))) h
  have lhs_eq :
      sumPairs (fun a b => ((a + b) * (a + b)) * ((a + b) * (a + b))) [a1, a2, a3, a4, a5, a6, a7, a8] =
      ofNatR 3 * (sumL ([a1, a2, a3, a4, a5, a6, a7, a8].map (fun x => x * x)) *
        sumL ([a1, a2, a3, a4, a5, a6, a7, a8].map (fun x => x * x))) +
      ofNatR 4 * sumL [a1, a2, a3, a4, a5, a6, a7, a8] *
        sumL ([a1, a2, a3, a4, a5, a6, a7, a8].map (fun x => x * x * x)) := by
    rw [r_add_sub_cancel] at hsub
    rw [hsub]
    exact poly_eq_of_norm [
      sumL ([a1, a2, a3, a4, a5, a6, a7, a8].map (fun x => (x * x) * (x * x))),
      sumL [a1, a2, a3, a4, a5, a6, a7, a8],
      sumL ([a1, a2, a3, a4, a5, a6, a7, a8].map (fun x => x * x * x)),
      sumL ([a1, a2, a3, a4, a5, a6, a7, a8].map (fun x => x * x))]
      (e1 := PExpr.sub
        (PExpr.add
          (PExpr.add (PExpr.mul (pc 8) p0) (PExpr.mul (PExpr.mul (pc 4) p1) p2))
          (PExpr.mul (PExpr.mul (pc 3) p3) p3))
        (PExpr.mul (pc 8) p0))
      (e2 := PExpr.add
        (PExpr.mul (pc 3) (psq p3))
        (PExpr.mul (PExpr.mul (pc 4) p1) p2)) (by decide)
  simp only [sumPairs, List.map, sumL, COrdRing.add_zero] at lhs_eq
  rw [show ((a1 + a2) * (a1 + a2)) * ((a1 + a2) * (a1 + a2)) + ((a1 + a3) * (a1 + a3)) * ((a1 + a3) * (a1 + a3)) +
      ((a1 + a4) * (a1 + a4)) * ((a1 + a4) * (a1 + a4)) + ((a1 + a5) * (a1 + a5)) * ((a1 + a5) * (a1 + a5)) +
      ((a1 + a6) * (a1 + a6)) * ((a1 + a6) * (a1 + a6)) + ((a1 + a7) * (a1 + a7)) * ((a1 + a7) * (a1 + a7)) +
      ((a1 + a8) * (a1 + a8)) * ((a1 + a8) * (a1 + a8)) + ((a2 + a3) * (a2 + a3)) * ((a2 + a3) * (a2 + a3)) +
      ((a2 + a4) * (a2 + a4)) * ((a2 + a4) * (a2 + a4)) + ((a2 + a5) * (a2 + a5)) * ((a2 + a5) * (a2 + a5)) +
      ((a2 + a6) * (a2 + a6)) * ((a2 + a6) * (a2 + a6)) + ((a2 + a7) * (a2 + a7)) * ((a2 + a7) * (a2 + a7)) +
      ((a2 + a8) * (a2 + a8)) * ((a2 + a8) * (a2 + a8)) + ((a3 + a4) * (a3 + a4)) * ((a3 + a4) * (a3 + a4)) +
      ((a3 + a5) * (a3 + a5)) * ((a3 + a5) * (a3 + a5)) + ((a3 + a6) * (a3 + a6)) * ((a3 + a6) * (a3 + a6)) +
      ((a3 + a7) * (a3 + a7)) * ((a3 + a7) * (a3 + a7)) + ((a3 + a8) * (a3 + a8)) * ((a3 + a8) * (a3 + a8)) +
      ((a4 + a5) * (a4 + a5)) * ((a4 + a5) * (a4 + a5)) + ((a4 + a6) * (a4 + a6)) * ((a4 + a6) * (a4 + a6)) +
      ((a4 + a7) * (a4 + a7)) * ((a4 + a7) * (a4 + a7)) + ((a4 + a8) * (a4 + a8)) * ((a4 + a8) * (a4 + a8)) +
      ((a5 + a6) * (a5 + a6)) * ((a5 + a6) * (a5 + a6)) + ((a5 + a7) * (a5 + a7)) * ((a5 + a7) * (a5 + a7)) +
      ((a5 + a8) * (a5 + a8)) * ((a5 + a8) * (a5 + a8)) + ((a6 + a7) * (a6 + a7)) * ((a6 + a7) * (a6 + a7)) +
      ((a6 + a8) * (a6 + a8)) * ((a6 + a8) * (a6 + a8)) + ((a7 + a8) * (a7 + a8)) * ((a7 + a8) * (a7 + a8)) =
    ((((a1 + a2) * (a1 + a2)) * ((a1 + a2) * (a1 + a2)) +
      (((a1 + a3) * (a1 + a3)) * ((a1 + a3) * (a1 + a3)) +
        (((a1 + a4) * (a1 + a4)) * ((a1 + a4) * (a1 + a4)) +
          (((a1 + a5) * (a1 + a5)) * ((a1 + a5) * (a1 + a5)) +
            (((a1 + a6) * (a1 + a6)) * ((a1 + a6) * (a1 + a6)) +
              (((a1 + a7) * (a1 + a7)) * ((a1 + a7) * (a1 + a7)) +
                ((a1 + a8) * (a1 + a8)) * ((a1 + a8) * (a1 + a8)))))))) +
      ((((a2 + a3) * (a2 + a3)) * ((a2 + a3) * (a2 + a3)) +
        (((a2 + a4) * (a2 + a4)) * ((a2 + a4) * (a2 + a4)) +
          (((a2 + a5) * (a2 + a5)) * ((a2 + a5) * (a2 + a5)) +
            (((a2 + a6) * (a2 + a6)) * ((a2 + a6) * (a2 + a6)) +
              (((a2 + a7) * (a2 + a7)) * ((a2 + a7) * (a2 + a7)) +
                ((a2 + a8) * (a2 + a8)) * ((a2 + a8) * (a2 + a8))))))) +
        ((((a3 + a4) * (a3 + a4)) * ((a3 + a4) * (a3 + a4)) +
          (((a3 + a5) * (a3 + a5)) * ((a3 + a5) * (a3 + a5)) +
            (((a3 + a6) * (a3 + a6)) * ((a3 + a6) * (a3 + a6)) +
              (((a3 + a7) * (a3 + a7)) * ((a3 + a7) * (a3 + a7)) +
                ((a3 + a8) * (a3 + a8)) * ((a3 + a8) * (a3 + a8)))))) +
          ((((a4 + a5) * (a4 + a5)) * ((a4 + a5) * (a4 + a5)) +
            (((a4 + a6) * (a4 + a6)) * ((a4 + a6) * (a4 + a6)) +
              (((a4 + a7) * (a4 + a7)) * ((a4 + a7) * (a4 + a7)) +
                ((a4 + a8) * (a4 + a8)) * ((a4 + a8) * (a4 + a8))))) +
            ((((a5 + a6) * (a5 + a6)) * ((a5 + a6) * (a5 + a6)) +
              (((a5 + a7) * (a5 + a7)) * ((a5 + a7) * (a5 + a7)) +
                ((a5 + a8) * (a5 + a8)) * ((a5 + a8) * (a5 + a8)))) +
              ((((a6 + a7) * (a6 + a7)) * ((a6 + a7) * (a6 + a7)) +
                ((a6 + a8) * (a6 + a8)) * ((a6 + a8) * (a6 + a8))) +
                ((a7 + a8) * (a7 + a8)) * ((a7 + a8) * (a7 + a8)))))))) by ac_rfl]
  rw [lhs_eq]
  have e1 : a1 * a1 + (a2 * a2 + (a3 * a3 + (a4 * a4 + (a5 * a5 + (a6 * a6 + (a7 * a7 + a8 * a8)))))) =
      a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 + a7 * a7 + a8 * a8 := by ac_rfl
  have e2 : a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + a8)))))) =
      a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 := by ac_rfl
  have e3 : a1 * a1 * a1 + (a2 * a2 * a2 + (a3 * a3 * a3 + (a4 * a4 * a4 +
      (a5 * a5 * a5 + (a6 * a6 * a6 + (a7 * a7 * a7 + a8 * a8 * a8)))))) =
      a1 * a1 * a1 + a2 * a2 * a2 + a3 * a3 * a3 + a4 * a4 * a4 +
      a5 * a5 * a5 + a6 * a6 * a6 + a7 * a7 * a7 + a8 * a8 * a8 := by ac_rfl
  rw [e1, e2, e3]

theorem combine28 (m r
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : R)
    (t0 : ofNatR 32 * m * x0 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p0 - p0 * p0)
    (t1 : ofNatR 32 * m * x1 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p1 - p1 * p1)
    (t2 : ofNatR 32 * m * x2 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p2 - p2 * p2)
    (t3 : ofNatR 32 * m * x3 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p3 - p3 * p3)
    (t4 : ofNatR 32 * m * x4 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p4 - p4 * p4)
    (t5 : ofNatR 32 * m * x5 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p5 - p5 * p5)
    (t6 : ofNatR 32 * m * x6 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p6 - p6 * p6)
    (t7 : ofNatR 32 * m * x7 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p7 - p7 * p7)
    (t8 : ofNatR 32 * m * x8 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p8 - p8 * p8)
    (t9 : ofNatR 32 * m * x9 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p9 - p9 * p9)
    (t10 : ofNatR 32 * m * x10 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p10 - p10 * p10)
    (t11 : ofNatR 32 * m * x11 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p11 - p11 * p11)
    (t12 : ofNatR 32 * m * x12 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p12 - p12 * p12)
    (t13 : ofNatR 32 * m * x13 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p13 - p13 * p13)
    (t14 : ofNatR 32 * m * x14 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p14 - p14 * p14)
    (t15 : ofNatR 32 * m * x15 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p15 - p15 * p15)
    (t16 : ofNatR 32 * m * x16 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p16 - p16 * p16)
    (t17 : ofNatR 32 * m * x17 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p17 - p17 * p17)
    (t18 : ofNatR 32 * m * x18 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p18 - p18 * p18)
    (t19 : ofNatR 32 * m * x19 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p19 - p19 * p19)
    (t20 : ofNatR 32 * m * x20 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p20 - p20 * p20)
    (t21 : ofNatR 32 * m * x21 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p21 - p21 * p21)
    (t22 : ofNatR 32 * m * x22 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p22 - p22 * p22)
    (t23 : ofNatR 32 * m * x23 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p23 - p23 * p23)
    (t24 : ofNatR 32 * m * x24 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p24 - p24 * p24)
    (t25 : ofNatR 32 * m * x25 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p25 - p25 * p25)
    (t26 : ofNatR 32 * m * x26 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p26 - p26 * p26)
    (t27 : ofNatR 32 * m * x27 ≤ ofNatR 15 * (r * r) + ofNatR 18 * r * p27 - p27 * p27)
    (h2 : p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 + p11 + p12 + p13 + p14 + p15 + p16 + p17 + p18 + p19 + p20 + p21 + p22 + p23 + p24 + p25 + p26 + p27 = ofNatR 36 * r)
    (h4 : p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3 + p4 * p4 + p5 * p5 + p6 * p6 + p7 * p7 + p8 * p8 + p9 * p9 + p10 * p10 + p11 * p11 + p12 * p12 + p13 * p13 + p14 * p14 + p15 * p15 + p16 * p16 + p17 * p17 + p18 * p18 + p19 * p19 + p20 * p20 + p21 * p21 + p22 * p22 + p23 * p23 + p24 * p24 + p25 * p25 + p26 * p26 + p27 * p27 = ofNatR 108 * (r * r)) :
    ofNatR 32 * m * (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17 + x18 + x19 + x20 + x21 + x22 + x23 + x24 + x25 + x26 + x27) ≤ ofNatR 960 * (r * r) := by
  have hs := add_le_add'
    (add_le_add' (add_le_add' (add_le_add' t0 (add_le_add' t1 t2)) (add_le_add' (add_le_add' t3 t4) (add_le_add' t5 t6)))
      (add_le_add' (add_le_add' t7 (add_le_add' t8 t9)) (add_le_add' (add_le_add' t10 t11) (add_le_add' t12 t13))))
    (add_le_add' (add_le_add' (add_le_add' t14 (add_le_add' t15 t16)) (add_le_add' (add_le_add' t17 t18) (add_le_add' t19 t20)))
      (add_le_add' (add_le_add' t21 (add_le_add' t22 t23)) (add_le_add' (add_le_add' t24 t25) (add_le_add' t26 t27))))
  have stepL : ∀ (c a b : R), c * a + c * b = c * (a + b) := fun c a b => (COrdRing.mul_add c a b).symm
  let c15 := ofNatR 15 * (r * r)
  let c18 := ofNatR 18 * r
  let c32 := ofNatR 32 * m
  have sum_pair : ∀ (a b P Q U V : R), (a + c18 * P - U) + (b + c18 * Q - V) =
      (a + b) + c18 * (P + Q) - (U + V) := fun a b P Q U V => by
    rw [COrdRing.mul_add]
    exact poly_eq_of_norm [a, b, c18 * P, c18 * Q, U, V]
      (e1 := PExpr.add (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 2)) (PExpr.var 4))
        (PExpr.sub (PExpr.add (PExpr.var 1) (PExpr.var 3)) (PExpr.var 5)))
      (e2 := PExpr.sub (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1))
        (PExpr.add (PExpr.var 2) (PExpr.var 3))) (PExpr.add (PExpr.var 4) (PExpr.var 5))) (by decide)
  have lhs_fold :
      ((((c32 * x0 + (c32 * x1 + c32 * x2)) + ((c32 * x3 + c32 * x4) + (c32 * x5 + c32 * x6))) +
        ((c32 * x7 + (c32 * x8 + c32 * x9)) + ((c32 * x10 + c32 * x11) + (c32 * x12 + c32 * x13)))) +
       (((c32 * x14 + (c32 * x15 + c32 * x16)) + ((c32 * x17 + c32 * x18) + (c32 * x19 + c32 * x20))) +
        ((c32 * x21 + (c32 * x22 + c32 * x23)) + ((c32 * x24 + c32 * x25) + (c32 * x26 + c32 * x27))))) =
      c32 * (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17 + x18 + x19 + x20 + x21 + x22 + x23 + x24 + x25 + x26 + x27) := by
    simp only [stepL]; congr 1; ac_rfl
  have rhs_fold :
      ((((c15 + c18 * p0 - p0 * p0 + ((c15 + c18 * p1 - p1 * p1) + (c15 + c18 * p2 - p2 * p2))) +
         (((c15 + c18 * p3 - p3 * p3) + (c15 + c18 * p4 - p4 * p4)) + ((c15 + c18 * p5 - p5 * p5) + (c15 + c18 * p6 - p6 * p6)))) +
        (((c15 + c18 * p7 - p7 * p7) + ((c15 + c18 * p8 - p8 * p8) + (c15 + c18 * p9 - p9 * p9))) +
         (((c15 + c18 * p10 - p10 * p10) + (c15 + c18 * p11 - p11 * p11)) + ((c15 + c18 * p12 - p12 * p12) + (c15 + c18 * p13 - p13 * p13))))) +
       ((((c15 + c18 * p14 - p14 * p14) + ((c15 + c18 * p15 - p15 * p15) + (c15 + c18 * p16 - p16 * p16))) +
         (((c15 + c18 * p17 - p17 * p17) + (c15 + c18 * p18 - p18 * p18)) + ((c15 + c18 * p19 - p19 * p19) + (c15 + c18 * p20 - p20 * p20)))) +
        (((c15 + c18 * p21 - p21 * p21) + ((c15 + c18 * p22 - p22 * p22) + (c15 + c18 * p23 - p23 * p23))) +
         (((c15 + c18 * p24 - p24 * p24) + (c15 + c18 * p25 - p25 * p25)) + ((c15 + c18 * p26 - p26 * p26) + (c15 + c18 * p27 - p27 * p27)))))) =
      ofNatR 28 * c15 + c18 * (p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 + p11 + p12 + p13 + p14 + p15 + p16 + p17 + p18 + p19 + p20 + p21 + p22 + p23 + p24 + p25 + p26 + p27) -
        (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3 + p4 * p4 + p5 * p5 + p6 * p6 + p7 * p7 + p8 * p8 + p9 * p9 + p10 * p10 + p11 * p11 + p12 * p12 + p13 * p13 + p14 * p14 + p15 * p15 + p16 * p16 + p17 * p17 + p18 * p18 + p19 * p19 + p20 * p20 + p21 * p21 + p22 * p22 + p23 * p23 + p24 * p24 + p25 * p25 + p26 * p26 + p27 * p27) := by
    have h2c : c15 + c15 = ofNatR 2 * c15 :=
      poly_eq_of_norm [c15] (e1 := PExpr.add (PExpr.var 0) (PExpr.var 0))
        (e2 := PExpr.mul (pc 2) (PExpr.var 0)) (by decide)
    have h3c : c15 + ofNatR 2 * c15 = ofNatR 3 * c15 :=
      poly_eq_of_norm [c15] (e1 := PExpr.add (PExpr.var 0) (PExpr.mul (pc 2) (PExpr.var 0)))
        (e2 := PExpr.mul (pc 3) (PExpr.var 0)) (by decide)
    have h4c : ofNatR 2 * c15 + ofNatR 2 * c15 = ofNatR 4 * c15 :=
      poly_eq_of_norm [c15] (e1 := PExpr.add (PExpr.mul (pc 2) (PExpr.var 0)) (PExpr.mul (pc 2) (PExpr.var 0)))
        (e2 := PExpr.mul (pc 4) (PExpr.var 0)) (by decide)
    have h7c : ofNatR 3 * c15 + ofNatR 4 * c15 = ofNatR 7 * c15 :=
      poly_eq_of_norm [c15] (e1 := PExpr.add (PExpr.mul (pc 3) (PExpr.var 0)) (PExpr.mul (pc 4) (PExpr.var 0)))
        (e2 := PExpr.mul (pc 7) (PExpr.var 0)) (by decide)
    have h14c : ofNatR 7 * c15 + ofNatR 7 * c15 = ofNatR 14 * c15 :=
      poly_eq_of_norm [c15] (e1 := PExpr.add (PExpr.mul (pc 7) (PExpr.var 0)) (PExpr.mul (pc 7) (PExpr.var 0)))
        (e2 := PExpr.mul (pc 14) (PExpr.var 0)) (by decide)
    have sp2 : ∀ (p q : R),
        (c15 + c18 * p - p * p) + (c15 + c18 * q - q * q) =
        ofNatR 2 * c15 + c18 * (p + q) - (p * p + q * q) := fun p q => by
      rw [sum_pair, h2c]
    have sp3 : ∀ (p q r : R),
        (c15 + c18 * p - p * p) + ((c15 + c18 * q - q * q) + (c15 + c18 * r - r * r)) =
        ofNatR 3 * c15 + c18 * (p + (q + r)) - (p * p + (q * q + r * r)) := fun p q r => by
      rw [sp2 q r, sum_pair, h3c]
    have sp4 : ∀ (p q r s : R),
        ((c15 + c18 * p - p * p) + (c15 + c18 * q - q * q)) +
          ((c15 + c18 * r - r * r) + (c15 + c18 * s - s * s)) =
        ofNatR 4 * c15 + c18 * ((p + q) + (r + s)) - ((p * p + q * q) + (r * r + s * s)) := fun p q r s => by
      rw [sp2 p q, sp2 r s, sum_pair, h4c]
    have sp7 : ∀ (a b c d e f g : R),
        ((c15 + c18 * a - a * a) + ((c15 + c18 * b - b * b) + (c15 + c18 * c - c * c))) +
          (((c15 + c18 * d - d * d) + (c15 + c18 * e - e * e)) +
            ((c15 + c18 * f - f * f) + (c15 + c18 * g - g * g))) =
        ofNatR 7 * c15 + c18 * ((a + (b + c)) + ((d + e) + (f + g))) -
          ((a * a + (b * b + c * c)) + ((d * d + e * e) + (f * f + g * g))) := fun a b c d e f g => by
      rw [sp3 a b c, sp4 d e f g, sum_pair, h7c]
    have sp14 : ∀ (a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 : R),
        ((((c15 + c18 * a1 - a1 * a1) + ((c15 + c18 * a2 - a2 * a2) + (c15 + c18 * a3 - a3 * a3))) +
          (((c15 + c18 * a4 - a4 * a4) + (c15 + c18 * a5 - a5 * a5)) + ((c15 + c18 * a6 - a6 * a6) + (c15 + c18 * a7 - a7 * a7)))) +
         (((c15 + c18 * b1 - b1 * b1) + ((c15 + c18 * b2 - b2 * b2) + (c15 + c18 * b3 - b3 * b3))) +
          (((c15 + c18 * b4 - b4 * b4) + (c15 + c18 * b5 - b5 * b5)) + ((c15 + c18 * b6 - b6 * b6) + (c15 + c18 * b7 - b7 * b7))))) =
        ofNatR 14 * c15 + c18 * (((a1 + (a2 + a3)) + ((a4 + a5) + (a6 + a7))) + ((b1 + (b2 + b3)) + ((b4 + b5) + (b6 + b7)))) -
          (((a1 * a1 + (a2 * a2 + a3 * a3)) + ((a4 * a4 + a5 * a5) + (a6 * a6 + a7 * a7))) +
            ((b1 * b1 + (b2 * b2 + b3 * b3)) + ((b4 * b4 + b5 * b5) + (b6 * b6 + b7 * b7)))) := fun a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 => by
      rw [sp7 a1 a2 a3 a4 a5 a6 a7, sp7 b1 b2 b3 b4 b5 b6 b7, sum_pair, h14c]
    rw [sp14 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13,
        sp14 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27,
        sum_pair]
    have h28 : ofNatR 14 * c15 + ofNatR 14 * c15 = ofNatR 28 * c15 :=
      poly_eq_of_norm [c15] (e1 := PExpr.add (PExpr.mul (pc 14) (PExpr.var 0)) (PExpr.mul (pc 14) (PExpr.var 0)))
        (e2 := PExpr.mul (pc 28) (PExpr.var 0)) (by decide)
    rw [h28]
    congr 1
    · congr 1; congr 1; ac_rfl
    · ac_rfl
  have hs' : c32 * (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17 + x18 + x19 + x20 + x21 + x22 + x23 + x24 + x25 + x26 + x27) ≤
      ofNatR 28 * c15 + c18 * (p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 + p11 + p12 + p13 + p14 + p15 + p16 + p17 + p18 + p19 + p20 + p21 + p22 + p23 + p24 + p25 + p26 + p27) -
        (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3 + p4 * p4 + p5 * p5 + p6 * p6 + p7 * p7 + p8 * p8 + p9 * p9 + p10 * p10 + p11 * p11 + p12 * p12 + p13 * p13 + p14 * p14 + p15 * p15 + p16 * p16 + p17 * p17 + p18 * p18 + p19 * p19 + p20 * p20 + p21 * p21 + p22 * p22 + p23 * p23 + p24 * p24 + p25 * p25 + p26 * p26 + p27 * p27) := by
    rw [← lhs_fold, ← rhs_fold]; exact hs
  rw [h2, h4] at hs'
  have hfin : ofNatR 28 * c15 + c18 * (ofNatR 36 * r) - ofNatR 108 * (r * r) = ofNatR 960 * (r * r) :=
    poly_eq_of_norm [r]
      (e1 := PExpr.sub
        (PExpr.add (PExpr.mul (pc 28) (PExpr.mul (pc 15) (psq (PExpr.var 0))))
          (PExpr.mul (PExpr.mul (pc 18) (PExpr.var 0)) (PExpr.mul (pc 36) (PExpr.var 0))))
        (PExpr.mul (pc 108) (psq (PExpr.var 0))))
      (e2 := PExpr.mul (pc 960) (psq (PExpr.var 0))) (by decide)
  rwa [hfin] at hs'

/-- **E_7 upper bound.** Half the absolute weight sum of `56` is at most `30 n` when
`sum a_i^2 = 6 n^2`; by homogeneity `(sum_56 |<mu,x>|)^2 ≤ 600 |x|^2`. -/
theorem e7_abs_weight_sum_le (n a1 a2 a3 a4 a5 a6 a7 a8 : R) (hn : COrdRing.zero ≤ n)
    (h0 : a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 = COrdRing.zero)
    (h2 : a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 + a7 * a7 + a8 * a8 =
      ofNatR 6 * (n * n)) :
      absR (a1 + a2) + absR (a1 + a3) + absR (a1 + a4) + absR (a1 + a5) +
      absR (a1 + a6) + absR (a1 + a7) + absR (a1 + a8) + absR (a2 + a3) +
      absR (a2 + a4) + absR (a2 + a5) + absR (a2 + a6) + absR (a2 + a7) +
      absR (a2 + a8) + absR (a3 + a4) + absR (a3 + a5) + absR (a3 + a6) +
      absR (a3 + a7) + absR (a3 + a8) + absR (a4 + a5) + absR (a4 + a6) +
      absR (a4 + a7) + absR (a4 + a8) + absR (a5 + a6) + absR (a5 + a7) +
      absR (a5 + a8) + absR (a6 + a7) + absR (a6 + a8) + absR (a7 + a8) ≤ ofNatR 30 * n := by
  have t0 := e7_term n a1 a2 a3 a4 a5 a6 a7 a8 hn h0 h2
  have t1 := e7_term n a1 a3 a2 a4 a5 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t2 := e7_term n a1 a4 a2 a3 a5 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t3 := e7_term n a1 a5 a2 a3 a4 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t4 := e7_term n a1 a6 a2 a3 a4 a5 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t5 := e7_term n a1 a7 a2 a3 a4 a5 a6 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t6 := e7_term n a1 a8 a2 a3 a4 a5 a6 a7 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t7 := e7_term n a2 a3 a1 a4 a5 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t8 := e7_term n a2 a4 a1 a3 a5 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t9 := e7_term n a2 a5 a1 a3 a4 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t10 := e7_term n a2 a6 a1 a3 a4 a5 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t11 := e7_term n a2 a7 a1 a3 a4 a5 a6 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t12 := e7_term n a2 a8 a1 a3 a4 a5 a6 a7 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t13 := e7_term n a3 a4 a1 a2 a5 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t14 := e7_term n a3 a5 a1 a2 a4 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t15 := e7_term n a3 a6 a1 a2 a4 a5 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t16 := e7_term n a3 a7 a1 a2 a4 a5 a6 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t17 := e7_term n a3 a8 a1 a2 a4 a5 a6 a7 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t18 := e7_term n a4 a5 a1 a2 a3 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t19 := e7_term n a4 a6 a1 a2 a3 a5 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t20 := e7_term n a4 a7 a1 a2 a3 a5 a6 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t21 := e7_term n a4 a8 a1 a2 a3 a5 a6 a7 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t22 := e7_term n a5 a6 a1 a2 a3 a4 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t23 := e7_term n a5 a7 a1 a2 a3 a4 a6 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t24 := e7_term n a5 a8 a1 a2 a3 a4 a6 a7 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t25 := e7_term n a6 a7 a1 a2 a3 a4 a5 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t26 := e7_term n a6 a8 a1 a2 a3 a4 a5 a7 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have t27 := e7_term n a7 a8 a1 a2 a3 a4 a5 a6 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
  have hS2 :
      (a1 + a2) * (a1 + a2) + (a1 + a3) * (a1 + a3) + (a1 + a4) * (a1 + a4) +
      (a1 + a5) * (a1 + a5) + (a1 + a6) * (a1 + a6) + (a1 + a7) * (a1 + a7) +
      (a1 + a8) * (a1 + a8) + (a2 + a3) * (a2 + a3) + (a2 + a4) * (a2 + a4) +
      (a2 + a5) * (a2 + a5) + (a2 + a6) * (a2 + a6) + (a2 + a7) * (a2 + a7) +
      (a2 + a8) * (a2 + a8) + (a3 + a4) * (a3 + a4) + (a3 + a5) * (a3 + a5) +
      (a3 + a6) * (a3 + a6) + (a3 + a7) * (a3 + a7) + (a3 + a8) * (a3 + a8) +
      (a4 + a5) * (a4 + a5) + (a4 + a6) * (a4 + a6) + (a4 + a7) * (a4 + a7) +
      (a4 + a8) * (a4 + a8) + (a5 + a6) * (a5 + a6) + (a5 + a7) * (a5 + a7) +
      (a5 + a8) * (a5 + a8) + (a6 + a7) * (a6 + a7) + (a6 + a8) * (a6 + a8) +
      (a7 + a8) * (a7 + a8) = ofNatR 36 * (n * n) := by
    rw [e7_quadratic_identity, h0, h2]
    exact poly_eq_of_norm [n]
      (e1 := PExpr.add (PExpr.mul (pc 6) (PExpr.mul (pc 6) (psq p0))) (psq (pc 0)))
      (e2 := PExpr.mul (pc 36) (psq p0)) (by decide)
  have hS4 :
      ((a1 + a2) * (a1 + a2)) * ((a1 + a2) * (a1 + a2)) + ((a1 + a3) * (a1 + a3)) * ((a1 + a3) * (a1 + a3)) +
      ((a1 + a4) * (a1 + a4)) * ((a1 + a4) * (a1 + a4)) + ((a1 + a5) * (a1 + a5)) * ((a1 + a5) * (a1 + a5)) +
      ((a1 + a6) * (a1 + a6)) * ((a1 + a6) * (a1 + a6)) + ((a1 + a7) * (a1 + a7)) * ((a1 + a7) * (a1 + a7)) +
      ((a1 + a8) * (a1 + a8)) * ((a1 + a8) * (a1 + a8)) + ((a2 + a3) * (a2 + a3)) * ((a2 + a3) * (a2 + a3)) +
      ((a2 + a4) * (a2 + a4)) * ((a2 + a4) * (a2 + a4)) + ((a2 + a5) * (a2 + a5)) * ((a2 + a5) * (a2 + a5)) +
      ((a2 + a6) * (a2 + a6)) * ((a2 + a6) * (a2 + a6)) + ((a2 + a7) * (a2 + a7)) * ((a2 + a7) * (a2 + a7)) +
      ((a2 + a8) * (a2 + a8)) * ((a2 + a8) * (a2 + a8)) + ((a3 + a4) * (a3 + a4)) * ((a3 + a4) * (a3 + a4)) +
      ((a3 + a5) * (a3 + a5)) * ((a3 + a5) * (a3 + a5)) + ((a3 + a6) * (a3 + a6)) * ((a3 + a6) * (a3 + a6)) +
      ((a3 + a7) * (a3 + a7)) * ((a3 + a7) * (a3 + a7)) + ((a3 + a8) * (a3 + a8)) * ((a3 + a8) * (a3 + a8)) +
      ((a4 + a5) * (a4 + a5)) * ((a4 + a5) * (a4 + a5)) + ((a4 + a6) * (a4 + a6)) * ((a4 + a6) * (a4 + a6)) +
      ((a4 + a7) * (a4 + a7)) * ((a4 + a7) * (a4 + a7)) + ((a4 + a8) * (a4 + a8)) * ((a4 + a8) * (a4 + a8)) +
      ((a5 + a6) * (a5 + a6)) * ((a5 + a6) * (a5 + a6)) + ((a5 + a7) * (a5 + a7)) * ((a5 + a7) * (a5 + a7)) +
      ((a5 + a8) * (a5 + a8)) * ((a5 + a8) * (a5 + a8)) + ((a6 + a7) * (a6 + a7)) * ((a6 + a7) * (a6 + a7)) +
      ((a6 + a8) * (a6 + a8)) * ((a6 + a8) * (a6 + a8)) + ((a7 + a8) * (a7 + a8)) * ((a7 + a8) * (a7 + a8)) =
      ofNatR 108 * ((n * n) * (n * n)) := by
    rw [e7_quartic_identity, h0, h2]
    exact poly_eq_of_norm [n, a1 * a1 * a1 + a2 * a2 * a2 + a3 * a3 * a3 + a4 * a4 * a4 +
      a5 * a5 * a5 + a6 * a6 * a6 + a7 * a7 * a7 + a8 * a8 * a8]
      (e1 := PExpr.add (PExpr.mul (pc 3) (psq (PExpr.mul (pc 6) (psq p0))))
        (PExpr.mul (PExpr.mul (pc 4) (pc 0)) p1))
      (e2 := PExpr.mul (pc 108) (psq (psq p0))) (by decide)
  have key := combine28 (n * n * n) (n * n)
    (absR (a1 + a2)) (absR (a1 + a3)) (absR (a1 + a4)) (absR (a1 + a5)) (absR (a1 + a6)) (absR (a1 + a7)) (absR (a1 + a8))
    (absR (a2 + a3)) (absR (a2 + a4)) (absR (a2 + a5)) (absR (a2 + a6)) (absR (a2 + a7)) (absR (a2 + a8))
    (absR (a3 + a4)) (absR (a3 + a5)) (absR (a3 + a6)) (absR (a3 + a7)) (absR (a3 + a8))
    (absR (a4 + a5)) (absR (a4 + a6)) (absR (a4 + a7)) (absR (a4 + a8))
    (absR (a5 + a6)) (absR (a5 + a7)) (absR (a5 + a8))
    (absR (a6 + a7)) (absR (a6 + a8)) (absR (a7 + a8))
    ((a1 + a2) * (a1 + a2)) ((a1 + a3) * (a1 + a3)) ((a1 + a4) * (a1 + a4)) ((a1 + a5) * (a1 + a5)) ((a1 + a6) * (a1 + a6)) ((a1 + a7) * (a1 + a7)) ((a1 + a8) * (a1 + a8))
    ((a2 + a3) * (a2 + a3)) ((a2 + a4) * (a2 + a4)) ((a2 + a5) * (a2 + a5)) ((a2 + a6) * (a2 + a6)) ((a2 + a7) * (a2 + a7)) ((a2 + a8) * (a2 + a8))
    ((a3 + a4) * (a3 + a4)) ((a3 + a5) * (a3 + a5)) ((a3 + a6) * (a3 + a6)) ((a3 + a7) * (a3 + a7)) ((a3 + a8) * (a3 + a8))
    ((a4 + a5) * (a4 + a5)) ((a4 + a6) * (a4 + a6)) ((a4 + a7) * (a4 + a7)) ((a4 + a8) * (a4 + a8))
    ((a5 + a6) * (a5 + a6)) ((a5 + a7) * (a5 + a7)) ((a5 + a8) * (a5 + a8))
    ((a6 + a7) * (a6 + a7)) ((a6 + a8) * (a6 + a8)) ((a7 + a8) * (a7 + a8))
    t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27
    hS2 hS4
  rcases COrdRing.le_or_gt n COrdRing.zero with hle | hpos
  · have hz : n = COrdRing.zero := COrdRing.le_antisymm hle hn
    have b0 := e7_weight_bound n a1 a2 a3 a4 a5 a6 a7 a8 hn h0 h2
    have b1 := e7_weight_bound n a1 a3 a2 a4 a5 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b2 := e7_weight_bound n a1 a4 a2 a3 a5 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b3 := e7_weight_bound n a1 a5 a2 a3 a4 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b4 := e7_weight_bound n a1 a6 a2 a3 a4 a5 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b5 := e7_weight_bound n a1 a7 a2 a3 a4 a5 a6 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b6 := e7_weight_bound n a1 a8 a2 a3 a4 a5 a6 a7 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b7 := e7_weight_bound n a2 a3 a1 a4 a5 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b8 := e7_weight_bound n a2 a4 a1 a3 a5 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b9 := e7_weight_bound n a2 a5 a1 a3 a4 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b10 := e7_weight_bound n a2 a6 a1 a3 a4 a5 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b11 := e7_weight_bound n a2 a7 a1 a3 a4 a5 a6 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b12 := e7_weight_bound n a2 a8 a1 a3 a4 a5 a6 a7 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b13 := e7_weight_bound n a3 a4 a1 a2 a5 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b14 := e7_weight_bound n a3 a5 a1 a2 a4 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b15 := e7_weight_bound n a3 a6 a1 a2 a4 a5 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b16 := e7_weight_bound n a3 a7 a1 a2 a4 a5 a6 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b17 := e7_weight_bound n a3 a8 a1 a2 a4 a5 a6 a7 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b18 := e7_weight_bound n a4 a5 a1 a2 a3 a6 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b19 := e7_weight_bound n a4 a6 a1 a2 a3 a5 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b20 := e7_weight_bound n a4 a7 a1 a2 a3 a5 a6 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b21 := e7_weight_bound n a4 a8 a1 a2 a3 a5 a6 a7 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b22 := e7_weight_bound n a5 a6 a1 a2 a3 a4 a7 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b23 := e7_weight_bound n a5 a7 a1 a2 a3 a4 a6 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b24 := e7_weight_bound n a5 a8 a1 a2 a3 a4 a6 a7 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b25 := e7_weight_bound n a6 a7 a1 a2 a3 a4 a5 a8 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b26 := e7_weight_bound n a6 a8 a1 a2 a3 a4 a5 a7 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    have b27 := e7_weight_bound n a7 a8 a1 a2 a3 a4 a5 a6 hn (by rw [← h0]; ac_rfl) (by rw [← h2]; ac_rfl)
    rw [hz, COrdRing.mul_zero] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 ⊢
    have hb := add_le_add'
      (add_le_add' (add_le_add' (add_le_add' b0 (add_le_add' b1 b2)) (add_le_add' (add_le_add' b3 b4) (add_le_add' b5 b6)))
        (add_le_add' (add_le_add' b7 (add_le_add' b8 b9)) (add_le_add' (add_le_add' b10 b11) (add_le_add' b12 b13))))
      (add_le_add' (add_le_add' (add_le_add' b14 (add_le_add' b15 b16)) (add_le_add' (add_le_add' b17 b18) (add_le_add' b19 b20)))
        (add_le_add' (add_le_add' b21 (add_le_add' b22 b23)) (add_le_add' (add_le_add' b24 b25) (add_le_add' b26 b27))))
    simp only [COrdRing.add_zero] at hb
    refine COrdRing.le_trans ?_ hb
    apply le_of_sub_eq_nonneg ?_ (COrdRing.le_refl _)
    have : (((absR (a1 + a2) + (absR (a1 + a3) + absR (a1 + a4))) + ((absR (a1 + a5) + absR (a1 + a6)) + (absR (a1 + a7) + absR (a1 + a8)))) +
      ((absR (a2 + a3) + (absR (a2 + a4) + absR (a2 + a5))) + ((absR (a2 + a6) + absR (a2 + a7)) + (absR (a2 + a8) + absR (a3 + a4))))) +
      (((absR (a3 + a5) + (absR (a3 + a6) + absR (a3 + a7))) + ((absR (a3 + a8) + absR (a4 + a5)) + (absR (a4 + a6) + absR (a4 + a7)))) +
      ((absR (a4 + a8) + (absR (a5 + a6) + absR (a5 + a7))) + ((absR (a5 + a8) + absR (a6 + a7)) + (absR (a6 + a8) + absR (a7 + a8))))) =
      absR (a1 + a2) + absR (a1 + a3) + absR (a1 + a4) + absR (a1 + a5) +
      absR (a1 + a6) + absR (a1 + a7) + absR (a1 + a8) + absR (a2 + a3) +
      absR (a2 + a4) + absR (a2 + a5) + absR (a2 + a6) + absR (a2 + a7) +
      absR (a2 + a8) + absR (a3 + a4) + absR (a3 + a5) + absR (a3 + a6) +
      absR (a3 + a7) + absR (a3 + a8) + absR (a4 + a5) + absR (a4 + a6) +
      absR (a4 + a7) + absR (a4 + a8) + absR (a5 + a6) + absR (a5 + a7) +
      absR (a5 + a8) + absR (a6 + a7) + absR (a6 + a8) + absR (a7 + a8) := by ac_rfl
    rw [this, r_sub_self]
  · have hc_pos : COrdRing.zero < ofNatR 32 * (n * n * n) :=
      r_mul_pos (r_pos_nat 32 (by decide)) (r_mul_pos (r_mul_pos hpos hpos) hpos)
    have hmul : ofNatR 32 * (n * n * n) * (ofNatR 30 * n) =
        ofNatR 960 * ((n * n) * (n * n)) :=
      poly_eq_of_norm [n]
        (e1 := PExpr.mul (PExpr.mul (pc 32) (PExpr.mul (psq p0) p0)) (PExpr.mul (pc 30) p0))
        (e2 := PExpr.mul (pc 960) (psq (psq p0))) (by decide)
    exact COrdRing.le_of_mul_le_mul_left hc_pos (by rwa [hmul])

theorem pair_le {a b : R} (hb : absR a ≤ b) : absR (b - a) + absR (b + a) = ofNatR 2 * b := by
  rcases absR_cases a with ⟨ha, hae⟩ | ⟨ha, hae⟩
  · rw [hae] at hb
    have h1 : COrdRing.zero ≤ b - a := r_sub_nonneg_of_le hb
    have h2 : COrdRing.zero ≤ b + a := COrdRing.add_nonneg (COrdRing.le_trans ha hb) ha
    rw [absR_of_nonneg h1, absR_of_nonneg h2]
    exact poly_eq_of_norm [a, b]
      (e1 := PExpr.add (PExpr.sub p1 p0) (PExpr.add p1 p0)) (e2 := PExpr.mul (pc 2) p1) (by decide)
  · rw [hae] at hb
    have h1 : COrdRing.zero ≤ b + a := by
      have := r_sub_nonneg_of_le hb
      rwa [show b - (-a) = b + a from
        poly_eq_of_norm [a, b] (e1 := PExpr.sub p1 (PExpr.neg p0)) (e2 := PExpr.add p1 p0) (by decide)] at this
    have hb0 : COrdRing.zero ≤ b := COrdRing.le_trans (r_nonneg_of_neg_nonpos (COrdRing.le_of_lt ha)) hb
    have h2 : COrdRing.zero ≤ b - a := by
      rw [COrdRing.sub_eq]
      exact COrdRing.add_nonneg hb0 (r_nonneg_of_neg_nonpos (COrdRing.le_of_lt ha))
    rw [absR_of_nonneg h2, absR_of_nonneg h1]
    exact poly_eq_of_norm [a, b]
      (e1 := PExpr.add (PExpr.sub p1 p0) (PExpr.add p1 p0)) (e2 := PExpr.mul (pc 2) p1) (by decide)

/-- Cauchy-Schwarz for fifteen terms. -/
theorem cs15 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 : R) :
    (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14) *
      (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14) ≤
    ofNatR 15 * (s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3 + s4 * s4 + s5 * s5 + s6 * s6 + s7 * s7 +
      s8 * s8 + s9 * s9 + s10 * s10 + s11 * s11 + s12 * s12 + s13 * s13 + s14 * s14) := by
  have h := cs_list [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]
  have hlen : ([s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14] : List R).length = 15 := rfl
  rw [hlen] at h
  simp only [List.map, sumL, COrdRing.add_zero] at h
  have e1 : s0 + (s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + (s9 + (s10 + (s11 + (s12 + (s13 + s14))))))))))))) =
      s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14 := by ac_rfl
  have e2 : s0 * s0 + (s1 * s1 + (s2 * s2 + (s3 * s3 + (s4 * s4 + (s5 * s5 + (s6 * s6 + (s7 * s7 +
      (s8 * s8 + (s9 * s9 + (s10 * s10 + (s11 * s11 + (s12 * s12 + (s13 * s13 + s14 * s14))))))))))))) =
      s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3 + s4 * s4 + s5 * s5 + s6 * s6 + s7 * s7 +
      s8 * s8 + s9 * s9 + s10 * s10 + s11 * s11 + s12 * s12 + s13 * s13 + s14 * s14 := by ac_rfl
  rwa [e1, e2] at h

/-- Final quadratic step of regime A. -/
theorem e6_regime_A_final (G Q b : R) (hc : G * G ≤ ofNatR 15 * (ofNatR 4 * Q)) :
    ofNatR 3 * ((G + ofNatR 12 * b) * (G + ofNatR 12 * b)) ≤
      ofNatR 400 * (Q + ofNatR 2 * (b * b)) := by
  have h1 : ofNatR 33 * (ofNatR 3 * ((G + ofNatR 12 * b) * (G + ofNatR 12 * b))) ≤
      ofNatR 33 * (ofNatR 400 * (Q + ofNatR 2 * (b * b))) := by
    have k1 := sq_nn (ofNatR 11 * G - ofNatR 108 * b)
    have k2 : COrdRing.zero ≤ ofNatR 220 * (ofNatR 15 * (ofNatR 4 * Q) - G * G) :=
      mul_nn (ofNatR_nonneg 220) (r_sub_nonneg_of_le hc)
    have k3 : COrdRing.zero ≤ ofNatR 480 * (b * b) := mul_nn (ofNatR_nonneg 480) (sq_nn b)
    apply r_le_of_sub_nonneg
    have heq : ofNatR 33 * (ofNatR 400 * (Q + ofNatR 2 * (b * b))) -
        ofNatR 33 * (ofNatR 3 * ((G + ofNatR 12 * b) * (G + ofNatR 12 * b))) =
      ofNatR 220 * (ofNatR 15 * (ofNatR 4 * Q) - G * G) +
        ((ofNatR 11 * G - ofNatR 108 * b) * (ofNatR 11 * G - ofNatR 108 * b) +
          ofNatR 480 * (b * b)) :=
      poly_eq_of_norm [G, Q, b]
        (e1 := PExpr.sub
          (PExpr.mul (pc 33) (PExpr.mul (pc 400) (PExpr.add p1 (PExpr.mul (pc 2) (psq p2)))))
          (PExpr.mul (pc 33) (PExpr.mul (pc 3) (psq (PExpr.add p0 (PExpr.mul (pc 12) p2))))))
        (e2 := PExpr.add
          (PExpr.mul (pc 220) (PExpr.sub (PExpr.mul (pc 15) (PExpr.mul (pc 4) p1)) (psq p0)))
          (PExpr.add
            (psq (PExpr.sub (PExpr.mul (pc 11) p0) (PExpr.mul (pc 108) p2)))
            (PExpr.mul (pc 480) (psq p2))))
        (by decide)
    rw [heq]
    exact COrdRing.add_nonneg k2 (COrdRing.add_nonneg k1 k3)
  exact r_le_of_mul_nat_le 33 (by decide) h1

theorem e6_quadratic_identity (a1 a2 a3 a4 a5 a6 : R)
    (h0 : a1 + a2 + a3 + a4 + a5 + a6 = COrdRing.zero) :
    (a1 + a2) * (a1 + a2) + (a1 + a3) * (a1 + a3) + (a1 + a4) * (a1 + a4) + (a1 + a5) * (a1 + a5) +
    (a1 + a6) * (a1 + a6) + (a2 + a3) * (a2 + a3) + (a2 + a4) * (a2 + a4) + (a2 + a5) * (a2 + a5) +
    (a2 + a6) * (a2 + a6) + (a3 + a4) * (a3 + a4) + (a3 + a5) * (a3 + a5) + (a3 + a6) * (a3 + a6) +
    (a4 + a5) * (a4 + a5) + (a4 + a6) * (a4 + a6) + (a5 + a6) * (a5 + a6) =
      ofNatR 4 * (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6) := by
  have h := sumPairs_sq_eq [a1, a2, a3, a4, a5, a6]
  have hlen : ([a1, a2, a3, a4, a5, a6] : List R).length = 6 := rfl
  rw [hlen] at h
  have hsub := congrArg (fun t => t - ofNatR 2 * sumL ([a1, a2, a3, a4, a5, a6].map (fun x => x * x))) h
  have lhs_eq : sumPairs (fun a b => (a + b) * (a + b)) [a1, a2, a3, a4, a5, a6] =
      ofNatR 4 * sumL ([a1, a2, a3, a4, a5, a6].map (fun x => x * x)) +
        sumL [a1, a2, a3, a4, a5, a6] * sumL [a1, a2, a3, a4, a5, a6] := by
    rw [r_add_sub_cancel] at hsub
    rw [hsub]
    exact poly_eq_of_norm [sumL ([a1, a2, a3, a4, a5, a6].map (fun x => x * x)),
      sumL [a1, a2, a3, a4, a5, a6]]
      (e1 := PExpr.sub (PExpr.add (PExpr.mul (pc 6) p0) (psq p1)) (PExpr.mul (pc 2) p0))
      (e2 := PExpr.add (PExpr.mul (pc 4) p0) (psq p1)) (by decide)
  simp only [sumPairs, List.map, sumL, COrdRing.add_zero] at lhs_eq
  rw [show (a1 + a2) * (a1 + a2) + (a1 + a3) * (a1 + a3) + (a1 + a4) * (a1 + a4) + (a1 + a5) * (a1 + a5) +
      (a1 + a6) * (a1 + a6) + (a2 + a3) * (a2 + a3) + (a2 + a4) * (a2 + a4) + (a2 + a5) * (a2 + a5) +
      (a2 + a6) * (a2 + a6) + (a3 + a4) * (a3 + a4) + (a3 + a5) * (a3 + a5) + (a3 + a6) * (a3 + a6) +
      (a4 + a5) * (a4 + a5) + (a4 + a6) * (a4 + a6) + (a5 + a6) * (a5 + a6) =
    (((a1 + a2) * (a1 + a2) + ((a1 + a3) * (a1 + a3) + ((a1 + a4) * (a1 + a4) +
      ((a1 + a5) * (a1 + a5) + (a1 + a6) * (a1 + a6))))) +
      (((a2 + a3) * (a2 + a3) + ((a2 + a4) * (a2 + a4) + ((a2 + a5) * (a2 + a5) + (a2 + a6) * (a2 + a6)))) +
        (((a3 + a4) * (a3 + a4) + ((a3 + a5) * (a3 + a5) + (a3 + a6) * (a3 + a6))) +
          (((a4 + a5) * (a4 + a5) + (a4 + a6) * (a4 + a6)) + (a5 + a6) * (a5 + a6))))) by ac_rfl]
  rw [lhs_eq]
  have e1 : a1 * a1 + (a2 * a2 + (a3 * a3 + (a4 * a4 + (a5 * a5 + a6 * a6)))) =
      a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 := by ac_rfl
  have e2 : a1 + (a2 + (a3 + (a4 + (a5 + a6)))) = a1 + a2 + a3 + a4 + a5 + a6 := by ac_rfl
  rw [e1, e2, h0, COrdRing.mul_zero, COrdRing.add_zero]

/-- `27` restricted to `SU(6) x SU(2)`: weights `a_i + a_j` (15) and `-a_i ± b` (12). -/
def absSum27 (a1 a2 a3 a4 a5 a6 b : R) : R :=
    (absR (a1 + a2) + absR (a1 + a3) + absR (a1 + a4) + absR (a1 + a5) +
      absR (a1 + a6) + absR (a2 + a3) + absR (a2 + a4) + absR (a2 + a5) +
      absR (a2 + a6) + absR (a3 + a4) + absR (a3 + a5) + absR (a3 + a6) +
      absR (a4 + a5) + absR (a4 + a6) + absR (a5 + a6)) +
    ((absR (b - a1) + absR (b + a1)) + (absR (b - a2) + absR (b + a2)) + (absR (b - a3) + absR (b + a3)) +
      (absR (b - a4) + absR (b + a4)) + (absR (b - a5) + absR (b + a5)) + (absR (b - a6) + absR (b + a6)))

/-- Regime A: all `|a_i| ≤ b`. -/
theorem e6_regime_A (a1 a2 a3 a4 a5 a6 b : R)
    (h0 : a1 + a2 + a3 + a4 + a5 + a6 = COrdRing.zero)
    (h1 : absR a1 ≤ b) (h2 : absR a2 ≤ b) (h3 : absR a3 ≤ b)
    (h4 : absR a4 ≤ b) (h5 : absR a5 ≤ b) (h6 : absR a6 ≤ b) :
    ofNatR 3 * (absSum27 a1 a2 a3 a4 a5 a6 b * absSum27 a1 a2 a3 a4 a5 a6 b) ≤
      ofNatR 400 * (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 + ofNatR 2 * (b * b)) := by
  unfold absSum27
  rw [pair_le h1, pair_le h2, pair_le h3, pair_le h4, pair_le h5, pair_le h6]
  have hc := cs15 (absR (a1 + a2)) (absR (a1 + a3)) (absR (a1 + a4)) (absR (a1 + a5)) (absR (a1 + a6))
    (absR (a2 + a3)) (absR (a2 + a4)) (absR (a2 + a5)) (absR (a2 + a6))
    (absR (a3 + a4)) (absR (a3 + a5)) (absR (a3 + a6))
    (absR (a4 + a5)) (absR (a4 + a6)) (absR (a5 + a6))
  simp only [absR_sq] at hc
  rw [e6_quadratic_identity a1 a2 a3 a4 a5 a6 h0] at hc
  have hf := e6_regime_A_final _ _ b hc
  have e : ∀ G : R, G + (ofNatR 2 * b + ofNatR 2 * b + ofNatR 2 * b + ofNatR 2 * b +
      ofNatR 2 * b + ofNatR 2 * b) = G + ofNatR 12 * b := fun G =>
    poly_eq_of_norm [G, b]
      (e1 := PExpr.add p0 (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add
        (PExpr.mul (pc 2) p1) (PExpr.mul (pc 2) p1)) (PExpr.mul (pc 2) p1))
        (PExpr.mul (pc 2) p1)) (PExpr.mul (pc 2) p1)) (PExpr.mul (pc 2) p1)))
      (e2 := PExpr.add p0 (PExpr.mul (pc 12) p1)) (by decide)
  rwa [e]

/-- Regime B: `-a_6 > b`, in a chamber where `2b` is the largest root value. -/
theorem e6_regime_B (a1 a2 a3 a4 a5 a6 b : R) (hb : COrdRing.zero ≤ b)
    (h0 : a1 + a2 + a3 + a4 + a5 + a6 = COrdRing.zero) (h6 : b < -a6)
    (d1 : a1 - a6 ≤ ofNatR 2 * b) (d2 : a2 - a6 ≤ ofNatR 2 * b) (d3 : a3 - a6 ≤ ofNatR 2 * b)
    (d4 : a4 - a6 ≤ ofNatR 2 * b) (d5 : a5 - a6 ≤ ofNatR 2 * b)
    (t12 : -b ≤ a1 + a2 + a6) (t13 : -b ≤ a1 + a3 + a6) (t14 : -b ≤ a1 + a4 + a6)
    (t15 : -b ≤ a1 + a5 + a6) (t23 : -b ≤ a2 + a3 + a6) (t24 : -b ≤ a2 + a4 + a6)
    (t25 : -b ≤ a2 + a5 + a6) (t34 : -b ≤ a3 + a4 + a6) (t35 : -b ≤ a3 + a5 + a6)
    (t45 : -b ≤ a4 + a5 + a6) :
    absSum27 a1 a2 a3 a4 a5 a6 b = ofNatR 10 * b - ofNatR 10 * a6 ∧
    ofNatR 3 * (absSum27 a1 a2 a3 a4 a5 a6 b * absSum27 a1 a2 a3 a4 a5 a6 b) ≤
      ofNatR 400 * (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 + ofNatR 2 * (b * b)) := by
  have pair_nn : ∀ {x : R}, -b ≤ x + a6 → COrdRing.zero ≤ x := fun {x} ht => by
    apply r_le_of_sub_nonneg
    rw [r_sub_zero]
    have h1 := r_sub_nonneg_of_le ht
    have h2 := r_sub_pos_of_lt h6
    have heq : x = (x + a6 - (-b)) + ((-a6) - b) :=
      poly_eq_of_norm [x, a6, b]
        (e1 := p0)
        (e2 := PExpr.add (PExpr.sub (PExpr.add p0 p1) (PExpr.neg p2)) (PExpr.sub (PExpr.neg p1) p2))
        (by decide)
    rw [heq]; exact COrdRing.add_nonneg h1 (COrdRing.le_of_lt h2)
  have pair_np : ∀ {x : R}, x - a6 ≤ ofNatR 2 * b → x + a6 ≤ COrdRing.zero := fun {x} hd => by
    apply r_le_of_sub_nonneg
    have h1 := r_sub_nonneg_of_le hd
    have h2 := COrdRing.mul_le_mul_left (ofNatR_nonneg 2) (COrdRing.le_of_lt (r_sub_pos_of_lt h6))
    rw [COrdRing.mul_zero] at h2
    have heq : COrdRing.zero - (x + a6) = (ofNatR 2 * b - (x - a6)) + ofNatR 2 * ((-a6) - b) :=
      poly_eq_of_norm [x, a6, b]
        (e1 := PExpr.sub (pc 0) (PExpr.add p0 p1))
        (e2 := PExpr.add
          (PExpr.sub (PExpr.mul (pc 2) p2) (PExpr.sub p0 p1))
          (PExpr.mul (pc 2) (PExpr.sub (PExpr.neg p1) p2)))
        (by decide)
    rw [heq]; exact COrdRing.add_nonneg h1 h2
  have bm_nn : ∀ {x : R}, x - a6 ≤ ofNatR 2 * b → COrdRing.zero ≤ b - x := fun {x} hd => by
    have h1 := r_sub_nonneg_of_le hd
    have h2 := COrdRing.le_of_lt (r_sub_pos_of_lt h6)
    have heq : b - x = (ofNatR 2 * b - (x - a6)) + ((-a6) - b) :=
      poly_eq_of_norm [x, a6, b]
        (e1 := PExpr.sub p2 p0)
        (e2 := PExpr.add (PExpr.sub (PExpr.mul (pc 2) p2) (PExpr.sub p0 p1)) (PExpr.sub (PExpr.neg p1) p2))
        (by decide)
    rw [heq]; exact COrdRing.add_nonneg h1 h2
  -- 3(b + x) = sum_{j}(x + y_j + a6 + b) + 3(-a6 - b) + 2b - sum(all)
  have bpa_clean : ∀ {x y z u w : R}, x + y + z + u + w + a6 = COrdRing.zero →
      -b ≤ x + y + a6 → -b ≤ x + z + a6 → -b ≤ x + u + a6 → -b ≤ x + w + a6 →
      COrdRing.zero ≤ b + x :=
    fun {x y z u w} hs hy hz hu hw => by
      have k1 := r_sub_nonneg_of_le hy
      have k2 := r_sub_nonneg_of_le hz
      have k3 := r_sub_nonneg_of_le hu
      have k4 := r_sub_nonneg_of_le hw
      have k5 := mul_nn (ofNatR_nonneg 3) (COrdRing.le_of_lt (r_sub_pos_of_lt h6))
      have k6 := mul_nn (ofNatR_nonneg 2) hb
      have h3 : COrdRing.zero ≤ ofNatR 3 * (b + x) := by
        have hid : ofNatR 3 * (b + x) =
            ((x + y + a6) - (-b)) + ((x + z + a6) - (-b)) +
              ((x + u + a6) - (-b)) + ((x + w + a6) - (-b)) +
              ofNatR 3 * ((-a6) - b) + ofNatR 2 * b - (x + y + z + u + w + a6) :=
          poly_eq_of_norm [x, y, z, u, w, a6, b]
            (e1 := PExpr.mul (pc 3) (PExpr.add p6 p0))
            (e2 := PExpr.sub
              (PExpr.add
                (PExpr.add
                  (PExpr.add
                    (PExpr.add
                      (PExpr.add
                        (PExpr.sub (PExpr.add (PExpr.add p0 p1) p5) (PExpr.neg p6))
                        (PExpr.sub (PExpr.add (PExpr.add p0 p2) p5) (PExpr.neg p6)))
                      (PExpr.sub (PExpr.add (PExpr.add p0 p3) p5) (PExpr.neg p6)))
                    (PExpr.sub (PExpr.add (PExpr.add p0 p4) p5) (PExpr.neg p6)))
                  (PExpr.mul (pc 3) (PExpr.sub (PExpr.neg p5) p6)))
                (PExpr.mul (pc 2) p6))
              (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add p0 p1) p2) p3) p4) p5))
            (by decide)
        rw [hid, hs, r_sub_zero]
        exact COrdRing.add_nonneg
          (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg k1 k2) k3) k4) k5)
          k6
      exact r_le_of_mul_nat_le 3 (by decide) (by rw [COrdRing.mul_zero]; exact h3)
  have e : absSum27 a1 a2 a3 a4 a5 a6 b = ofNatR 10 * b - ofNatR 10 * a6 := by
    unfold absSum27
    rw [absR_of_nonneg (pair_nn t12), absR_of_nonneg (pair_nn t13), absR_of_nonneg (pair_nn t14),
        absR_of_nonneg (pair_nn t15), absR_of_nonpos (pair_np d1),
        absR_of_nonneg (pair_nn t23), absR_of_nonneg (pair_nn t24), absR_of_nonneg (pair_nn t25),
        absR_of_nonpos (pair_np d2),
        absR_of_nonneg (pair_nn t34), absR_of_nonneg (pair_nn t35),
        absR_of_nonpos (pair_np d3),
        absR_of_nonneg (pair_nn t45),
        absR_of_nonpos (pair_np d4),
        absR_of_nonpos (pair_np d5)]
    rw [absR_of_nonneg (bm_nn d1), absR_of_nonneg (bpa_clean h0 t12 t13 t14 t15)]
    rw [absR_of_nonneg (bm_nn d2), absR_of_nonneg (bpa_clean (show a2 + a1 + a3 + a4 + a5 + a6 = COrdRing.zero by rw [← h0]; ac_rfl) (by rw [COrdRing.add_comm a2 a1]; exact t12) t23 t24 t25)]
    rw [absR_of_nonneg (bm_nn d3), absR_of_nonneg (bpa_clean (show a3 + a1 + a2 + a4 + a5 + a6 = COrdRing.zero by rw [← h0]; ac_rfl) (by rw [COrdRing.add_comm a3 a1]; exact t13) (by rw [COrdRing.add_comm a3 a2]; exact t23) t34 t35)]
    rw [absR_of_nonneg (bm_nn d4), absR_of_nonneg (bpa_clean (show a4 + a1 + a2 + a3 + a5 + a6 = COrdRing.zero by rw [← h0]; ac_rfl) (by rw [COrdRing.add_comm a4 a1]; exact t14) (by rw [COrdRing.add_comm a4 a2]; exact t24) (by rw [COrdRing.add_comm a4 a3]; exact t34) t45)]
    rw [absR_of_nonneg (bm_nn d5), absR_of_nonneg (bpa_clean (show a5 + a1 + a2 + a3 + a4 + a6 = COrdRing.zero by rw [← h0]; ac_rfl) (by rw [COrdRing.add_comm a5 a1]; exact t15) (by rw [COrdRing.add_comm a5 a2]; exact t25) (by rw [COrdRing.add_comm a5 a3]; exact t35) (by rw [COrdRing.add_comm a5 a4]; exact t45))]
    rw [absR_of_nonneg (by
      rw [COrdRing.sub_eq]
      exact COrdRing.add_nonneg hb (COrdRing.le_trans hb (COrdRing.le_of_lt h6)))]
    rw [absR_of_nonpos (by
      apply r_le_of_sub_nonneg
      rw [show COrdRing.zero - (b + a6) = (-a6) - b from
        poly_eq_of_norm [b, a6] (e1 := PExpr.sub (pc 0) (PExpr.add p0 p1)) (e2 := PExpr.sub (PExpr.neg p1) p0) (by decide)]
      exact COrdRing.le_of_lt (r_sub_pos_of_lt h6))]
    have hsum_id :
        (a1 + a2) + (a1 + a3) + (a1 + a4) + (a1 + a5) + -(a1 + a6) +
        (a2 + a3) + (a2 + a4) + (a2 + a5) + -(a2 + a6) +
        (a3 + a4) + (a3 + a5) + -(a3 + a6) +
        (a4 + a5) + -(a4 + a6) + -(a5 + a6) =
        ofNatR 3 * (a1 + a2 + a3 + a4 + a5 + a6) - ofNatR 8 * a6 :=
      poly_eq_of_norm [a1, a2, a3, a4, a5, a6, b]
        (e1 := PExpr.add
          (PExpr.add
            (PExpr.add
              (PExpr.add
                (PExpr.add
                  (PExpr.add
                    (PExpr.add
                      (PExpr.add
                        (PExpr.add
                          (PExpr.add
                            (PExpr.add
                              (PExpr.add
                                (PExpr.add
                                  (PExpr.add (PExpr.add p0 p1) (PExpr.add p0 p2))
                                  (PExpr.add p0 p3))
                                (PExpr.add p0 p4))
                              (PExpr.neg (PExpr.add p0 p5)))
                            (PExpr.add p1 p2))
                          (PExpr.add p1 p3))
                        (PExpr.add p1 p4))
                      (PExpr.neg (PExpr.add p1 p5)))
                    (PExpr.add p2 p3))
                  (PExpr.add p2 p4))
                (PExpr.neg (PExpr.add p2 p5)))
              (PExpr.add p3 p4))
            (PExpr.neg (PExpr.add p3 p5)))
          (PExpr.neg (PExpr.add p4 p5)))
        (e2 := PExpr.sub
          (PExpr.mul (pc 3) (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add p0 p1) p2) p3) p4) p5))
          (PExpr.mul (pc 8) p5))
        (by decide)
    have hsum_b :
        ((b - a1) + (b + a1)) + ((b - a2) + (b + a2)) + ((b - a3) + (b + a3)) +
        ((b - a4) + (b + a4)) + ((b - a5) + (b + a5)) + ((b - a6) + -(b + a6)) =
        ofNatR 10 * b - ofNatR 2 * a6 :=
      poly_eq_of_norm [a1, a2, a3, a4, a5, a6, b]
        (e1 := PExpr.add
          (PExpr.add
            (PExpr.add
              (PExpr.add
                (PExpr.add (PExpr.add (PExpr.sub p6 p0) (PExpr.add p6 p0))
                  (PExpr.add (PExpr.sub p6 p1) (PExpr.add p6 p1)))
                (PExpr.add (PExpr.sub p6 p2) (PExpr.add p6 p2)))
              (PExpr.add (PExpr.sub p6 p3) (PExpr.add p6 p3)))
            (PExpr.add (PExpr.sub p6 p4) (PExpr.add p6 p4)))
          (PExpr.add (PExpr.sub p6 p5) (PExpr.neg (PExpr.add p6 p5))))
        (e2 := PExpr.sub (PExpr.mul (pc 10) p6) (PExpr.mul (pc 2) p5))
        (by decide)
    rw [hsum_id, hsum_b]
    have hfin : (ofNatR 3 * (a1 + a2 + a3 + a4 + a5 + a6) - ofNatR 8 * a6) +
        (ofNatR 10 * b - ofNatR 2 * a6) =
        (ofNatR 10 * b - ofNatR 10 * a6) + ofNatR 3 * (a1 + a2 + a3 + a4 + a5 + a6) :=
      poly_eq_of_norm [a1 + a2 + a3 + a4 + a5 + a6, a6, b]
        (e1 := PExpr.add (PExpr.sub (PExpr.mul (pc 3) p0) (PExpr.mul (pc 8) p1))
          (PExpr.sub (PExpr.mul (pc 10) p2) (PExpr.mul (pc 2) p1)))
        (e2 := PExpr.add (PExpr.sub (PExpr.mul (pc 10) p2) (PExpr.mul (pc 10) p1))
          (PExpr.mul (pc 3) p0))
        (by decide)
    rw [hfin, h0, COrdRing.mul_zero, COrdRing.add_zero]
  refine ⟨e, ?_⟩
  rw [e]
  have hcs5 := cs_list [a1, a2, a3, a4, a5]
  have hlen5 : ([a1, a2, a3, a4, a5] : List R).length = 5 := rfl
  rw [hlen5] at hcs5
  simp only [List.map, sumL, COrdRing.add_zero] at hcs5
  have hsum5 : a1 + (a2 + (a3 + (a4 + a5))) = -a6 := by
    have := congrArg (fun t => t - a6) h0
    have lhs : (a1 + a2 + a3 + a4 + a5 + a6) - a6 = a1 + (a2 + (a3 + (a4 + a5))) := by
      rw [r_add_sub_cancel]; ac_rfl
    rwa [lhs, r_zero_sub] at this
  rw [hsum5, COrdRing.neg_mul, r_mul_neg, COrdRing.neg_neg] at hcs5
  have hcs5' : a6 * a6 ≤ ofNatR 5 * (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5) := by
    have : a1 * a1 + (a2 * a2 + (a3 * a3 + (a4 * a4 + a5 * a5))) =
        a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 := by ac_rfl
    rwa [this] at hcs5
  have k := sq_nn (ofNatR 3 * a6 + ofNatR 5 * b)
  have hcs_nn : COrdRing.zero ≤ ofNatR 80 * (ofNatR 5 * (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5) - a6 * a6) :=
    mul_nn (ofNatR_nonneg 80) (r_sub_nonneg_of_le hcs5')
  apply r_le_of_sub_nonneg
  have hid : ofNatR 400 * (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 + ofNatR 2 * (b * b)) -
      ofNatR 3 * ((ofNatR 10 * b - ofNatR 10 * a6) * (ofNatR 10 * b - ofNatR 10 * a6)) =
    ofNatR 20 * ((ofNatR 3 * a6 + ofNatR 5 * b) * (ofNatR 3 * a6 + ofNatR 5 * b)) +
      ofNatR 80 * (ofNatR 5 * (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5) - a6 * a6) :=
    poly_eq_of_norm [a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5, a6, b]
      (e1 := PExpr.sub
        (PExpr.mul (pc 400) (PExpr.add (PExpr.add p0 (psq p1)) (PExpr.mul (pc 2) (psq p2))))
        (PExpr.mul (pc 3) (psq (PExpr.sub (PExpr.mul (pc 10) p2) (PExpr.mul (pc 10) p1)))))
      (e2 := PExpr.add
        (PExpr.mul (pc 20) (psq (PExpr.add (PExpr.mul (pc 3) p1) (PExpr.mul (pc 5) p2))))
        (PExpr.mul (pc 80) (PExpr.sub (PExpr.mul (pc 5) p0) (psq p1))))
      (by decide)
  rw [hid]
  exact COrdRing.add_nonneg (mul_nn (ofNatR_nonneg 20) k) hcs_nn

theorem absR_le_iff {x b : R} : absR x ≤ b ↔ (-b ≤ x ∧ x ≤ b) := by
  rcases absR_cases x with ⟨hx, h⟩ | ⟨hx, h⟩
  · rw [h]
    constructor
    · intro k; exact ⟨COrdRing.le_trans (r_nonpos_of_nonneg_neg (COrdRing.le_trans hx k)) hx, k⟩
    · intro k; exact k.2
  · rw [h]
    constructor
    · intro k
      refine ⟨?_, COrdRing.le_trans (COrdRing.le_of_lt hx) (COrdRing.le_trans (r_nonneg_of_neg_nonpos (COrdRing.le_of_lt hx)) k)⟩
      have := r_neg_le_neg k; rwa [COrdRing.neg_neg] at this
    · intro k
      have := r_neg_le_neg k.1; rwa [COrdRing.neg_neg] at this

theorem absR_neg (x : R) : absR (-x) = absR x := by
  rcases absR_cases x with ⟨hx, h⟩ | ⟨hx, h⟩
  · rw [h, absR_of_nonpos (r_nonpos_of_nonneg_neg hx), COrdRing.neg_neg]
  · rw [h, absR_of_nonneg (r_nonneg_of_neg_nonpos (COrdRing.le_of_lt hx))]

private theorem r_neg_add_neg (a b : R) : -a + -b = -(a + b) := (COrdRing.neg_add a b).symm
private theorem r_sub_neg_eq (a b : R) : a - -b = a + b := by rw [COrdRing.sub_eq, COrdRing.neg_neg]
private theorem r_add_neg_eq (a b : R) : a + -b = a - b := (COrdRing.sub_eq a b).symm

theorem absSum27_neg (a1 a2 a3 a4 a5 a6 b : R) :
    absSum27 (-a1) (-a2) (-a3) (-a4) (-a5) (-a6) b = absSum27 a1 a2 a3 a4 a5 a6 b := by
  unfold absSum27
  simp only [r_neg_add_neg, absR_neg, r_sub_neg_eq]
  simp only [r_add_neg_eq]
  congr 1; ac_rfl

theorem absSum27_swap1 (a1 a2 a3 a4 a5 a6 b : R) :
    absSum27 a6 a2 a3 a4 a5 a1 b = absSum27 a1 a2 a3 a4 a5 a6 b := by
  unfold absSum27
  have e : ∀ x y : R, x + y = y + x := COrdRing.add_comm
  rw [e a6 a2, e a6 a3, e a6 a4, e a6 a5, e a6 a1]
  rw [e a1 a2, e a1 a3, e a1 a4, e a1 a5, e a1 a6]
  rw [e a2 a1, e a3 a1, e a4 a1, e a5 a1]
  congr 1 <;> ac_rfl

theorem absSum27_swap2 (a1 a2 a3 a4 a5 a6 b : R) :
    absSum27 a1 a6 a3 a4 a5 a2 b = absSum27 a1 a2 a3 a4 a5 a6 b := by
  unfold absSum27
  have e : ∀ x y : R, x + y = y + x := COrdRing.add_comm
  rw [e a6 a3, e a6 a4, e a6 a5, e a6 a2]
  rw [e a2 a3, e a2 a4, e a2 a5]
  rw [e a3 a2, e a4 a2, e a5 a2]
  congr 1 <;> ac_rfl

theorem absSum27_swap3 (a1 a2 a3 a4 a5 a6 b : R) :
    absSum27 a1 a2 a6 a4 a5 a3 b = absSum27 a1 a2 a3 a4 a5 a6 b := by
  unfold absSum27
  have e : ∀ x y : R, x + y = y + x := COrdRing.add_comm
  rw [e a6 a4, e a6 a5, e a6 a3]
  rw [e a3 a4, e a3 a5]
  rw [e a4 a3, e a5 a3]
  congr 1 <;> ac_rfl

theorem absSum27_swap4 (a1 a2 a3 a4 a5 a6 b : R) :
    absSum27 a1 a2 a3 a6 a5 a4 b = absSum27 a1 a2 a3 a4 a5 a6 b := by
  unfold absSum27
  have e : ∀ x y : R, x + y = y + x := COrdRing.add_comm
  rw [e a6 a5, e a6 a4]
  rw [e a4 a5, e a5 a4]
  congr 1 <;> ac_rfl

theorem absSum27_swap5 (a1 a2 a3 a4 a5 a6 b : R) :
    absSum27 a1 a2 a3 a4 a6 a5 b = absSum27 a1 a2 a3 a4 a5 a6 b := by
  unfold absSum27
  rw [COrdRing.add_comm a6 a5]
  congr 1 <;> ac_rfl

/-- **E_6 upper bound.** For a point of `su(6) + su(2)` in a Weyl chamber where `2b` is the
largest root value of `E_6`, `(sum_27 |<mu,x>|)^2 ≤ (400/3) (sum a_i^2 + 2 b^2)`.
Since the Cartan quadratic form has `|x|^2 = (1/4)(sum a_i^2 + 2 b^2)` (in normalization
where `|alpha|^2 = 2`), this is `(sum_27 |<mu,x>|)^2 ≤ (1600/3) |x|^2`, i.e.
`c(E_6, 27) ≤ 20/9`. -/
theorem e6_abs_weight_sum_sq_le (a1 a2 a3 a4 a5 a6 b : R) (hb : COrdRing.zero ≤ b)
    (h0 : a1 + a2 + a3 + a4 + a5 + a6 = COrdRing.zero)
    (r12 : a1 - a2 ≤ ofNatR 2 * b) (r13 : a1 - a3 ≤ ofNatR 2 * b) (r14 : a1 - a4 ≤ ofNatR 2 * b) (r15 : a1 - a5 ≤ ofNatR 2 * b) (r16 : a1 - a6 ≤ ofNatR 2 * b)
    (r21 : a2 - a1 ≤ ofNatR 2 * b) (r23 : a2 - a3 ≤ ofNatR 2 * b) (r24 : a2 - a4 ≤ ofNatR 2 * b) (r25 : a2 - a5 ≤ ofNatR 2 * b) (r26 : a2 - a6 ≤ ofNatR 2 * b)
    (r31 : a3 - a1 ≤ ofNatR 2 * b) (r32 : a3 - a2 ≤ ofNatR 2 * b) (r34 : a3 - a4 ≤ ofNatR 2 * b) (r35 : a3 - a5 ≤ ofNatR 2 * b) (r36 : a3 - a6 ≤ ofNatR 2 * b)
    (r41 : a4 - a1 ≤ ofNatR 2 * b) (r42 : a4 - a2 ≤ ofNatR 2 * b) (r43 : a4 - a3 ≤ ofNatR 2 * b) (r45 : a4 - a5 ≤ ofNatR 2 * b) (r46 : a4 - a6 ≤ ofNatR 2 * b)
    (r51 : a5 - a1 ≤ ofNatR 2 * b) (r52 : a5 - a2 ≤ ofNatR 2 * b) (r53 : a5 - a3 ≤ ofNatR 2 * b) (r54 : a5 - a4 ≤ ofNatR 2 * b) (r56 : a5 - a6 ≤ ofNatR 2 * b)
    (r61 : a6 - a1 ≤ ofNatR 2 * b) (r62 : a6 - a2 ≤ ofNatR 2 * b) (r63 : a6 - a3 ≤ ofNatR 2 * b) (r64 : a6 - a4 ≤ ofNatR 2 * b) (r65 : a6 - a5 ≤ ofNatR 2 * b)
    (s123 : a1 + a2 + a3 ≤ b) (s124 : a1 + a2 + a4 ≤ b) (s125 : a1 + a2 + a5 ≤ b) (s126 : a1 + a2 + a6 ≤ b)
    (s134 : a1 + a3 + a4 ≤ b) (s135 : a1 + a3 + a5 ≤ b) (s136 : a1 + a3 + a6 ≤ b)
    (s145 : a1 + a4 + a5 ≤ b) (s146 : a1 + a4 + a6 ≤ b) (s156 : a1 + a5 + a6 ≤ b)
    (s234 : a2 + a3 + a4 ≤ b) (s235 : a2 + a3 + a5 ≤ b) (s236 : a2 + a3 + a6 ≤ b)
    (s245 : a2 + a4 + a5 ≤ b) (s246 : a2 + a4 + a6 ≤ b) (s256 : a2 + a5 + a6 ≤ b)
    (s345 : a3 + a4 + a5 ≤ b) (s346 : a3 + a4 + a6 ≤ b) (s356 : a3 + a5 + a6 ≤ b) (s456 : a4 + a5 + a6 ≤ b) :
    ofNatR 3 * (absSum27 a1 a2 a3 a4 a5 a6 b * absSum27 a1 a2 a3 a4 a5 a6 b) ≤
      ofNatR 400 * (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 + ofNatR 2 * (b * b)) := by
  have flip : ∀ {x y : R}, x - y ≤ ofNatR 2 * b → (-y) - (-x) ≤ ofNatR 2 * b := fun {x y} h => by
    have : (-y) - (-x) = x - y :=
      poly_eq_of_norm [x, y] (e1 := PExpr.sub (PExpr.neg p1) (PExpr.neg p0)) (e2 := PExpr.sub p0 p1) (by decide)
    rwa [this]
  have tri_neg : ∀ {x y z : R}, x + y + z ≤ b → -b ≤ (-x) + (-y) + (-z) := fun {x y z} h => by
    have := r_neg_le_neg h
    have heq : -(x + y + z) = (-x) + (-y) + (-z) :=
      poly_eq_of_norm [x, y, z]
        (e1 := PExpr.neg (PExpr.add (PExpr.add p0 p1) p2))
        (e2 := PExpr.add (PExpr.add (PExpr.neg p0) (PExpr.neg p1)) (PExpr.neg p2)) (by decide)
    rwa [heq] at this
  have tri_lo : ∀ {x y z u v w : R}, x + y + z + u + v + w = COrdRing.zero →
      u + v + w ≤ b → -b ≤ x + y + z := fun {x y z u v w} hs h => by
    have := r_neg_le_neg h
    have heq : -(u + v + w) = x + y + z := by
      have hsub := congrArg (fun t => t - (u + v + w)) hs
      have lhs : (x + y + z + u + v + w) - (u + v + w) = x + y + z :=
        poly_eq_of_norm [x, y, z, u, v, w]
          (e1 := PExpr.sub (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add p0 p1) p2) p3) p4) p5)
            (PExpr.add (PExpr.add p3 p4) p5))
          (e2 := PExpr.add (PExpr.add p0 p1) p2) (by decide)
      rw [lhs, r_zero_sub] at hsub
      exact hsub.symm
    rwa [heq] at this
  have neg0 : (-a1) + (-a2) + (-a3) + (-a4) + (-a5) + (-a6) = COrdRing.zero := by
    have : (-a1) + (-a2) + (-a3) + (-a4) + (-a5) + (-a6) = -(a1 + a2 + a3 + a4 + a5 + a6) := by
      simp only [r_neg_add_neg]
    rw [this, h0, r_neg_zero]
  have sqn : ∀ x : R, (-x) * (-x) = x * x := fun x => by rw [COrdRing.neg_mul, r_mul_neg, COrdRing.neg_neg]
  have c_123 : -b ≤ a1 + a2 + a3 := tri_lo h0 s456
  have c_124 : -b ≤ a1 + a2 + a4 := tri_lo (by rw [← h0]; ac_rfl) s356
  have c_125 : -b ≤ a1 + a2 + a5 := tri_lo (by rw [← h0]; ac_rfl) s346
  have c_126 : -b ≤ a1 + a2 + a6 := tri_lo (by rw [← h0]; ac_rfl) s345
  have c_134 : -b ≤ a1 + a3 + a4 := tri_lo (by rw [← h0]; ac_rfl) s256
  have c_135 : -b ≤ a1 + a3 + a5 := tri_lo (by rw [← h0]; ac_rfl) s246
  have c_136 : -b ≤ a1 + a3 + a6 := tri_lo (by rw [← h0]; ac_rfl) s245
  have c_145 : -b ≤ a1 + a4 + a5 := tri_lo (by rw [← h0]; ac_rfl) s236
  have c_146 : -b ≤ a1 + a4 + a6 := tri_lo (by rw [← h0]; ac_rfl) s235
  have c_156 : -b ≤ a1 + a5 + a6 := tri_lo (by rw [← h0]; ac_rfl) s234
  have c_234 : -b ≤ a2 + a3 + a4 := tri_lo (by rw [← h0]; ac_rfl) s156
  have c_235 : -b ≤ a2 + a3 + a5 := tri_lo (by rw [← h0]; ac_rfl) s146
  have c_236 : -b ≤ a2 + a3 + a6 := tri_lo (by rw [← h0]; ac_rfl) s145
  have c_245 : -b ≤ a2 + a4 + a5 := tri_lo (by rw [← h0]; ac_rfl) s136
  have c_246 : -b ≤ a2 + a4 + a6 := tri_lo (by rw [← h0]; ac_rfl) s135
  have c_256 : -b ≤ a2 + a5 + a6 := tri_lo (by rw [← h0]; ac_rfl) s134
  have c_345 : -b ≤ a3 + a4 + a5 := tri_lo (by rw [← h0]; ac_rfl) s126
  have c_346 : -b ≤ a3 + a4 + a6 := tri_lo (by rw [← h0]; ac_rfl) s125
  have c_356 : -b ≤ a3 + a5 + a6 := tri_lo (by rw [← h0]; ac_rfl) s124
  have c_456 : -b ≤ a4 + a5 + a6 := tri_lo (by rw [← h0]; ac_rfl) s123
  by_cases c0 : b < -a1
  · have k := (e6_regime_B a6 a2 a3 a4 a5 a1 b hb (by rw [← h0]; ac_rfl) c0
      r61 r21 r31 r41 r51
      (by rw [show a6 + a2 + a1 = a1 + a2 + a6 by ac_rfl]; exact c_126)
      (by rw [show a6 + a3 + a1 = a1 + a3 + a6 by ac_rfl]; exact c_136)
      (by rw [show a6 + a4 + a1 = a1 + a4 + a6 by ac_rfl]; exact c_146)
      (by rw [show a6 + a5 + a1 = a1 + a5 + a6 by ac_rfl]; exact c_156)
      (by rw [show a2 + a3 + a1 = a1 + a2 + a3 by ac_rfl]; exact c_123)
      (by rw [show a2 + a4 + a1 = a1 + a2 + a4 by ac_rfl]; exact c_124)
      (by rw [show a2 + a5 + a1 = a1 + a2 + a5 by ac_rfl]; exact c_125)
      (by rw [show a3 + a4 + a1 = a1 + a3 + a4 by ac_rfl]; exact c_134)
      (by rw [show a3 + a5 + a1 = a1 + a3 + a5 by ac_rfl]; exact c_135)
      (by rw [show a4 + a5 + a1 = a1 + a4 + a5 by ac_rfl]; exact c_145)).2
    rw [absSum27_swap1] at k
    rwa [show a6 * a6 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a1 * a1 = a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 by ac_rfl] at k
  by_cases e0 : b < a1
  · have k := (e6_regime_B (-a6) (-a2) (-a3) (-a4) (-a5) (-a1) b hb (by rw [← neg0]; ac_rfl) (by rwa [COrdRing.neg_neg])
      (flip r16) (flip r12) (flip r13) (flip r14) (flip r15)
      (by rw [show -a6 + -a2 + -a1 = -a1 + -a2 + -a6 by ac_rfl]; exact tri_neg s126)
      (by rw [show -a6 + -a3 + -a1 = -a1 + -a3 + -a6 by ac_rfl]; exact tri_neg s136)
      (by rw [show -a6 + -a4 + -a1 = -a1 + -a4 + -a6 by ac_rfl]; exact tri_neg s146)
      (by rw [show -a6 + -a5 + -a1 = -a1 + -a5 + -a6 by ac_rfl]; exact tri_neg s156)
      (by rw [show -a2 + -a3 + -a1 = -a1 + -a2 + -a3 by ac_rfl]; exact tri_neg s123)
      (by rw [show -a2 + -a4 + -a1 = -a1 + -a2 + -a4 by ac_rfl]; exact tri_neg s124)
      (by rw [show -a2 + -a5 + -a1 = -a1 + -a2 + -a5 by ac_rfl]; exact tri_neg s125)
      (by rw [show -a3 + -a4 + -a1 = -a1 + -a3 + -a4 by ac_rfl]; exact tri_neg s134)
      (by rw [show -a3 + -a5 + -a1 = -a1 + -a3 + -a5 by ac_rfl]; exact tri_neg s135)
      (by rw [show -a4 + -a5 + -a1 = -a1 + -a4 + -a5 by ac_rfl]; exact tri_neg s145)).2
    rw [absSum27_neg, absSum27_swap1] at k
    simp only [sqn] at k
    rwa [show a6 * a6 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a1 * a1 = a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 by ac_rfl] at k
  by_cases c1 : b < -a2
  · have k := (e6_regime_B a1 a6 a3 a4 a5 a2 b hb (by rw [← h0]; ac_rfl) c1
      r12 r62 r32 r42 r52
      (by rw [show a1 + a6 + a2 = a1 + a2 + a6 by ac_rfl]; exact c_126)
      (by rw [show a1 + a3 + a2 = a1 + a2 + a3 by ac_rfl]; exact c_123)
      (by rw [show a1 + a4 + a2 = a1 + a2 + a4 by ac_rfl]; exact c_124)
      (by rw [show a1 + a5 + a2 = a1 + a2 + a5 by ac_rfl]; exact c_125)
      (by rw [show a6 + a3 + a2 = a2 + a3 + a6 by ac_rfl]; exact c_236)
      (by rw [show a6 + a4 + a2 = a2 + a4 + a6 by ac_rfl]; exact c_246)
      (by rw [show a6 + a5 + a2 = a2 + a5 + a6 by ac_rfl]; exact c_256)
      (by rw [show a3 + a4 + a2 = a2 + a3 + a4 by ac_rfl]; exact c_234)
      (by rw [show a3 + a5 + a2 = a2 + a3 + a5 by ac_rfl]; exact c_235)
      (by rw [show a4 + a5 + a2 = a2 + a4 + a5 by ac_rfl]; exact c_245)).2
    rw [absSum27_swap2] at k
    rwa [show a1 * a1 + a6 * a6 + a3 * a3 + a4 * a4 + a5 * a5 + a2 * a2 = a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 by ac_rfl] at k
  by_cases e1 : b < a2
  · have k := (e6_regime_B (-a1) (-a6) (-a3) (-a4) (-a5) (-a2) b hb (by rw [← neg0]; ac_rfl) (by rwa [COrdRing.neg_neg])
      (flip r21) (flip r26) (flip r23) (flip r24) (flip r25)
      (by rw [show -a1 + -a6 + -a2 = -a1 + -a2 + -a6 by ac_rfl]; exact tri_neg s126)
      (by rw [show -a1 + -a3 + -a2 = -a1 + -a2 + -a3 by ac_rfl]; exact tri_neg s123)
      (by rw [show -a1 + -a4 + -a2 = -a1 + -a2 + -a4 by ac_rfl]; exact tri_neg s124)
      (by rw [show -a1 + -a5 + -a2 = -a1 + -a2 + -a5 by ac_rfl]; exact tri_neg s125)
      (by rw [show -a6 + -a3 + -a2 = -a2 + -a3 + -a6 by ac_rfl]; exact tri_neg s236)
      (by rw [show -a6 + -a4 + -a2 = -a2 + -a4 + -a6 by ac_rfl]; exact tri_neg s246)
      (by rw [show -a6 + -a5 + -a2 = -a2 + -a5 + -a6 by ac_rfl]; exact tri_neg s256)
      (by rw [show -a3 + -a4 + -a2 = -a2 + -a3 + -a4 by ac_rfl]; exact tri_neg s234)
      (by rw [show -a3 + -a5 + -a2 = -a2 + -a3 + -a5 by ac_rfl]; exact tri_neg s235)
      (by rw [show -a4 + -a5 + -a2 = -a2 + -a4 + -a5 by ac_rfl]; exact tri_neg s245)).2
    rw [absSum27_neg, absSum27_swap2] at k
    simp only [sqn] at k
    rwa [show a1 * a1 + a6 * a6 + a3 * a3 + a4 * a4 + a5 * a5 + a2 * a2 = a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 by ac_rfl] at k
  by_cases c2 : b < -a3
  · have k := (e6_regime_B a1 a2 a6 a4 a5 a3 b hb (by rw [← h0]; ac_rfl) c2
      r13 r23 r63 r43 r53
      c_123
      (by rw [show a1 + a6 + a3 = a1 + a3 + a6 by ac_rfl]; exact c_136)
      (by rw [show a1 + a4 + a3 = a1 + a3 + a4 by ac_rfl]; exact c_134)
      (by rw [show a1 + a5 + a3 = a1 + a3 + a5 by ac_rfl]; exact c_135)
      (by rw [show a2 + a6 + a3 = a2 + a3 + a6 by ac_rfl]; exact c_236)
      (by rw [show a2 + a4 + a3 = a2 + a3 + a4 by ac_rfl]; exact c_234)
      (by rw [show a2 + a5 + a3 = a2 + a3 + a5 by ac_rfl]; exact c_235)
      (by rw [show a6 + a4 + a3 = a3 + a4 + a6 by ac_rfl]; exact c_346)
      (by rw [show a6 + a5 + a3 = a3 + a5 + a6 by ac_rfl]; exact c_356)
      (by rw [show a4 + a5 + a3 = a3 + a4 + a5 by ac_rfl]; exact c_345)).2
    rw [absSum27_swap3] at k
    rwa [show a1 * a1 + a2 * a2 + a6 * a6 + a4 * a4 + a5 * a5 + a3 * a3 = a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 by ac_rfl] at k
  by_cases e2 : b < a3
  · have k := (e6_regime_B (-a1) (-a2) (-a6) (-a4) (-a5) (-a3) b hb (by rw [← neg0]; ac_rfl) (by rwa [COrdRing.neg_neg])
      (flip r31) (flip r32) (flip r36) (flip r34) (flip r35)
      (tri_neg s123)
      (by rw [show -a1 + -a6 + -a3 = -a1 + -a3 + -a6 by ac_rfl]; exact tri_neg s136)
      (by rw [show -a1 + -a4 + -a3 = -a1 + -a3 + -a4 by ac_rfl]; exact tri_neg s134)
      (by rw [show -a1 + -a5 + -a3 = -a1 + -a3 + -a5 by ac_rfl]; exact tri_neg s135)
      (by rw [show -a2 + -a6 + -a3 = -a2 + -a3 + -a6 by ac_rfl]; exact tri_neg s236)
      (by rw [show -a2 + -a4 + -a3 = -a2 + -a3 + -a4 by ac_rfl]; exact tri_neg s234)
      (by rw [show -a2 + -a5 + -a3 = -a2 + -a3 + -a5 by ac_rfl]; exact tri_neg s235)
      (by rw [show -a6 + -a4 + -a3 = -a3 + -a4 + -a6 by ac_rfl]; exact tri_neg s346)
      (by rw [show -a6 + -a5 + -a3 = -a3 + -a5 + -a6 by ac_rfl]; exact tri_neg s356)
      (by rw [show -a4 + -a5 + -a3 = -a3 + -a4 + -a5 by ac_rfl]; exact tri_neg s345)).2
    rw [absSum27_neg, absSum27_swap3] at k
    simp only [sqn] at k
    rwa [show a1 * a1 + a2 * a2 + a6 * a6 + a4 * a4 + a5 * a5 + a3 * a3 = a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 by ac_rfl] at k
  by_cases c3 : b < -a4
  · have k := (e6_regime_B a1 a2 a3 a6 a5 a4 b hb (by rw [← h0]; ac_rfl) c3
      r14 r24 r34 r64 r54
      c_124 c_134
      (by rw [show a1 + a6 + a4 = a1 + a4 + a6 by ac_rfl]; exact c_146)
      (by rw [show a1 + a5 + a4 = a1 + a4 + a5 by ac_rfl]; exact c_145)
      c_234
      (by rw [show a2 + a6 + a4 = a2 + a4 + a6 by ac_rfl]; exact c_246)
      (by rw [show a2 + a5 + a4 = a2 + a4 + a5 by ac_rfl]; exact c_245)
      (by rw [show a3 + a6 + a4 = a3 + a4 + a6 by ac_rfl]; exact c_346)
      (by rw [show a3 + a5 + a4 = a3 + a4 + a5 by ac_rfl]; exact c_345)
      (by rw [show a6 + a5 + a4 = a4 + a5 + a6 by ac_rfl]; exact c_456)).2
    rw [absSum27_swap4] at k
    rwa [show a1 * a1 + a2 * a2 + a3 * a3 + a6 * a6 + a5 * a5 + a4 * a4 = a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 by ac_rfl] at k
  by_cases e3 : b < a4
  · have k := (e6_regime_B (-a1) (-a2) (-a3) (-a6) (-a5) (-a4) b hb (by rw [← neg0]; ac_rfl) (by rwa [COrdRing.neg_neg])
      (flip r41) (flip r42) (flip r43) (flip r46) (flip r45)
      (tri_neg s124) (tri_neg s134)
      (by rw [show -a1 + -a6 + -a4 = -a1 + -a4 + -a6 by ac_rfl]; exact tri_neg s146)
      (by rw [show -a1 + -a5 + -a4 = -a1 + -a4 + -a5 by ac_rfl]; exact tri_neg s145)
      (tri_neg s234)
      (by rw [show -a2 + -a6 + -a4 = -a2 + -a4 + -a6 by ac_rfl]; exact tri_neg s246)
      (by rw [show -a2 + -a5 + -a4 = -a2 + -a4 + -a5 by ac_rfl]; exact tri_neg s245)
      (by rw [show -a3 + -a6 + -a4 = -a3 + -a4 + -a6 by ac_rfl]; exact tri_neg s346)
      (by rw [show -a3 + -a5 + -a4 = -a3 + -a4 + -a5 by ac_rfl]; exact tri_neg s345)
      (by rw [show -a6 + -a5 + -a4 = -a4 + -a5 + -a6 by ac_rfl]; exact tri_neg s456)).2
    rw [absSum27_neg, absSum27_swap4] at k
    simp only [sqn] at k
    rwa [show a1 * a1 + a2 * a2 + a3 * a3 + a6 * a6 + a5 * a5 + a4 * a4 = a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 by ac_rfl] at k
  by_cases c4 : b < -a5
  · have k := (e6_regime_B a1 a2 a3 a4 a6 a5 b hb (by rw [← h0]; ac_rfl) c4
      r15 r25 r35 r45 r65
      c_125 c_135 c_145
      (by rw [show a1 + a6 + a5 = a1 + a5 + a6 by ac_rfl]; exact c_156)
      c_235 c_245
      (by rw [show a2 + a6 + a5 = a2 + a5 + a6 by ac_rfl]; exact c_256)
      c_345
      (by rw [show a3 + a6 + a5 = a3 + a5 + a6 by ac_rfl]; exact c_356)
      (by rw [show a4 + a6 + a5 = a4 + a5 + a6 by ac_rfl]; exact c_456)).2
    rw [absSum27_swap5] at k
    rwa [show a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a6 * a6 + a5 * a5 = a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 by ac_rfl] at k
  by_cases e4 : b < a5
  · have k := (e6_regime_B (-a1) (-a2) (-a3) (-a4) (-a6) (-a5) b hb (by rw [← neg0]; ac_rfl) (by rwa [COrdRing.neg_neg])
      (flip r51) (flip r52) (flip r53) (flip r54) (flip r56)
      (tri_neg s125) (tri_neg s135) (tri_neg s145)
      (by rw [show -a1 + -a6 + -a5 = -a1 + -a5 + -a6 by ac_rfl]; exact tri_neg s156)
      (tri_neg s235) (tri_neg s245)
      (by rw [show -a2 + -a6 + -a5 = -a2 + -a5 + -a6 by ac_rfl]; exact tri_neg s256)
      (tri_neg s345)
      (by rw [show -a3 + -a6 + -a5 = -a3 + -a5 + -a6 by ac_rfl]; exact tri_neg s356)
      (by rw [show -a4 + -a6 + -a5 = -a4 + -a5 + -a6 by ac_rfl]; exact tri_neg s456)).2
    rw [absSum27_neg, absSum27_swap5] at k
    simp only [sqn] at k
    rwa [show a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a6 * a6 + a5 * a5 = a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 by ac_rfl] at k
  by_cases c5 : b < -a6
  · exact (e6_regime_B a1 a2 a3 a4 a5 a6 b hb h0 c5 r16 r26 r36 r46 r56
      c_126 c_136 c_146 c_156 c_236 c_246 c_256 c_346 c_356 c_456).2
  by_cases e5 : b < a6
  · have k := (e6_regime_B (-a1) (-a2) (-a3) (-a4) (-a5) (-a6) b hb neg0 (by rwa [COrdRing.neg_neg])
      (flip r61) (flip r62) (flip r63) (flip r64) (flip r65)
      (tri_neg s126) (tri_neg s136) (tri_neg s146) (tri_neg s156)
      (tri_neg s236) (tri_neg s246) (tri_neg s256) (tri_neg s346) (tri_neg s356) (tri_neg s456)).2
    rw [absSum27_neg] at k
    simp only [sqn] at k
    exact k
  have bd : ∀ {x : R}, ¬ b < -x → ¬ b < x → absR x ≤ b := fun {x} h1 h2 =>
    absR_le_iff.mpr ⟨by have := r_neg_le_neg (r_le_of_not_lt h1); rwa [COrdRing.neg_neg] at this,
      r_le_of_not_lt h2⟩
  exact e6_regime_A a1 a2 a3 a4 a5 a6 b h0
    (bd c0 e0) (bd c1 e1) (bd c2 e2) (bd c3 e3) (bd c4 e4) (bd c5 e5)

/-! ## 2. Subhomogeneity steps of the Pinsker comparison, for every ordered-ring `s > 1` -/

/-- With `s = t_0^(1/4)`: `t_0^(1/4) < t_0^(1/2)` for every real `t_0 > 1`. -/
theorem pinsker_subhom_step (s : R) (hs : COrdRing.one < s) : s < s * s := by
  have h0 : COrdRing.zero < s - COrdRing.one := r_sub_pos_of_lt hs
  have h1 : COrdRing.zero < s := r_lt_trans COrdRing.zero_lt_one hs
  have hm := r_mul_pos h1 h0
  apply r_lt_of_sub_pos
  have heq : s * s - s = s * (s - ofNatR 1) :=
    poly_eq_of_norm [s] (e1 := PExpr.sub (psq p0) p0) (e2 := PExpr.mul p0 (PExpr.sub p0 (pc 1))) (by decide)
  rw [ofNatR_one] at heq
  rwa [heq]

/-- With `q = s^2 = t_0^(1/2) ≥ 1`: truncated-affine step for `g_eff^2`. -/
theorem pinsker_geff_step (G mu tau tauS gS g q : R)
    (hq : COrdRing.one ≤ q) (hG : COrdRing.zero ≤ G) (hmu : COrdRing.zero ≤ mu)
    (hg : COrdRing.zero ≤ g) (ht : tauS ≤ q * tau) (h1 : gS ≤ G) (h2 : gS ≤ mu + G * tauS)
    (h : G ≤ g ∨ mu + G * tau ≤ g) : gS ≤ q * g := by
  have hq0 : COrdRing.zero ≤ q := COrdRing.le_trans (COrdRing.le_of_lt COrdRing.zero_lt_one) hq
  rcases h with h | h
  · have hm := mul_nn (r_sub_nonneg_of_le hq) hg
    apply r_le_of_sub_nonneg
    have heq : q * g - gS = (g - gS) + (q - ofNatR 1) * g :=
      poly_eq_of_norm [g, gS, q]
        (e1 := PExpr.sub (PExpr.mul p2 p0) p1)
        (e2 := PExpr.add (PExpr.sub p0 p1) (PExpr.mul (PExpr.sub p2 (pc 1)) p0)) (by decide)
    rw [ofNatR_one] at heq
    rw [heq]; exact COrdRing.add_nonneg (r_sub_nonneg_of_le (COrdRing.le_trans h1 h)) hm
  · have k1 := mul_nn hG (r_sub_nonneg_of_le ht)
    have k2 := mul_nn hq0 (r_sub_nonneg_of_le h)
    have k3 := mul_nn (r_sub_nonneg_of_le hq) hmu
    apply r_le_of_sub_nonneg
    have heq : q * g - gS = ((mu + G * tauS) - gS) + G * (q * tau - tauS) +
        q * (g - (mu + G * tau)) + (q - ofNatR 1) * mu :=
      poly_eq_of_norm [G, mu, tau, tauS, gS, g, q]
        (e1 := PExpr.sub (PExpr.mul p6 p5) p4)
        (e2 := PExpr.add
          (PExpr.add
            (PExpr.add
              (PExpr.sub (PExpr.add p1 (PExpr.mul p0 p3)) p4)
              (PExpr.mul p0 (PExpr.sub (PExpr.mul p6 p2) p3)))
            (PExpr.mul p6 (PExpr.sub p5 (PExpr.add p1 (PExpr.mul p0 p2)))))
          (PExpr.mul (PExpr.sub p6 (pc 1)) p1)) (by decide)
    rw [ofNatR_one] at heq
    rw [heq]
    exact COrdRing.add_nonneg (COrdRing.add_nonneg (COrdRing.add_nonneg (r_sub_nonneg_of_le h2) k1) k2) k3

/-- Quadratic step: if `lam y^2 - b y - w ≥ 0` and `lam z^2 - s b z - w' ≤ 0` with
`w' < s^4 w`, `s > 1`, then `z < s^2 y`. -/
theorem pinsker_quadratic_step (lam b w w' y z s : R)
    (hs : COrdRing.one < s) (hl : COrdRing.zero < lam) (hb : COrdRing.zero ≤ b)
    (hw : COrdRing.zero < w) (hy : COrdRing.zero < y)
    (h1 : COrdRing.zero ≤ lam * (y * y) - b * y - w)
    (h2 : lam * (z * z) - s * b * z - w' ≤ COrdRing.zero)
    (h3 : w' < (s * s) * (s * s) * w) :
    z < (s * s) * y := by
  rcases COrdRing.le_or_gt ((s * s) * y) z with h | h
  · exfalso
    have hz : COrdRing.zero ≤ z - (s * s) * y := r_sub_nonneg_of_le h
    have s0 : COrdRing.zero < s := r_lt_trans COrdRing.zero_lt_one hs
    have ss := pinsker_subhom_step s hs
    have hp1 : COrdRing.zero < lam * y - b := by
      rcases COrdRing.le_or_gt (lam * y - b) COrdRing.zero with k | k
      · exfalso
        have hm := mul_nn (by
          have := r_nonneg_of_neg_nonpos k
          rwa [r_neg_sub] at this : COrdRing.zero ≤ b - lam * y) (COrdRing.le_of_lt hy)
        have hneg : lam * (y * y) - b * y - w < COrdRing.zero := by
          apply r_lt_of_sub_pos
          have heq : COrdRing.zero - (lam * (y * y) - b * y - w) = (b - lam * y) * y + w :=
            poly_eq_of_norm [lam, b, w, y]
              (e1 := PExpr.sub (pc 0) (PExpr.sub (PExpr.sub (PExpr.mul p0 (psq p3)) (PExpr.mul p1 p3)) p2))
              (e2 := PExpr.add (PExpr.mul (PExpr.sub p1 (PExpr.mul p0 p3)) p3) p2) (by decide)
          rw [heq]; exact r_lt_of_lt_of_le hw (by rw [COrdRing.add_comm]; exact le_add_of_nonneg hm)
        exact COrdRing.not_lt_of_le h1 hneg
      · exact k
    have a1 := mul_nn (COrdRing.le_of_lt hl) hz
    have a2 := mul_nn (COrdRing.le_of_lt (r_sub_pos_of_lt ss)) hb
    have a3 : (s * s) * (lam * y - b) ≤ lam * z - s * b := by
      apply r_le_of_sub_nonneg
      have heq : (lam * z - s * b) - (s * s) * (lam * y - b) =
          lam * (z - (s * s) * y) + (s * s - s) * b :=
        poly_eq_of_norm [lam, b, y, z, s]
          (e1 := PExpr.sub (PExpr.sub (PExpr.mul p0 p3) (PExpr.mul p4 p1))
            (PExpr.mul (psq p4) (PExpr.sub (PExpr.mul p0 p2) p1)))
          (e2 := PExpr.add (PExpr.mul p0 (PExpr.sub p3 (PExpr.mul (psq p4) p2)))
            (PExpr.mul (PExpr.sub (psq p4) p4) p1)) (by decide)
      rw [heq]; exact COrdRing.add_nonneg a1 a2
    have q0 : COrdRing.zero < (s * s) * (lam * y - b) := r_mul_pos (r_mul_pos s0 s0) hp1
    have a4 := mul_nn hz (COrdRing.le_of_lt (r_lt_of_lt_of_le q0 a3))
    have a5 := mul_nn (mul_nn (COrdRing.le_of_lt (r_mul_pos s0 s0)) (COrdRing.le_of_lt hy))
      (r_sub_nonneg_of_le a3)
    have a6 := mul_nn (mul_nn (COrdRing.le_of_lt (r_mul_pos s0 s0)) (COrdRing.le_of_lt (r_mul_pos s0 s0))) h1
    have hgt : COrdRing.zero < lam * (z * z) - s * b * z - w' := by
      apply r_lt_of_sub_pos
      have hw' : COrdRing.zero < (s * s) * (s * s) * w - w' := r_sub_pos_of_lt h3
      have heq : (lam * (z * z) - s * b * z - w') - COrdRing.zero =
          ((s * s) * (s * s) * w - w') +
            ((z - (s * s) * y) * (lam * z - s * b) +
              ((s * s) * y * ((lam * z - s * b) - (s * s) * (lam * y - b)) +
                ((s * s) * (s * s) * (lam * (y * y) - b * y - w)))) :=
        poly_eq_of_norm [lam, b, w, w', y, z, s]
          (e1 := PExpr.sub (PExpr.sub (PExpr.sub (PExpr.mul p0 (psq p5)) (PExpr.mul (PExpr.mul p6 p1) p5)) p3) (pc 0))
          (e2 := PExpr.add
            (PExpr.sub (PExpr.mul (PExpr.mul (psq p6) (psq p6)) p2) p3)
            (PExpr.add
              (PExpr.mul (PExpr.sub p5 (PExpr.mul (psq p6) p4)) (PExpr.sub (PExpr.mul p0 p5) (PExpr.mul p6 p1)))
              (PExpr.add
                (PExpr.mul (PExpr.mul (psq p6) p4)
                  (PExpr.sub (PExpr.sub (PExpr.mul p0 p5) (PExpr.mul p6 p1))
                    (PExpr.mul (psq p6) (PExpr.sub (PExpr.mul p0 p4) p1))))
                (PExpr.mul (PExpr.mul (psq p6) (psq p6))
                  (PExpr.sub (PExpr.sub (PExpr.mul p0 (psq p4)) (PExpr.mul p1 p4)) p2)))))
          (by decide)
      rw [heq]
      exact r_lt_of_lt_of_le hw' (le_add_of_nonneg (COrdRing.add_nonneg a4 (COrdRing.add_nonneg a5 a6)))
    exact COrdRing.not_lt_of_le h2 hgt
  · exact h

end OrderedRing

/-- Exact attainment for `E_7`: equality at the weight direction `(3,3,-1,-1,-1,-1,-1,-1)`. -/
theorem e7_attained :
    (3 : Int) + 3 - 6 = 0 ∧ (2 * 9 + 6 * 1 : Int) = 6 * (2 * 2) ∧
    (1 * 6 + 12 * 2 + 15 * 2 : Int) = 30 * 2 := by decide

/-- Exact attainment for `E_6`: equality at `(1,1,1,1,1,-5; b = 3)`. -/
theorem e6_attained :
    (10 * 3 + 10 * 5 : Int) = 80 ∧ (3 * (80 * 80) : Int) = 400 * (5 * 1 + 25 + 2 * 9) := by decide

/-! ## 3. Star linear system and the SU(N) gradient factorizations -/

/-- The cleared solution of `(I - cA) v = c e` on `K_{1,2,...,2}`
(`D = 1-2(d-3)c-2(d-2)c^2`, `P = 1-2(d-2)c-2(d-1)c^2`, common factor `(1+2c)P`). -/
theorem star_system_solution (d c D P W Y3 Y4 : Int)
    (hD : D = 1 - 2 * (d - 3) * c - 2 * (d - 2) * c * c)
    (hP : P = 1 - 2 * (d - 2) * c - 2 * (d - 1) * c * c)
    (hW : W = c * D) (h3 : Y3 = c * c * (1 + 2 * c)) (h4 : Y4 = c * c * (1 + c)) :
    W = c * ((1 + 2 * c) * P) + 2 * c * (Y3 + 2 * (d - 2) * Y4) ∧
    Y3 = c * (W + 2 * (d - 2) * Y4) ∧
    Y4 = c * (W + Y3 + 2 * (d - 3) * Y4) ∧
    W + Y3 + 2 * (d - 2) * Y4 = c * (1 + c) * (1 + 2 * c) := by
  subst hD hP hW h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact poly_eq_of_norm [d, c]
      (e1 := PExpr.mul p1 (PExpr.sub (PExpr.sub (pc 1) (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 3))) p1))
        (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 2))) p1) p1)))
      (e2 := PExpr.add
        (PExpr.mul p1 (PExpr.mul (PExpr.add (pc 1) (PExpr.mul (pc 2) p1))
          (PExpr.sub (PExpr.sub (pc 1) (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 2))) p1))
            (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 1))) p1) p1))))
        (PExpr.mul (PExpr.mul (pc 2) p1)
          (PExpr.add (PExpr.mul (psq p1) (PExpr.add (pc 1) (PExpr.mul (pc 2) p1)))
            (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 2))) (PExpr.mul (psq p1) (PExpr.add (pc 1) p1))))))
      (by decide)
  · exact poly_eq_of_norm [d, c]
      (e1 := PExpr.mul (psq p1) (PExpr.add (pc 1) (PExpr.mul (pc 2) p1)))
      (e2 := PExpr.mul p1 (PExpr.add
        (PExpr.mul p1 (PExpr.sub (PExpr.sub (pc 1) (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 3))) p1))
          (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 2))) p1) p1)))
        (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 2))) (PExpr.mul (psq p1) (PExpr.add (pc 1) p1)))))
      (by decide)
  · exact poly_eq_of_norm [d, c]
      (e1 := PExpr.mul (psq p1) (PExpr.add (pc 1) p1))
      (e2 := PExpr.mul p1 (PExpr.add
        (PExpr.add
          (PExpr.mul p1 (PExpr.sub (PExpr.sub (pc 1) (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 3))) p1))
            (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 2))) p1) p1)))
          (PExpr.mul (psq p1) (PExpr.add (pc 1) (PExpr.mul (pc 2) p1))))
        (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 3))) (PExpr.mul (psq p1) (PExpr.add (pc 1) p1)))))
      (by decide)
  · exact poly_eq_of_norm [d, c]
      (e1 := PExpr.add
        (PExpr.add
          (PExpr.mul p1 (PExpr.sub (PExpr.sub (pc 1) (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 3))) p1))
            (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 2))) p1) p1)))
          (PExpr.mul (psq p1) (PExpr.add (pc 1) (PExpr.mul (pc 2) p1))))
        (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 2))) (PExpr.mul (psq p1) (PExpr.add (pc 1) p1))))
      (e2 := PExpr.mul (PExpr.mul p1 (PExpr.add (pc 1) p1)) (PExpr.add (pc 1) (PExpr.mul (pc 2) p1)))
      (by decide)

theorem g_star_branch1 (N s : Int) :
    4 * (N * N - 3 * N + 3) - (N * N - s * s + 4 * s * (N - 2)) =
      ((N - 2) - s) * (3 * (N - 2) - s) :=
  poly_eq_of_norm [N, s]
    (e1 := PExpr.sub (PExpr.mul (pc 4) (PExpr.add (PExpr.sub (psq p0) (PExpr.mul (pc 3) p0)) (pc 3)))
      (PExpr.add (PExpr.sub (psq p0) (psq p1)) (PExpr.mul (PExpr.mul (pc 4) p1) (PExpr.sub p0 (pc 2)))))
    (e2 := PExpr.mul (PExpr.sub (PExpr.sub p0 (pc 2)) p1)
      (PExpr.sub (PExpr.mul (pc 3) (PExpr.sub p0 (pc 2))) p1))
    (by decide)

theorem g_star_branch2 (N s : Int) :
    4 * (N * N - 3 * N + 3) - (N * N - (2 * N - 3) * (s * s) + 2 * (N - 2) * N * s) =
      (s - (N - 2)) * ((2 * N - 3) * (s - (N - 2)) + 2 * (N - 2) * (N - 3)) :=
  poly_eq_of_norm [N, s]
    (e1 := PExpr.sub (PExpr.mul (pc 4) (PExpr.add (PExpr.sub (psq p0) (PExpr.mul (pc 3) p0)) (pc 3)))
      (PExpr.add (PExpr.sub (psq p0) (PExpr.mul (PExpr.sub (PExpr.mul (pc 2) p0) (pc 3)) (psq p1)))
        (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 2))) p0) p1)))
    (e2 := PExpr.mul (PExpr.sub p1 (PExpr.sub p0 (pc 2)))
      (PExpr.add (PExpr.mul (PExpr.sub (PExpr.mul (pc 2) p0) (pc 3)) (PExpr.sub p1 (PExpr.sub p0 (pc 2))))
        (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 2))) (PExpr.sub p0 (pc 3)))))
    (by decide)

/-! ## 4. Star threshold -/

theorem star_lambda_lt_one_iff (d num den : Int) :
    (2 * (d - 1) * num * (den + num) <
      den * den - 2 * (d - 2) * num * den - 2 * (d - 1) * num * num) ↔
    (2 * (2 * d - 3) * num * den + 4 * (d - 1) * num * num < den * den) := by
  have heq :
      (den * den - 2 * (d - 2) * num * den - 2 * (d - 1) * num * num) -
        2 * (d - 1) * num * (den + num) =
      den * den - (2 * (2 * d - 3) * num * den + 4 * (d - 1) * num * num) :=
    poly_eq_of_norm [d, num, den]
      (e1 := PExpr.sub
        (PExpr.sub
          (PExpr.sub (psq p2) (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 2))) p1) p2))
          (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 1))) p1) p1))
        (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub p0 (pc 1))) p1) (PExpr.add p2 p1)))
      (e2 := PExpr.sub (psq p2)
        (PExpr.add
          (PExpr.mul (PExpr.mul (PExpr.mul (pc 2) (PExpr.sub (PExpr.mul (pc 2) p0) (pc 3))) p1) p2)
          (PExpr.mul (PExpr.mul (PExpr.mul (pc 4) (PExpr.sub p0 (pc 1))) p1) p1)))
      (by decide)
  exact ⟨fun h => Int.lt_of_sub_pos (by rw [← heq]; exact Int.sub_pos_of_lt h),
         fun h => Int.lt_of_sub_pos (by rw [heq]; exact Int.sub_pos_of_lt h)⟩

theorem star_den_pos_d4 (num den : Int) (hnum : 0 ≤ num) (hden : 0 < den)
    (h : 10 * num * den + 12 * num * num < den * den) :
    0 < den * den - 4 * num * den - 6 * num * num := by
  have h1 : 0 ≤ 6 * (num * den) := Int.mul_nonneg (by decide) (Int.mul_nonneg hnum (Int.le_of_lt hden))
  have h2 : 0 ≤ 6 * (num * num) := Int.mul_nonneg (by decide) (Int.mul_nonneg hnum hnum)
  have h3 : 0 < den * den - (10 * num * den + 12 * num * num) := Int.sub_pos_of_lt h
  have heq : den * den - 4 * num * den - 6 * num * num =
      (den * den - (10 * num * den + 12 * num * num)) + (6 * (num * den) + 6 * (num * num)) := by
    have h := poly_eq_of_norm [num, den]
      (e1 := PExpr.sub (PExpr.sub (psq p1) (PExpr.mul (PExpr.mul (pc 4) p0) p1)) (PExpr.mul (pc 6) (psq p0)))
      (e2 := PExpr.add
        (PExpr.sub (psq p1) (PExpr.add (PExpr.mul (PExpr.mul (pc 10) p0) p1) (PExpr.mul (pc 12) (psq p0))))
        (PExpr.add (PExpr.mul (pc 6) (PExpr.mul p0 p1)) (PExpr.mul (pc 6) (psq p0))))
      (by decide)
    simpa only [PExpr.eval, psq, pc, p0, p1, ofIntR_int_eq, List.getD_cons_zero, List.getD_cons_succ, Int.mul_assoc] using h
  rw [heq]; exact Int.lt_of_lt_of_le h3 (Int.le_add_of_nonneg_right (Int.add_nonneg h1 h2))

theorem c_star_4_lb :
    10 * 90230 * 1000000 + 12 * 90230 * 90230 < 1000000 * 1000000 := by decide

theorem c_star_4_ub :
    10 * 90231 * 1000000 + 12 * 90231 * 90231 > 1000000 * 1000000 := by decide

/-! ## 5. Integer-polynomial inequalities for Weingarten mu_{0,N} < 1/2 and SU(4) Determinant Bound -/

theorem weingarten_comb_neg_all_N (N : Int) (hN : 3 ≤ N) :
    0 < 4 * N * N * N * N - 16 * N * N - 4 := by
  have h2 : 9 ≤ N * N := Int.mul_le_mul hN hN (by decide) (Int.le_trans (by decide) hN)
  have hdiff : 0 ≤ N * N - 9 := Int.sub_nonneg_of_le h2
  have hmul : 0 ≤ (N * N - 9) * (N * N + 5) :=
    Int.mul_nonneg hdiff (Int.add_nonneg (Int.le_trans (by decide) h2) (by decide))
  have hid : 4 * N * N * N * N - 16 * N * N - 4 =
      4 * ((N * N - 9) * (N * N + 5)) + 176 := by
    have h := poly_eq_of_norm [N]
      (e1 := PExpr.sub (PExpr.sub (PExpr.mul (pc 4) (ppow p0 4)) (PExpr.mul (pc 16) (psq p0))) (pc 4))
      (e2 := PExpr.add (PExpr.mul (pc 4) (PExpr.mul (PExpr.sub (psq p0) (pc 9)) (PExpr.add (psq p0) (pc 5)))) (pc 176))
      (by decide)
    simpa only [PExpr.eval, ppow, psq, pc, p0, ofIntR_int_eq, List.getD_cons_zero, Int.one_mul, Int.mul_assoc] using h
  rw [hid]
  exact Int.lt_of_lt_of_le (by decide : (0 : Int) < 176)
    (Int.le_add_of_nonneg_left (Int.mul_nonneg (by decide) hmul))

theorem weingarten_mu0_num_identity (N : Int) :
    N * (N * (N * N * N * N - N * N - 7)) +
      N * (N * (N * N * N * N - 2 * N * N - 6)) +
      N * (N * (N * N + 1)) +
      (2 * (-2 * N * N * N * N + 7 * N * N + 2) + 2 * N * N) =
    2 * (N * N * N * N * N * N - 3 * N * N * N * N + 2 * N * N + 2) := by
  have h := poly_eq_of_norm [N]
    (e1 := PExpr.add
      (PExpr.add
        (PExpr.add
          (PExpr.mul p0 (PExpr.mul p0 (PExpr.sub (PExpr.sub (ppow p0 4) (psq p0)) (pc 7))))
          (PExpr.mul p0 (PExpr.mul p0 (PExpr.sub (PExpr.sub (ppow p0 4) (PExpr.mul (pc 2) (psq p0))) (pc 6)))))
        (PExpr.mul p0 (PExpr.mul p0 (PExpr.add (psq p0) (pc 1)))))
      (PExpr.add
        (PExpr.mul (pc 2) (PExpr.add (PExpr.add (PExpr.mul (pc (-2)) (ppow p0 4)) (PExpr.mul (pc 7) (psq p0))) (pc 2)))
        (PExpr.mul (pc 2) (psq p0))))
    (e2 := PExpr.mul (pc 2)
      (PExpr.add (PExpr.add (PExpr.sub (ppow p0 6) (PExpr.mul (pc 3) (ppow p0 4))) (PExpr.mul (pc 2) (psq p0))) (pc 2)))
    (by decide)
  simpa only [PExpr.eval, ppow, psq, pc, p0, ofIntR_int_eq, List.getD_cons_zero, Int.one_mul, Int.mul_assoc] using h

theorem weingarten_mu0_lt_half_all_N (N : Int) (hN : 3 ≤ N) :
    N * N * N * N * N * N - 3 * N * N * N * N + 2 * N * N + 2 <
      N * N * N * N * (N * N - 1) := by
  have h2 : 9 ≤ N * N := Int.mul_le_mul hN hN (by decide) (Int.le_trans (by decide) hN)
  apply Int.lt_of_sub_pos
  have hid : N * N * N * N * (N * N - 1) -
      (N * N * N * N * N * N - 3 * N * N * N * N + 2 * N * N + 2) =
      2 * (N * N * (N * N - 1) - 1) := by
    have h := poly_eq_of_norm [N]
      (e1 := PExpr.sub (PExpr.mul (ppow p0 4) (PExpr.sub (psq p0) (pc 1)))
        (PExpr.add (PExpr.add (PExpr.sub (ppow p0 6) (PExpr.mul (pc 3) (ppow p0 4))) (PExpr.mul (pc 2) (psq p0))) (pc 2)))
      (e2 := PExpr.mul (pc 2) (PExpr.sub (PExpr.mul (psq p0) (PExpr.sub (psq p0) (pc 1))) (pc 1)))
      (by decide)
    simpa only [PExpr.eval, ppow, psq, pc, p0, ofIntR_int_eq, List.getD_cons_zero, Int.one_mul, Int.mul_assoc] using h
  rw [hid]
  have hge8 : 8 ≤ N * N - 1 := Int.sub_le_sub_right h2 1
  have hprod : 72 ≤ N * N * (N * N - 1) :=
    Int.mul_le_mul h2 hge8 (by decide) (Int.le_trans (by decide) h2)
  have hgt : 71 ≤ N * N * (N * N - 1) - 1 := Int.sub_le_sub_right hprod 1
  exact Int.mul_pos (by decide) (Int.lt_of_lt_of_le (by decide) hgt)

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (Int.negSucc_lt_zero n) (Int.negSucc_lt_zero n))

theorem su4_delta4_amgm (s1 s2 s3 s4 : Int) :
    8 * (s1 * s2 + s1 * s3 + s1 * s4 + s2 * s3 + s2 * s4 + s3 * s4) ≤
      3 * (s1 + s2 + s3 + s4) * (s1 + s2 + s3 + s4) := by
  have hid : 3 * (s1 + s2 + s3 + s4) * (s1 + s2 + s3 + s4) -
      8 * (s1 * s2 + s1 * s3 + s1 * s4 + s2 * s3 + s2 * s4 + s3 * s4) =
      (s1 - s2) * (s1 - s2) + (s1 - s3) * (s1 - s3) + (s1 - s4) * (s1 - s4) +
      (s2 - s3) * (s2 - s3) + (s2 - s4) * (s2 - s4) + (s3 - s4) * (s3 - s4) :=
    poly_eq_of_norm [s1, s2, s3, s4]
      (e1 := PExpr.sub
        (PExpr.mul (PExpr.mul (pc 3) (PExpr.add (PExpr.add (PExpr.add p0 p1) p2) p3))
          (PExpr.add (PExpr.add (PExpr.add p0 p1) p2) p3))
        (PExpr.mul (pc 8)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul p0 p1) (PExpr.mul p0 p2))
            (PExpr.mul p0 p3)) (PExpr.mul p1 p2)) (PExpr.mul p1 p3)) (PExpr.mul p2 p3))))
      (e2 := PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add
        (psq (PExpr.sub p0 p1)) (psq (PExpr.sub p0 p2))) (psq (PExpr.sub p0 p3)))
        (psq (PExpr.sub p1 p2))) (psq (PExpr.sub p1 p3))) (psq (PExpr.sub p2 p3)))
      (by decide)
  apply Int.le_of_sub_nonneg
  rw [hid]
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
    (int_sq_nonneg _) (int_sq_nonneg _)) (int_sq_nonneg _)) (int_sq_nonneg _)) (int_sq_nonneg _)) (int_sq_nonneg _)

theorem su4_mu0_exact :
    (1681 : Nat) * 2 + 125 * 15 = 5237 ∧
    (3840 : Nat) * 2 = 7680 ∧
    (5237 : Nat) * 4 < 7 * 7680 := by decide

theorem pinsker_kl_perfect_square (N rn_n rn_d y_n y_d : Int) :
    2 * (N * N * rn_n * rn_n * y_n * y_n) * (4 * rn_d * rn_d * y_d * y_d) =
      4 * (N * rn_n * y_n) * (N * rn_n * y_n) * (2 * rn_d * rn_d * y_d * y_d) := by
  have h := poly_eq_of_norm [N, rn_n, rn_d, y_n, y_d]
    (e1 := PExpr.mul (PExpr.mul (pc 2) (PExpr.mul (PExpr.mul (psq p0) (psq p1)) (psq p3)))
      (PExpr.mul (pc 4) (PExpr.mul (psq p2) (psq p4))))
    (e2 := PExpr.mul (PExpr.mul (PExpr.mul (pc 4) (PExpr.mul (PExpr.mul p0 p1) p3))
      (PExpr.mul (PExpr.mul p0 p1) p3))
      (PExpr.mul (pc 2) (PExpr.mul (psq p2) (psq p4))))
    (by decide)
  simpa only [PExpr.eval, psq, pc, p0, p1, p2, p3, p4, ofIntR_int_eq, List.getD_cons_zero, List.getD_cons_succ, Int.mul_assoc] using h

/-! ## 6. Cleared-denominator threshold certificates (d = 4) -/

/-- Universal system: `K = k0 - 6u > 0`; `y > 0` lies above the positive root of
`l1 y^2 - sqrt(G) (6u) / sqrt(K) y - 1`; `c^2 K ≥ u^2 y^2`; `10 c + 12 c^2 < 1`.
Each rational `x` is passed as `xn / xd`; `G = c_g^2 + 1`. -/
abbrev UnivCert (un ud k0n k0d gn gd l1n l1d yn yd cn cd : Int) : Prop :=
  0 < ud ∧ 0 < k0d ∧ 0 < gd ∧ 0 < l1d ∧ 0 < yd ∧ 0 < cd ∧ 0 < un ∧ 0 < yn ∧ 0 < cn ∧
  0 < k0n * ud - 6 * un * k0d ∧
  l1d * yd * yd ≤ l1n * yn * yn ∧
  gn * (6 * un) ^ 2 * yn ^ 2 * yd ^ 2 * l1d ^ 2 * (k0d * ud) ≤
    (l1n * yn * yn - l1d * yd * yd) ^ 2 * (k0n * ud - 6 * un * k0d) * gd * ud ^ 2 ∧
  un * un * yn * yn * (k0d * ud) * cd * cd ≤
    cn * cn * (k0n * ud - 6 * un * k0d) * ud * ud * yd * yd ∧
  10 * cn * cd + 12 * cn * cn < cd * cd

theorem cert_g2_7_4d :
    UnivCert 157 15625 1 7 25 9 2 7 516061477 200000000 45114089 500000000 := by decide

theorem cert_f4_26_4d :
    UnivCert 10863 5000000 3 104 37 9 1 13 5222064463 1000000000 45114741 500000000 := by decide

theorem cert_e6_27_4d :
    UnivCert 13847 5000000 1 27 481 81 26 243 4655737047 1000000000 45113809 500000000 := by decide

theorem cert_e7_56_4d :
    UnivCert 2027 2000000 3 224 29 4 19 448 152248089 20000000 22556503 250000000 := by decide

theorem cert_e8_248_4d :
    UnivCert 8357 100000000 1 992 293 45 1 248 6075500529 250000000 90227887 1000000000 := by decide

theorem cert_g2_14_adj_4d :
    UnivCert 3141 2000000 1 56 10 3 1 14 2638049887 500000000 90225743 1000000000 := by decide

theorem cert_f4_52_adj_4d :
    UnivCert 32 78125 1 208 131 27 1 52 533847753 50000000 90212123 1000000000 := by decide

theorem cert_e6_78_adj_4d :
    UnivCert 2707 10000000 1 312 16 3 1 78 6623300647 500000000 45092743 500000000 := by decide

theorem cert_e7_133_adj_4d :
    UnivCert 3931 25000000 1 532 160 27 1 133 8778841991 500000000 11278263 125000000 := by decide

/-- Pinsker system (p-m)-(p-y) for `SU(N)`, `d = 4`, `R_N = 6u`, `K = 1/2 - 6u`.
`mu = mu_{0,N}`, `ge = g_eff^2`. -/
abbrev PinskerCert (N un ud mn md rn rd wn wd yn yd mun mud gen ged cn cd : Int) : Prop :=
  0 < ud ∧ 0 < md ∧ 0 < rd ∧ 0 < wd ∧ 0 < yd ∧ 0 < mud ∧ 0 < ged ∧ 0 < cd ∧
  0 < un ∧ 0 < mn ∧ 0 < rn ∧ 0 < wn ∧ 0 < yn ∧ 0 < cn ∧
  0 < ud - 12 * un ∧
  (6 * un) ^ 2 * N ^ 4 * wn * md ^ 2 ≤ mn ^ 2 * ud ^ 2 * wd * (N ^ 2 - 1) ^ 2 ∧
  (rd ≤ rn ∨
    (2 * N * (N - 1) * (6 * un) * yd ^ 2 * md ^ 2 + ud * yn ^ 2 * md ^ 2 +
      N ^ 2 * ud * yd ^ 2 * mn ^ 2) * rd ≤ rn * (N ^ 2 - 2) * ud * yd ^ 2 * md ^ 2) ∧
  (wd ≤ wn ∨ (rd + rn) * wd ≤ 2 * wn * rd) ∧
  (4 * (N ^ 2 - 3 * N + 3) * ged ≤ gen * N ^ 2 ∨
    (mun * N * ud * yd + 2 * (N ^ 2 - 3 * N + 3) * (6 * un) * yn * mud) * ged ≤
      gen * (mud * N * ud * yd)) ∧
  N ^ 2 * wn * yd ^ 2 ≤ (N ^ 2 - 1) * yn ^ 2 * wd ∧
  2 * N ^ 4 * gen * (6 * un) ^ 2 * yn ^ 2 * wd ^ 2 * yd ^ 2 * ud ≤
    ((N ^ 2 - 1) * yn ^ 2 * wd - N ^ 2 * wn * yd ^ 2) ^ 2 * (ud - 12 * un) * ged * ud ^ 2 ∧
  2 * un ^ 2 * yn ^ 2 * ud * cd ^ 2 ≤ cn ^ 2 * (ud - 12 * un) * ud ^ 2 * yd ^ 2 ∧
  10 * cn * cd + 12 * cn * cn < cd * cd

theorem cert_su3_pinsker_4d :
    PinskerCert 3 7587 200000 46953551 200000000 681199167 1000000000 26268737 31250000 1241382727 1000000000 253 648 119441793 125000000 18045969 200000000 := by decide

theorem cert_su4_pinsker_4d :
    PinskerCert 4 2353 62500 13262151 62500000 137787797 250000000 387787797 500000000 15684293 12500000 5237 7680 418477811 250000000 11278279 125000000 := by decide

theorem cert_su5_pinsker_4d :
    PinskerCert 5 18847 500000 102250161 500000000 507000853 1000000000 753500427 1000000000 313144343 250000000 6901 15000 1933163793 1000000000 45112981 500000000 := by decide

theorem cert_su6_pinsker_4d :
    PinskerCert 6 18659 500000 99201163 500000000 121069609 250000000 371069609 500000000 1270394201 1000000000 21421 45360 1166666667 500000000 22556409 250000000 := by decide

theorem cert_su8_pinsker_4d :
    PinskerCert 8 37053 1000000 193411153 1000000000 466779793 1000000000 733389897 1000000000 641604861 500000000 124993 258048 43 16 9022921 100000000 := by decide

theorem cert_su10_pinsker_4d :
    PinskerCert 10 36851 1000000 95421697 500000000 11508467 25000000 36508467 50000000 646527359 500000000 485101 990000 73 25 45114547 500000000 := by decide

/-! ## 7. Rational consistency checks

These identities only recheck the arithmetic that turns `|2 rho|^2`, `2T` and `|Lambda|^2`
into the printed constants. They do not by themselves prove any projection norm. -/

theorem fdv_adjoint_beats_cauchy_schwarz (dim r : Int) (h3 : 3 * r < dim) :
    2 * dim < 3 * (dim - r) := by
  apply Int.lt_of_sub_pos
  have heq : 3 * (dim - r) - 2 * dim = dim - 3 * r :=
    poly_eq_of_norm [dim, r]
      (e1 := PExpr.sub (PExpr.mul (pc 3) (PExpr.sub p0 p1)) (PExpr.mul (pc 2) p0))
      (e2 := PExpr.sub p0 (PExpr.mul (pc 3) p1)) (by decide)
  rw [heq]; exact Int.sub_pos_of_lt h3

/-- `4 |2 rho|^2 |Lambda|^2 / (2T)^2` equals `16/9`, `28/9`, `248/45` for `G_2, F_4, E_8`. -/
theorem rational_check_g2_f4_e8 :
    (4 * 8 * 2 : Nat) * 9 = 16 * (6 * 6) ∧
    (4 * 112 * 4 : Nat) * 9 = 28 * (24 * 24) ∧
    (4 * 9920 * 8 : Nat) * 45 = 248 * (240 * 240) := by decide

/-- `2 dim / (3 h)` equals `7/3`, `104/27`, `13/3`, `133/27`. -/
theorem rational_check_adjoint :
    (2 * 14 : Nat) * 3 = 7 * (3 * 4) ∧
    (2 * 52 : Nat) * 27 = 104 * (3 * 9) ∧
    (2 * 78 : Nat) * 3 = 13 * (3 * 12) ∧
    (2 * 133 : Nat) * 27 = 133 * (3 * 18) := by decide

/-! ## 8. Instantiation check: the ordered-ring theorems apply to `Int` -/

example (s : Int) (hs : COrdRing.one < s) : s < s * s := pinsker_subhom_step s hs

end ExceptionalSDCT52
