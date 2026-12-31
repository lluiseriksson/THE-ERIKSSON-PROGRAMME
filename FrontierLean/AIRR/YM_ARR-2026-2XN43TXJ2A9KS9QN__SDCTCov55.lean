/-
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE:
  https://airr.science/papers/ARR-2026-2XN43TXJ2A9KS9QN/
  Paper: Variance-Resolvent Closure of Schwinger-Dyson Hierarchies and Improved Strong-Coupling Thresholds for 4D Lattice Yang-Mills
  Source: papers/2026/12/2X/ARR-2026-2XN43TXJ2A9KS9QN/src/lean/SDCTCov55.lean (2026-12-26)
  Constructive pure-Init Lean 4.36.0 port (TEP-BUILDER v2 Sprint 13): replaces Lean.Grind,
  omega, and Classical.choice-dependent Init.Data.Rat with an explicit constructive linearly
  ordered commutative ring (COrdRing, satisfied by Z, Q, R) + verified constructive multivariate
  polynomial normalizer over Int + exact integer-scaled rational certificates (0 sorry, 0 warnings,
  0 Classical.choice, 0 Lean.ofReduceBool).
  Scope: algebraic steps only. No measure theory, Lie group, or Yang-Mills statement is formalized.
-/
import Init

namespace SDCTCov55

/-- Constructive linearly ordered commutative ring (satisfied by Z, Q, R without `Classical.choice`). -/
class COrdRing (α : Type u) extends Add α, Sub α, Mul α, Neg α, LE α, LT α where
  zero : α
  one : α
  add_comm : ∀ a b : α, a + b = b + a
  add_assoc : ∀ a b c : α, (a + b) + c = a + (b + c)
  add_zero : ∀ a : α, a + zero = a
  add_neg : ∀ a : α, a + (-a) = zero
  sub_eq : ∀ a b : α, a - b = a + (-b)
  mul_comm : ∀ a b : α, a * b = b * a
  mul_assoc : ∀ a b c : α, (a * b) * c = a * (b * c)
  mul_one : ∀ a : α, a * one = a
  mul_zero : ∀ a : α, a * zero = zero
  mul_add : ∀ a b c : α, a * (b + c) = a * b + a * c
  neg_mul : ∀ a b : α, (-a) * b = -(a * b)
  neg_neg : ∀ a : α, -(-a) = a
  neg_add : ∀ a b : α, -(a + b) = (-a) + (-b)
  mul_nonneg : ∀ {a b : α}, zero ≤ a → zero ≤ b → zero ≤ a * b
  mul_pos : ∀ {a b : α}, zero < a → zero < b → zero < a * b
  add_nonneg : ∀ {a b : α}, zero ≤ a → zero ≤ b → zero ≤ a + b
  add_pos_of_pos_of_nonneg : ∀ {a b : α}, zero < a → zero ≤ b → zero < a + b
  sq_nonneg : ∀ a : α, zero ≤ a * a
  le_iff_sub_nonneg : ∀ {a b : α}, a ≤ b ↔ zero ≤ b - a
  lt_iff_sub_pos : ∀ {a b : α}, a < b ↔ zero < b - a
  zero_lt_one : zero < one
  le_of_lt : ∀ {a b : α}, a < b → a ≤ b
  le_trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c

/-- Exact constructive rational number `num / den` with `den > 0` (0 `Classical.choice`). -/
structure CQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace CQ
def le (a b : CQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : CQ) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def ofInt (n : Int) : CQ := ⟨n, 1, Nat.zero_lt_one⟩
def zero : CQ := ofInt 0
end CQ

section OrderedRing
variable {α : Type u} [COrdRing α]

instance : Std.Commutative (α := α) (· + ·) := ⟨COrdRing.add_comm⟩
instance : Std.Associative (α := α) (· + ·) := ⟨COrdRing.add_assoc⟩
instance : Std.Commutative (α := α) (· * ·) := ⟨COrdRing.mul_comm⟩
instance : Std.Associative (α := α) (· * ·) := ⟨COrdRing.mul_assoc⟩

/-- Constructive `Nat` and `Int` embeddings into `COrdRing α`. -/
def ofNatR : Nat → α
  | 0 => COrdRing.zero
  | n + 1 => ofNatR n + COrdRing.one

def ofIntR : Int → α
  | Int.ofNat n => ofNatR n
  | Int.negSucc n => -(ofNatR (n + 1))

private theorem r_zero_add (a : α) : COrdRing.zero + a = a := by
  rw [COrdRing.add_comm, COrdRing.add_zero]
private theorem r_one_mul (a : α) : COrdRing.one * a = a := by
  rw [COrdRing.mul_comm, COrdRing.mul_one]
private theorem r_zero_mul (a : α) : COrdRing.zero * a = COrdRing.zero := by
  rw [COrdRing.mul_comm, COrdRing.mul_zero]
private theorem r_add_mul (a b c : α) : (a + b) * c = a * c + b * c := by
  rw [COrdRing.mul_comm, COrdRing.mul_add, COrdRing.mul_comm c a, COrdRing.mul_comm c b]
private theorem r_mul_neg (a b : α) : a * (-b) = -(a * b) := by
  rw [COrdRing.mul_comm, COrdRing.neg_mul, COrdRing.mul_comm]
private theorem r_ofIntR_one : (ofIntR 1 : α) = COrdRing.one := r_zero_add COrdRing.one
private theorem r_two_nn : COrdRing.zero ≤ (ofIntR 2 : α) := by
  show COrdRing.zero ≤ (COrdRing.zero + COrdRing.one) + COrdRing.one
  rw [r_zero_add]
  exact COrdRing.add_nonneg (COrdRing.le_of_lt COrdRing.zero_lt_one) (COrdRing.le_of_lt COrdRing.zero_lt_one)
private theorem r_one_nn : COrdRing.zero ≤ (ofIntR 1 : α) := by
  rw [r_ofIntR_one]; exact COrdRing.le_of_lt COrdRing.zero_lt_one
private theorem r_neg_zero : -(COrdRing.zero : α) = COrdRing.zero := by
  have h := COrdRing.add_neg (COrdRing.zero : α); rwa [r_zero_add] at h

private theorem ofNatR_add (m n : Nat) : ofNatR (m + n) = (ofNatR m : α) + ofNatR n := by
  induction n with
  | zero => simp only [Nat.add_zero, ofNatR, COrdRing.add_zero]
  | succ k ih =>
    change (ofNatR (m + k) : α) + COrdRing.one = ofNatR m + (ofNatR k + COrdRing.one)
    rw [ih, COrdRing.add_assoc]

private theorem ofNatR_mul (m n : Nat) : ofNatR (m * n) = (ofNatR m : α) * ofNatR n := by
  induction n with
  | zero => simp only [Nat.mul_zero, ofNatR, COrdRing.mul_zero]
  | succ k ih => simp only [Nat.mul_succ, ofNatR_add, ofNatR, ih, COrdRing.mul_add, COrdRing.mul_one]

private theorem ofIntR_neg (k : Int) : (ofIntR (-k) : α) = -(ofIntR k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact r_neg_zero.symm
    | succ m => rfl
  | negSucc n => exact (COrdRing.neg_neg _).symm

private theorem ofIntR_add_nat_neg (m n : Nat) :
    (ofIntR (Int.subNatNat m n) : α) = ofNatR m + -(ofNatR n) := by
  unfold Int.subNatNat
  cases h : n - m with
  | zero =>
    have hnm : n ≤ m := Nat.le_of_sub_eq_zero h
    have hm : m = (m - n) + n := (Nat.sub_add_cancel hnm).symm
    show (ofNatR (m - n) : α) = ofNatR m + -(ofNatR n)
    have hm' : (ofNatR m : α) = ofNatR (m - n) + ofNatR n := by
      calc (ofNatR m : α) = ofNatR ((m - n) + n) := congrArg ofNatR hm
        _ = ofNatR (m - n) + ofNatR n := ofNatR_add (m - n) n
    rw [hm', COrdRing.add_assoc, COrdRing.add_neg, COrdRing.add_zero]
  | succ k =>
    have hk : n = m + (k + 1) := by
      have h2 : m ≤ n := Nat.le_of_lt (Nat.lt_of_sub_eq_succ h)
      have := Nat.sub_add_cancel h2
      rw [h] at this
      rw [← this, Nat.add_comm]
    show -(ofNatR (k + 1) : α) = ofNatR m + -(ofNatR n)
    have hn' : (ofNatR n : α) = ofNatR m + ofNatR (k + 1) := by
      calc (ofNatR n : α) = ofNatR (m + (k + 1)) := congrArg ofNatR hk
        _ = ofNatR m + ofNatR (k + 1) := ofNatR_add m (k + 1)
    rw [hn', COrdRing.neg_add,
        (COrdRing.add_assoc (ofNatR m : α) (-(ofNatR m)) (-(ofNatR (k + 1)))).symm,
        COrdRing.add_neg, r_zero_add]

private theorem ofIntR_add (a b : Int) : (ofIntR (a + b) : α) = ofIntR a + ofIntR b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatR_add m n
    | negSucc n =>
      show (ofIntR (Int.subNatNat m (n + 1)) : α) = ofNatR m + -(ofNatR (n + 1))
      exact ofIntR_add_nat_neg m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      show (ofIntR (Int.subNatNat n (m + 1)) : α) = -(ofNatR (m + 1)) + ofNatR n
      rw [ofIntR_add_nat_neg n (m + 1), COrdRing.add_comm]
    | negSucc n =>
      show -(ofNatR (m + n + 2) : α) = -(ofNatR (m + 1)) + -(ofNatR (n + 1))
      rw [show m + n + 2 = (m + 1) + (n + 1) by
            calc m + n + 2 = (m + n + 1) + 1 := rfl
              _ = (m + 1 + n) + 1 := by rw [Nat.add_right_comm m n 1]
              _ = (m + 1) + (n + 1) := Nat.add_assoc (m + 1) n 1,
          ofNatR_add, COrdRing.neg_add]

private theorem ofIntR_mul (a b : Int) : (ofIntR (a * b) : α) = ofIntR a * ofIntR b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatR_mul m n
    | negSucc n =>
      show (ofIntR (-(Int.ofNat (m * (n + 1)))) : α) = ofNatR m * -(ofNatR (n + 1))
      rw [ofIntR_neg, r_mul_neg]; exact congrArg Neg.neg (ofNatR_mul m (n + 1))
  | negSucc m =>
    cases b with
    | ofNat n =>
      show (ofIntR (-(Int.ofNat ((m + 1) * n))) : α) = -(ofNatR (m + 1)) * ofNatR n
      rw [ofIntR_neg, COrdRing.neg_mul]; exact congrArg Neg.neg (ofNatR_mul (m + 1) n)
    | negSucc n =>
      show (ofNatR ((m + 1) * (n + 1)) : α) = -(ofNatR (m + 1)) * -(ofNatR (n + 1))
      rw [COrdRing.neg_mul, r_mul_neg, COrdRing.neg_neg, ofNatR_mul]

/-- Constructive multivariate polynomial normalizer over `Int` (0 `Classical.choice`). -/
abbrev Mon := List Nat
abbrev Poly := List (Int × Mon)

private def monEval (env : List α) : Mon → α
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

private def pEval (env : List α) : Poly → α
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
      | true =>
        rw [h1, Bool.true_and] at h
        rw [of_decide_eq_true h1, ih h]

private theorem monEval_ins (env : List α) (i : Nat) (ms : Mon) :
    monEval env (monIns i ms) = env.getD i COrdRing.zero * monEval env ms := by
  induction ms with
  | nil => simp only [monIns, monEval]
  | cons j js ih =>
    unfold monIns
    split
    · simp only [monEval]
    · simp only [monEval, ih]; ac_rfl

private theorem monEval_mul (env : List α) (m1 m2 : Mon) :
    monEval env (monMul m1 m2) = monEval env m1 * monEval env m2 := by
  induction m1 with
  | nil => simp only [monMul, monEval, r_one_mul]
  | cons i is ih => simp only [monMul, monEval_ins, ih, monEval, COrdRing.mul_assoc]

private theorem pEval_insert (env : List α) (c : Int) (m : Mon) (p : Poly) :
    pEval env (pInsert c m p) = ofIntR c * monEval env m + pEval env p := by
  induction p with
  | nil =>
    unfold pInsert
    split
    · rename_i h
      have hc : c = 0 := of_decide_eq_true h
      subst hc
      show COrdRing.zero = COrdRing.zero * monEval env m + COrdRing.zero
      rw [r_zero_mul, COrdRing.add_zero]
    · simp only [pEval, COrdRing.add_zero]
  | cons hd rest ih =>
    rcases hd with ⟨c', m'⟩
    unfold pInsert
    split
    · rename_i heq
      have hm : m = m' := monEq_sound heq
      subst hm
      dsimp only []
      split
      · rename_i hs
        have hz : c + c' = 0 := of_decide_eq_true hs
        simp only [pEval]
        have hsum : (ofIntR c : α) * monEval env m + ofIntR c' * monEval env m = COrdRing.zero := by
          rw [← r_add_mul, ← ofIntR_add, hz]
          show COrdRing.zero * monEval env m = COrdRing.zero
          exact r_zero_mul _
        rw [← COrdRing.add_assoc, hsum, r_zero_add]
      · simp only [pEval, ofIntR_add, r_add_mul, COrdRing.add_assoc]
    · split
      · split
        · rename_i hc0
          have hc : c = 0 := of_decide_eq_true hc0
          subst hc
          show ofIntR c' * monEval env m' + pEval env rest =
               COrdRing.zero * monEval env m + (ofIntR c' * monEval env m' + pEval env rest)
          rw [r_zero_mul, r_zero_add]
        · simp only [pEval]
      · simp only [pEval, ih]; ac_rfl

private theorem pEval_add (env : List α) (p q : Poly) :
    pEval env (pAdd p q) = pEval env p + pEval env q := by
  induction p with
  | nil => simp only [pAdd, pEval, r_zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    simp only [pAdd, pEval_insert, ih, pEval, COrdRing.add_assoc]

private theorem pEval_neg (env : List α) (p : Poly) :
    pEval env (pNeg p) = -(pEval env p) := by
  induction p with
  | nil => simp only [pNeg, pEval, r_neg_zero]
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    simp only [pNeg, pEval, ofIntR_neg, COrdRing.neg_mul, ih, COrdRing.neg_add]

private theorem pEval_scale (env : List α) (c : Int) (m : Mon) (p : Poly) :
    pEval env (pScale c m p) = (ofIntR c * monEval env m) * pEval env p := by
  induction p with
  | nil => simp only [pScale, pEval, COrdRing.mul_zero]
  | cons hd rest ih =>
    rcases hd with ⟨c', m'⟩
    simp only [pScale, pEval_insert, ih, pEval, ofIntR_mul, monEval_mul, COrdRing.mul_add]
    congr 1; ac_rfl

private theorem pEval_mul (env : List α) (p q : Poly) :
    pEval env (pMul p q) = pEval env p * pEval env q := by
  induction p with
  | nil => simp only [pMul, pEval, r_zero_mul]
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    simp only [pMul, pEval_add, pEval_scale, ih, pEval, r_add_mul]

/-- Inductive polynomial AST reflecting ring expressions for 0-`Classical.choice` identity checking. -/
inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

private def PExpr.eval (env : List α) : PExpr → α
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

private theorem pEval_norm (env : List α) (e : PExpr) :
    pEval env e.norm = e.eval env := by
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
      cases h1 : (decide (c1 = c2)) with
      | false => rw [h1] at h; contradiction
      | true =>
        rw [h1, Bool.true_and] at h
        cases h2 : monEq m1 m2 with
        | false => rw [h2] at h; contradiction
        | true =>
          rw [h2, Bool.true_and] at h
          rw [of_decide_eq_true h1, monEq_sound h2, ih h]

private theorem poly_eq_of_norm (env : List α) {e1 e2 : PExpr}
    (h : pEq e1.norm e2.norm = true) : e1.eval env = e2.eval env := by
  rw [← pEval_norm env e1, ← pEval_norm env e2, pEq_sound h]

private theorem le_of_sub_eq_nonneg {a b d : α} (h : b - a = d) (hd : COrdRing.zero ≤ d) : a ≤ b :=
  (COrdRing.le_iff_sub_nonneg).mpr (by rwa [h])

private theorem lt_of_sub_eq_pos {a b d : α} (h : b - a = d) (hd : COrdRing.zero < d) : a < b :=
  (COrdRing.lt_iff_sub_pos).mpr (by rwa [h])

/-! ## 0. Two multiplication facts -/

theorem mul_nn {a b : α} (ha : COrdRing.zero ≤ a) (hb : COrdRing.zero ≤ b) :
    COrdRing.zero ≤ a * b := COrdRing.mul_nonneg ha hb

theorem mul_ps {a b : α} (ha : COrdRing.zero < a) (hb : COrdRing.zero < b) :
    COrdRing.zero < a * b := COrdRing.mul_pos ha hb

theorem sq_nn (z : α) : COrdRing.zero ≤ z * z := COrdRing.sq_nonneg z

/-! ## 1. Pointwise gradient bound `g_N^*` (Lemma 2.3) -/

private def p0 := PExpr.var 0
private def p1 := PExpr.var 1
private def p2 := PExpr.var 2
private def p3 := PExpr.var 3
private def p4 := PExpr.var 4
private def p5 := PExpr.var 5
private def p6 := PExpr.var 6
private def c (k : Int) := PExpr.const k

theorem g_star_branch1_factor (N s : α) :
    ofIntR 4 * (N * N - ofIntR 3 * N + ofIntR 3) - (N * N - s * s + ofIntR 4 * s * (N - ofIntR 2))
      = ((N - ofIntR 2) - s) * (ofIntR 3 * (N - ofIntR 2) - s) := by
  exact poly_eq_of_norm [N, s]
    (e1 := PExpr.sub (PExpr.mul (c 4) (PExpr.add (PExpr.sub (PExpr.mul p0 p0) (PExpr.mul (c 3) p0)) (c 3)))
                     (PExpr.add (PExpr.sub (PExpr.mul p0 p0) (PExpr.mul p1 p1)) (PExpr.mul (PExpr.mul (c 4) p1) (PExpr.sub p0 (c 2)))))
    (e2 := PExpr.mul (PExpr.sub (PExpr.sub p0 (c 2)) p1)
                     (PExpr.sub (PExpr.mul (c 3) (PExpr.sub p0 (c 2))) p1))
    (by decide)

theorem g_star_branch1_le (N s : α) (hN : ofIntR 3 ≤ N) (hs1 : s ≤ N - ofIntR 2) :
    N * N - s * s + ofIntR 4 * s * (N - ofIntR 2) ≤ ofIntR 4 * (N * N - ofIntR 3 * N + ofIntR 3) := by
  have h1 : COrdRing.zero ≤ (N - ofIntR 2) - s := (COrdRing.le_iff_sub_nonneg).mp hs1
  have hNm3 : COrdRing.zero ≤ N - ofIntR 3 := (COrdRing.le_iff_sub_nonneg).mp hN
  have h2 : COrdRing.zero ≤ ofIntR 3 * (N - ofIntR 2) - s := by
    have heq : ofIntR 3 * (N - ofIntR 2) - s = ((N - ofIntR 2) - s) + ofIntR 2 * (N - ofIntR 3) + ofIntR 2 := by
      exact poly_eq_of_norm [N, s]
        (e1 := PExpr.sub (PExpr.mul (c 3) (PExpr.sub p0 (c 2))) p1)
        (e2 := PExpr.add (PExpr.add (PExpr.sub (PExpr.sub p0 (c 2)) p1) (PExpr.mul (c 2) (PExpr.sub p0 (c 3)))) (c 2))
        (by decide)
    rw [heq]
    have h2nn : COrdRing.zero ≤ (ofIntR 2 : α) := r_two_nn
    exact COrdRing.add_nonneg (COrdRing.add_nonneg h1 (mul_nn h2nn hNm3)) h2nn
  exact le_of_sub_eq_nonneg (g_star_branch1_factor N s) (mul_nn h1 h2)

theorem g_star_branch2_factor (N s : α) :
    ofIntR 4 * (N * N - ofIntR 3 * N + ofIntR 3) - (N * N - (ofIntR 2 * N - ofIntR 3) * s * s + ofIntR 2 * (N - ofIntR 2) * N * s)
      = (s - (N - ofIntR 2)) * ((ofIntR 2 * N - ofIntR 3) * (s - (N - ofIntR 2)) + ofIntR 2 * ((N - ofIntR 2) * (N - ofIntR 3))) := by
  exact poly_eq_of_norm [N, s]
    (e1 := PExpr.sub (PExpr.mul (c 4) (PExpr.add (PExpr.sub (PExpr.mul p0 p0) (PExpr.mul (c 3) p0)) (c 3)))
                     (PExpr.add (PExpr.sub (PExpr.mul p0 p0) (PExpr.mul (PExpr.mul (PExpr.sub (PExpr.mul (c 2) p0) (c 3)) p1) p1))
                                (PExpr.mul (PExpr.mul (PExpr.mul (c 2) (PExpr.sub p0 (c 2))) p0) p1)))
    (e2 := PExpr.mul (PExpr.sub p1 (PExpr.sub p0 (c 2)))
                     (PExpr.add (PExpr.mul (PExpr.sub (PExpr.mul (c 2) p0) (c 3)) (PExpr.sub p1 (PExpr.sub p0 (c 2))))
                                (PExpr.mul (c 2) (PExpr.mul (PExpr.sub p0 (c 2)) (PExpr.sub p0 (c 3))))))
    (by decide)

theorem g_star_branch2_le (N s : α) (hN : ofIntR 3 ≤ N) (hs1 : N - ofIntR 2 ≤ s) :
    N * N - (ofIntR 2 * N - ofIntR 3) * s * s + ofIntR 2 * (N - ofIntR 2) * N * s ≤ ofIntR 4 * (N * N - ofIntR 3 * N + ofIntR 3) := by
  have ha : COrdRing.zero ≤ s - (N - ofIntR 2) := (COrdRing.le_iff_sub_nonneg).mp hs1
  have hd : COrdRing.zero ≤ N - ofIntR 3 := (COrdRing.le_iff_sub_nonneg).mp hN
  have h1nn : COrdRing.zero ≤ (ofIntR 1 : α) := r_one_nn
  have h2nn : COrdRing.zero ≤ (ofIntR 2 : α) := r_two_nn
  have hb : COrdRing.zero ≤ ofIntR 2 * N - ofIntR 3 := by
    rw [show ofIntR 2 * N - ofIntR 3 = ofIntR 2 * (N - ofIntR 3) + ofIntR 3 from
      poly_eq_of_norm [N] (e1 := PExpr.sub (PExpr.mul (c 2) p0) (c 3))
        (e2 := PExpr.add (PExpr.mul (c 2) (PExpr.sub p0 (c 3))) (c 3)) (by decide)]
    exact COrdRing.add_nonneg (mul_nn h2nn hd) ((by rw [show (ofIntR 3 : α) = ofIntR 2 + ofIntR 1 from (ofIntR_add 2 1)]; exact COrdRing.add_nonneg r_two_nn r_one_nn))
  have hc : COrdRing.zero ≤ N - ofIntR 2 := by
    rw [show N - ofIntR 2 = (N - ofIntR 3) + ofIntR 1 from
      poly_eq_of_norm [N] (e1 := PExpr.sub p0 (c 2)) (e2 := PExpr.add (PExpr.sub p0 (c 3)) (c 1)) (by decide)]
    exact COrdRing.add_nonneg hd h1nn
  exact le_of_sub_eq_nonneg (g_star_branch2_factor N s)
    (mul_nn ha (COrdRing.add_nonneg (mul_nn hb ha) (mul_nn h2nn (mul_nn hc hd))))

/-! ## 2. Variance-resolvent algebra -/

theorem polarization_const_one (a b : α) :
    (a + b) * (a + b) + (a - b) * (a - b) = ofIntR 2 * (a * a + b * b) := by
  exact poly_eq_of_norm [a, b]
    (e1 := PExpr.add (PExpr.mul (PExpr.add p0 p1) (PExpr.add p0 p1))
                     (PExpr.mul (PExpr.sub p0 p1) (PExpr.sub p0 p1)))
    (e2 := PExpr.mul (c 2) (PExpr.add (PExpr.mul p0 p0) (PExpr.mul p1 p1)))
    (by decide)

theorem variance_resolvent_rearrangement (lam mu v cv w g p phi : α)
    (h1 : lam * v = w - cv) (h2 : mu * cv = g - p - phi) :
    mu * (lam * v) = mu * w - g + p + phi := by
  rw [h1]
  have hm : mu * (w - cv) = mu * w - mu * cv := by
    rw [COrdRing.sub_eq, COrdRing.mul_add, r_mul_neg, ← COrdRing.sub_eq]
  rw [hm, h2]
  exact poly_eq_of_norm [mu, w, g, p, phi]
    (e1 := PExpr.sub (PExpr.mul p0 p1) (PExpr.sub (PExpr.sub p2 p3) p4))
    (e2 := PExpr.add (PExpr.add (PExpr.sub (PExpr.mul p0 p1) p2) p3) p4)
    (by decide)

theorem poincare_fourth_coeff_le_5 (L2 r v : α) (hv : COrdRing.zero ≤ v) (hpoinc : r * v ≤ L2) :
    ofIntR 4 * L2 * v + r * v * v ≤ ofIntR 5 * L2 * v := by
  have heq : ofIntR 5 * L2 * v - (ofIntR 4 * L2 * v + r * v * v) = (L2 - r * v) * v := by
    exact poly_eq_of_norm [L2, r, v]
      (e1 := PExpr.sub (PExpr.mul (PExpr.mul (c 5) p0) p2)
                       (PExpr.add (PExpr.mul (PExpr.mul (c 4) p0) p2) (PExpr.mul (PExpr.mul p1 p2) p2)))
      (e2 := PExpr.mul (PExpr.sub p0 (PExpr.mul p1 p2)) p2)
      (by decide)
  exact le_of_sub_eq_nonneg heq (mul_nn ((COrdRing.le_iff_sub_nonneg).mp hpoinc) hv)

theorem amgm_y32_le_half_sum (y : α) :
    ofIntR 4 * y * y * y ≤ (y + y * y) * (y + y * y) := by
  have heq : (y + y * y) * (y + y * y) - ofIntR 4 * y * y * y = (y * (y - ofIntR 1)) * (y * (y - ofIntR 1)) := by
    exact poly_eq_of_norm [y]
      (e1 := PExpr.sub (PExpr.mul (PExpr.add p0 (PExpr.mul p0 p0)) (PExpr.add p0 (PExpr.mul p0 p0)))
                       (PExpr.mul (PExpr.mul (PExpr.mul (c 4) p0) p0) p0))
      (e2 := PExpr.mul (PExpr.mul p0 (PExpr.sub p0 (c 1))) (PExpr.mul p0 (PExpr.sub p0 (c 1))))
      (by decide)
  exact le_of_sub_eq_nonneg heq (sq_nn _)

theorem quad_root_sq_bound (A B C y : α) (hA : COrdRing.zero ≤ A) (hquad : A * y * y ≤ B * y + C) :
    (ofIntR 2 * A * y - B) * (ofIntR 2 * A * y - B) ≤ B * B + ofIntR 4 * A * C := by
  have heq : (B * B + ofIntR 4 * A * C) - (ofIntR 2 * A * y - B) * (ofIntR 2 * A * y - B) =
      ofIntR 4 * A * (B * y + C - A * y * y) := by
    exact poly_eq_of_norm [A, B, C, y]
      (e1 := PExpr.sub (PExpr.add (PExpr.mul p1 p1) (PExpr.mul (PExpr.mul (c 4) p0) p2))
                       (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.mul (c 2) p0) p3) p1)
                                  (PExpr.sub (PExpr.mul (PExpr.mul (c 2) p0) p3) p1)))
      (e2 := PExpr.mul (PExpr.mul (c 4) p0) (PExpr.sub (PExpr.add (PExpr.mul p1 p3) p2) (PExpr.mul (PExpr.mul p0 p3) p3)))
      (by decide)
  have h1nn : COrdRing.zero ≤ (ofIntR 1 : α) := r_one_nn
  have h4nn : COrdRing.zero ≤ (ofIntR 4 : α) := by
    rw [show (ofIntR 4 : α) = ofIntR 2 + ofIntR 2 from (ofIntR_add 2 2)]
    exact COrdRing.add_nonneg r_two_nn r_two_nn
  exact le_of_sub_eq_nonneg heq (mul_nn (mul_nn h4nn hA) ((COrdRing.le_iff_sub_nonneg).mp hquad))

theorem su_c23_eliminate (l2 l3 R C2 C3 r2 r3 : α)
    (hl3 : COrdRing.zero ≤ l3) (hR : COrdRing.zero ≤ R)
    (h1 : ofIntR 2 * l2 * C2 ≤ r2 + R * C3)
    (h2 : ofIntR 6 * l3 * C3 ≤ ofIntR 2 * r3 + ofIntR 3 * R * C2) :
    ofIntR 3 * (ofIntR 4 * l2 * l3 - R * R) * C2 ≤ ofIntR 6 * l3 * r2 + ofIntR 2 * R * r3 := by
  have heq : (ofIntR 6 * l3 * r2 + ofIntR 2 * R * r3) - ofIntR 3 * (ofIntR 4 * l2 * l3 - R * R) * C2 =
      ofIntR 6 * l3 * (r2 + R * C3 - ofIntR 2 * l2 * C2) + R * (ofIntR 2 * r3 + ofIntR 3 * R * C2 - ofIntR 6 * l3 * C3) := by
    exact poly_eq_of_norm [l2, l3, R, C2, C3, r2, r3]
      (e1 := PExpr.sub (PExpr.add (PExpr.mul (PExpr.mul (c 6) p1) p5) (PExpr.mul (PExpr.mul (c 2) p2) p6))
                       (PExpr.mul (PExpr.mul (c 3) (PExpr.sub (PExpr.mul (PExpr.mul (c 4) p0) p1) (PExpr.mul p2 p2))) p3))
      (e2 := PExpr.add (PExpr.mul (PExpr.mul (c 6) p1) (PExpr.sub (PExpr.add p5 (PExpr.mul p2 p4)) (PExpr.mul (PExpr.mul (c 2) p0) p3)))
                       (PExpr.mul p2 (PExpr.sub (PExpr.add (PExpr.mul (c 2) p6) (PExpr.mul (PExpr.mul (c 3) p2) p3)) (PExpr.mul (PExpr.mul (c 6) p1) p4))))
      (by decide)
  have h1nn : COrdRing.zero ≤ (ofIntR 1 : α) := r_one_nn
  have h2nn : COrdRing.zero ≤ (ofIntR 2 : α) := r_two_nn
  have h6nn : COrdRing.zero ≤ (ofIntR 6 : α) := by
    rw [show (ofIntR 6 : α) = (ofIntR 2 + ofIntR 2) + ofIntR 2 from by rw [← ofIntR_add, ← ofIntR_add]; rfl]
    exact COrdRing.add_nonneg (COrdRing.add_nonneg r_two_nn r_two_nn) r_two_nn
  exact le_of_sub_eq_nonneg heq
    (COrdRing.add_nonneg (mul_nn (mul_nn h6nn hl3) ((COrdRing.le_iff_sub_nonneg).mp h1))
                         (mul_nn hR ((COrdRing.le_iff_sub_nonneg).mp h2)))

theorem spso_c23_eliminate (g R C2 C3 r2 r3 : α)
    (hg : COrdRing.zero ≤ g) (hR : COrdRing.zero ≤ R)
    (h1 : g * C2 ≤ r2 + R * C3)
    (h2 : ofIntR 3 * g * C3 ≤ ofIntR 2 * r3 + ofIntR 3 * R * C2) :
    ofIntR 3 * (g * g - R * R) * C2 ≤ ofIntR 3 * g * r2 + ofIntR 2 * R * r3 := by
  have heq : (ofIntR 3 * g * r2 + ofIntR 2 * R * r3) - ofIntR 3 * (g * g - R * R) * C2 =
      ofIntR 3 * g * (r2 + R * C3 - g * C2) + R * (ofIntR 2 * r3 + ofIntR 3 * R * C2 - ofIntR 3 * g * C3) := by
    exact poly_eq_of_norm [g, R, C2, C3, r2, r3]
      (e1 := PExpr.sub (PExpr.add (PExpr.mul (PExpr.mul (c 3) p0) p4) (PExpr.mul (PExpr.mul (c 2) p1) p5))
                       (PExpr.mul (PExpr.mul (c 3) (PExpr.sub (PExpr.mul p0 p0) (PExpr.mul p1 p1))) p2))
      (e2 := PExpr.add (PExpr.mul (PExpr.mul (c 3) p0) (PExpr.sub (PExpr.add p4 (PExpr.mul p1 p3)) (PExpr.mul p0 p2)))
                       (PExpr.mul p1 (PExpr.sub (PExpr.add (PExpr.mul (c 2) p5) (PExpr.mul (PExpr.mul (c 3) p1) p2)) (PExpr.mul (PExpr.mul (c 3) p0) p3))))
      (by decide)
  have h1nn : COrdRing.zero ≤ (ofIntR 1 : α) := r_one_nn
  have h3nn : COrdRing.zero ≤ (ofIntR 3 : α) := by
    rw [show (ofIntR 3 : α) = ofIntR 2 + ofIntR 1 from (ofIntR_add 2 1)]
    exact COrdRing.add_nonneg r_two_nn r_one_nn
  exact le_of_sub_eq_nonneg heq
    (COrdRing.add_nonneg (mul_nn (mul_nn h3nn hg) ((COrdRing.le_iff_sub_nonneg).mp h1))
                         (mul_nn hR ((COrdRing.le_iff_sub_nonneg).mp h2)))

theorem spso_c23_denom_pos (g R : α) (hR : COrdRing.zero ≤ R) (hlt : R < g) :
    COrdRing.zero < g * g - R * R := by
  have h1 : COrdRing.zero < g - R := (COrdRing.lt_iff_sub_pos).mp hlt
  have h2 : COrdRing.zero < g + R := by
    rw [show g + R = (g - R) + (R + R) from
      poly_eq_of_norm [g, R] (e1 := PExpr.add p0 p1) (e2 := PExpr.add (PExpr.sub p0 p1) (PExpr.add p1 p1)) (by decide)]
    exact COrdRing.add_pos_of_pos_of_nonneg h1 (COrdRing.add_nonneg hR hR)
  have heq : g * g - R * R = (g - R) * (g + R) := by
    exact poly_eq_of_norm [g, R] (e1 := PExpr.sub (PExpr.mul p0 p0) (PExpr.mul p1 p1))
      (e2 := PExpr.mul (PExpr.sub p0 p1) (PExpr.add p0 p1)) (by decide)
  rw [heq]; exact mul_ps h1 h2

/-! ## 3. Even-vertex star resolvent (Theorem 4.1) -/

theorem star_system_solution (k cc w v1 v2 v3 v4 dl : α)
    (h1 : v1 = cc * dl + cc * (v3 + k * v4)) (h2 : v2 = cc * (v3 + k * v4))
    (h3 : v3 = (ofIntR 1 + ofIntR 2 * cc) * w) (h4 : v4 = (ofIntR 1 + cc) * w)
    (h5 : cc * (v1 + v2) = (ofIntR 1 + ofIntR 2 * cc) * w - cc * k * (ofIntR 1 + cc) * w) :
    cc * cc * dl = (ofIntR 1 + ofIntR 2 * cc) * (ofIntR 1 - k * cc - (k + ofIntR 2) * cc * cc) * w
      ∧ cc * (v1 + v2 + v3 + k * v4) = (ofIntR 1 + cc) * (ofIntR 1 + ofIntR 2 * cc) * w := by
  constructor
  · have hcc : cc * (v1 + v2) = cc * cc * dl + ofIntR 2 * cc * cc * (v3 + k * v4) := by
      rw [h1, h2]
      exact poly_eq_of_norm [k, cc, dl, v3, v4]
        (e1 := PExpr.mul p1 (PExpr.add (PExpr.add (PExpr.mul p1 p2) (PExpr.mul p1 (PExpr.add p3 (PExpr.mul p0 p4))))
                                       (PExpr.mul p1 (PExpr.add p3 (PExpr.mul p0 p4)))))
        (e2 := PExpr.add (PExpr.mul (PExpr.mul p1 p1) p2)
                         (PExpr.mul (PExpr.mul (PExpr.mul (c 2) p1) p1) (PExpr.add p3 (PExpr.mul p0 p4))))
        (by decide)
    rw [h3, h4] at hcc
    have heq : cc * cc * dl = cc * (v1 + v2) - ofIntR 2 * cc * cc * ((ofIntR 1 + ofIntR 2 * cc) * w + k * ((ofIntR 1 + cc) * w)) := by
      rw [hcc]
      exact poly_eq_of_norm [k, cc, w, dl]
        (e1 := PExpr.mul (PExpr.mul p1 p1) p3)
        (e2 := PExpr.sub (PExpr.add (PExpr.mul (PExpr.mul p1 p1) p3)
                                    (PExpr.mul (PExpr.mul (PExpr.mul (c 2) p1) p1)
                                               (PExpr.add (PExpr.mul (PExpr.add (c 1) (PExpr.mul (c 2) p1)) p2)
                                                          (PExpr.mul p0 (PExpr.mul (PExpr.add (c 1) p1) p2)))))
                         (PExpr.mul (PExpr.mul (PExpr.mul (c 2) p1) p1)
                                    (PExpr.add (PExpr.mul (PExpr.add (c 1) (PExpr.mul (c 2) p1)) p2)
                                               (PExpr.mul p0 (PExpr.mul (PExpr.add (c 1) p1) p2)))))
        (by decide)
    rw [heq, h5]
    exact poly_eq_of_norm [k, cc, w]
      (e1 := PExpr.sub (PExpr.sub (PExpr.mul (PExpr.add (c 1) (PExpr.mul (c 2) p1)) p2)
                                  (PExpr.mul (PExpr.mul (PExpr.mul p1 p0) (PExpr.add (c 1) p1)) p2))
                       (PExpr.mul (PExpr.mul (PExpr.mul (c 2) p1) p1)
                                  (PExpr.add (PExpr.mul (PExpr.add (c 1) (PExpr.mul (c 2) p1)) p2)
                                             (PExpr.mul p0 (PExpr.mul (PExpr.add (c 1) p1) p2)))))
      (e2 := PExpr.mul (PExpr.mul (PExpr.add (c 1) (PExpr.mul (c 2) p1))
                                  (PExpr.sub (PExpr.sub (c 1) (PExpr.mul p0 p1))
                                             (PExpr.mul (PExpr.mul (PExpr.add p0 (c 2)) p1) p1))) p2)
      (by decide)
  · have hsum : cc * (v1 + v2 + v3 + k * v4) = cc * (v1 + v2) + cc * (v3 + k * v4) := by
      exact poly_eq_of_norm [k, cc, v1, v2, v3, v4]
        (e1 := PExpr.mul p1 (PExpr.add (PExpr.add (PExpr.add p2 p3) p4) (PExpr.mul p0 p5)))
        (e2 := PExpr.add (PExpr.mul p1 (PExpr.add p2 p3)) (PExpr.mul p1 (PExpr.add p4 (PExpr.mul p0 p5))))
        (by decide)
    rw [hsum, h5, h3, h4]
    exact poly_eq_of_norm [k, cc, w]
      (e1 := PExpr.add (PExpr.sub (PExpr.mul (PExpr.add (c 1) (PExpr.mul (c 2) p1)) p2)
                                  (PExpr.mul (PExpr.mul (PExpr.mul p1 p0) (PExpr.add (c 1) p1)) p2))
                       (PExpr.mul p1 (PExpr.add (PExpr.mul (PExpr.add (c 1) (PExpr.mul (c 2) p1)) p2)
                                                (PExpr.mul p0 (PExpr.mul (PExpr.add (c 1) p1) p2)))))
      (e2 := PExpr.mul (PExpr.mul (PExpr.add (c 1) p1) (PExpr.add (c 1) (PExpr.mul (c 2) p1))) p2)
      (by decide)

theorem star_den_pos_implies_D_pos (d cc : α) (hc : COrdRing.zero < cc)
    (hden : COrdRing.zero < ofIntR 1 - ofIntR 2 * (d - ofIntR 2) * cc - ofIntR 2 * (d - ofIntR 1) * cc * cc) :
    COrdRing.zero < ofIntR 1 - ofIntR 2 * (d - ofIntR 3) * cc - ofIntR 2 * (d - ofIntR 2) * cc * cc := by
  have h1c : COrdRing.zero < ofIntR 1 + cc :=
    COrdRing.add_pos_of_pos_of_nonneg (by rw [r_ofIntR_one]; exact COrdRing.zero_lt_one) (COrdRing.le_of_lt hc)
  have h2nn : COrdRing.zero ≤ (ofIntR 2 : α) := r_two_nn
  have heq : ofIntR 1 - ofIntR 2 * (d - ofIntR 3) * cc - ofIntR 2 * (d - ofIntR 2) * cc * cc =
      (ofIntR 1 - ofIntR 2 * (d - ofIntR 2) * cc - ofIntR 2 * (d - ofIntR 1) * cc * cc) +
        ofIntR 2 * (cc * (ofIntR 1 + cc)) := by
    exact poly_eq_of_norm [d, cc]
      (e1 := PExpr.sub (PExpr.sub (c 1) (PExpr.mul (PExpr.mul (c 2) (PExpr.sub p0 (c 3))) p1))
                       (PExpr.mul (PExpr.mul (PExpr.mul (c 2) (PExpr.sub p0 (c 2))) p1) p1))
      (e2 := PExpr.add (PExpr.sub (PExpr.sub (c 1) (PExpr.mul (PExpr.mul (c 2) (PExpr.sub p0 (c 2))) p1))
                                  (PExpr.mul (PExpr.mul (PExpr.mul (c 2) (PExpr.sub p0 (c 1))) p1) p1))
                       (PExpr.mul (c 2) (PExpr.mul p1 (PExpr.add (c 1) p1))))
      (by decide)
  rw [heq]
  exact COrdRing.add_pos_of_pos_of_nonneg hden (mul_nn h2nn (COrdRing.le_of_lt (mul_ps hc h1c)))

theorem star_num_lt_den_iff (d cc : α) :
    ofIntR 2 * (d - ofIntR 1) * cc * (ofIntR 1 + cc) < ofIntR 1 - ofIntR 2 * (d - ofIntR 2) * cc - ofIntR 2 * (d - ofIntR 1) * cc * cc
      ↔ ofIntR 2 * (ofIntR 2 * d - ofIntR 3) * cc + ofIntR 4 * (d - ofIntR 1) * cc * cc < ofIntR 1 := by
  have heq : (ofIntR 1 - ofIntR 2 * (d - ofIntR 2) * cc - ofIntR 2 * (d - ofIntR 1) * cc * cc) -
               ofIntR 2 * (d - ofIntR 1) * cc * (ofIntR 1 + cc) =
             ofIntR 1 - (ofIntR 2 * (ofIntR 2 * d - ofIntR 3) * cc + ofIntR 4 * (d - ofIntR 1) * cc * cc) := by
    exact poly_eq_of_norm [d, cc]
      (e1 := PExpr.sub (PExpr.sub (PExpr.sub (c 1) (PExpr.mul (PExpr.mul (c 2) (PExpr.sub p0 (c 2))) p1))
                                  (PExpr.mul (PExpr.mul (PExpr.mul (c 2) (PExpr.sub p0 (c 1))) p1) p1))
                       (PExpr.mul (PExpr.mul (PExpr.mul (c 2) (PExpr.sub p0 (c 1))) p1) (PExpr.add (c 1) p1)))
      (e2 := PExpr.sub (c 1) (PExpr.add (PExpr.mul (PExpr.mul (c 2) (PExpr.sub (PExpr.mul (c 2) p0) (c 3))) p1)
                                        (PExpr.mul (PExpr.mul (PExpr.mul (c 4) (PExpr.sub p0 (c 1))) p1) p1)))
      (by decide)
  rw [COrdRing.lt_iff_sub_pos (a := ofIntR 2 * (d - ofIntR 1) * cc * (ofIntR 1 + cc)),
      COrdRing.lt_iff_sub_pos (b := ofIntR 1), heq]

theorem star_poly_lt_one_implies_den_pos (d cc : α) (hd : ofIntR 1 ≤ d) (hc : COrdRing.zero ≤ cc)
    (h : ofIntR 2 * (ofIntR 2 * d - ofIntR 3) * cc + ofIntR 4 * (d - ofIntR 1) * cc * cc < ofIntR 1) :
    COrdRing.zero < ofIntR 1 - ofIntR 2 * (d - ofIntR 2) * cc - ofIntR 2 * (d - ofIntR 1) * cc * cc := by
  have h1 := (COrdRing.lt_iff_sub_pos).mp h
  have h0 : COrdRing.zero ≤ d - ofIntR 1 := (COrdRing.le_iff_sub_nonneg).mp hd
  have h2nn : COrdRing.zero ≤ (ofIntR 2 : α) := r_two_nn
  have heq : ofIntR 1 - ofIntR 2 * (d - ofIntR 2) * cc - ofIntR 2 * (d - ofIntR 1) * cc * cc =
      (ofIntR 1 - (ofIntR 2 * (ofIntR 2 * d - ofIntR 3) * cc + ofIntR 4 * (d - ofIntR 1) * cc * cc)) +
        ofIntR 2 * ((d - ofIntR 1) * cc * (ofIntR 1 + cc)) := by
    exact poly_eq_of_norm [d, cc]
      (e1 := PExpr.sub (PExpr.sub (c 1) (PExpr.mul (PExpr.mul (c 2) (PExpr.sub p0 (c 2))) p1))
                       (PExpr.mul (PExpr.mul (PExpr.mul (c 2) (PExpr.sub p0 (c 1))) p1) p1))
      (e2 := PExpr.add (PExpr.sub (c 1) (PExpr.add (PExpr.mul (PExpr.mul (c 2) (PExpr.sub (PExpr.mul (c 2) p0) (c 3))) p1)
                                                   (PExpr.mul (PExpr.mul (PExpr.mul (c 4) (PExpr.sub p0 (c 1))) p1) p1)))
                       (PExpr.mul (c 2) (PExpr.mul (PExpr.mul (PExpr.sub p0 (c 1)) p1) (PExpr.add (c 1) p1))))
      (by decide)
  rw [heq]
  exact COrdRing.add_pos_of_pos_of_nonneg h1
    (mul_nn h2nn (mul_nn (mul_nn h0 hc) (COrdRing.add_nonneg r_one_nn hc)))

theorem star_poly_mono (d a b : α) (hd : ofIntR 2 ≤ d) (ha : COrdRing.zero ≤ a) (hab : a ≤ b)
    (hb : ofIntR 2 * (ofIntR 2 * d - ofIntR 3) * b + ofIntR 4 * (d - ofIntR 1) * b * b < ofIntR 1) :
    ofIntR 2 * (ofIntR 2 * d - ofIntR 3) * a + ofIntR 4 * (d - ofIntR 1) * a * a < ofIntR 1 := by
  have he : COrdRing.zero ≤ b - a := (COrdRing.le_iff_sub_nonneg).mp hab
  have hs : COrdRing.zero ≤ b + a := COrdRing.add_nonneg (by
    rw [show b = (b - a) + a from poly_eq_of_norm [a, b] (e1 := p1) (e2 := PExpr.add (PExpr.sub p1 p0) p0) (by decide)]
    exact COrdRing.add_nonneg he ha) ha
  have hd2 : COrdRing.zero ≤ d - ofIntR 2 := (COrdRing.le_iff_sub_nonneg).mp hd
  have h1nn : COrdRing.zero ≤ (ofIntR 1 : α) := r_one_nn
  have h2nn : COrdRing.zero ≤ (ofIntR 2 : α) := r_two_nn
  have h4nn : COrdRing.zero ≤ (ofIntR 4 : α) := by
    rw [show (ofIntR 4 : α) = ofIntR 2 + ofIntR 2 from (ofIntR_add 2 2)]
    exact COrdRing.add_nonneg r_two_nn r_two_nn
  have d1 : COrdRing.zero ≤ d - ofIntR 1 := by
    rw [show d - ofIntR 1 = (d - ofIntR 2) + ofIntR 1 from
      poly_eq_of_norm [d] (e1 := PExpr.sub p0 (c 1)) (e2 := PExpr.add (PExpr.sub p0 (c 2)) (c 1)) (by decide)]
    exact COrdRing.add_nonneg hd2 h1nn
  have d3 : COrdRing.zero ≤ ofIntR 2 * d - ofIntR 3 := by
    rw [show ofIntR 2 * d - ofIntR 3 = ofIntR 2 * (d - ofIntR 2) + ofIntR 1 from
      poly_eq_of_norm [d] (e1 := PExpr.sub (PExpr.mul (c 2) p0) (c 3))
        (e2 := PExpr.add (PExpr.mul (c 2) (PExpr.sub p0 (c 2))) (c 1)) (by decide)]
    exact COrdRing.add_nonneg (mul_nn h2nn hd2) h1nn
  have heq : ofIntR 1 - (ofIntR 2 * (ofIntR 2 * d - ofIntR 3) * a + ofIntR 4 * (d - ofIntR 1) * a * a) =
      (ofIntR 1 - (ofIntR 2 * (ofIntR 2 * d - ofIntR 3) * b + ofIntR 4 * (d - ofIntR 1) * b * b)) +
        (ofIntR 2 * (ofIntR 2 * d - ofIntR 3) * (b - a) + ofIntR 4 * (d - ofIntR 1) * ((b - a) * (b + a))) := by
    exact poly_eq_of_norm [d, a, b]
      (e1 := PExpr.sub (c 1) (PExpr.add (PExpr.mul (PExpr.mul (c 2) (PExpr.sub (PExpr.mul (c 2) p0) (c 3))) p1)
                                        (PExpr.mul (PExpr.mul (PExpr.mul (c 4) (PExpr.sub p0 (c 1))) p1) p1)))
      (e2 := PExpr.add (PExpr.sub (c 1) (PExpr.add (PExpr.mul (PExpr.mul (c 2) (PExpr.sub (PExpr.mul (c 2) p0) (c 3))) p2)
                                                   (PExpr.mul (PExpr.mul (PExpr.mul (c 4) (PExpr.sub p0 (c 1))) p2) p2)))
                       (PExpr.add (PExpr.mul (PExpr.mul (c 2) (PExpr.sub (PExpr.mul (c 2) p0) (c 3))) (PExpr.sub p2 p1))
                                  (PExpr.mul (PExpr.mul (c 4) (PExpr.sub p0 (c 1))) (PExpr.mul (PExpr.sub p2 p1) (PExpr.add p2 p1)))))
      (by decide)
  exact lt_of_sub_eq_pos heq
    (COrdRing.add_pos_of_pos_of_nonneg ((COrdRing.lt_iff_sub_pos).mp hb)
      (COrdRing.add_nonneg (mul_nn (mul_nn h2nn d3) he) (mul_nn (mul_nn h4nn d1) (mul_nn he hs))))

end OrderedRing

/-! ## 4. Integer-parameter facts -/

theorem su_lam_mono (k N M : Nat) (hNM : N ≤ M) :
    (N * N - k) * (M * M) ≤ (M * M - k) * (N * N) := by
  have hsq : N * N ≤ M * M := Nat.mul_le_mul hNM hNM
  cases Nat.lt_or_ge (N * N) k with
  | inr h1 =>
    have hL : (N * N - k) * (M * M) = N * N * (M * M) - k * (M * M) := Nat.sub_mul _ _ _
    have hR : (M * M - k) * (N * N) = M * M * (N * N) - k * (N * N) := Nat.sub_mul _ _ _
    rw [hL, hR, Nat.mul_comm (M * M) (N * N)]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k hsq) _
  | inl h1 =>
    have hz : N * N - k = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt h1)
    rw [hz, Nat.zero_mul]
    exact Nat.zero_le _

theorem su_gstar_sq_lt_4 (N : Nat) (hN : 3 ≤ N) :
    4 * (N * N - 3 * N + 3) < 4 * (N * N) := by
  have h2 : 3 * N ≤ N * N := Nat.mul_le_mul_right N hN
  have h3 : 3 < 3 * N :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (by decide : 1 < 3) hN) (by decide : 0 < 3)
  have h4 : N * N - 3 * N + 3 < N * N := by
    calc N * N - 3 * N + 3 < N * N - 3 * N + 3 * N := Nat.add_lt_add_left h3 _
      _ = N * N := Nat.sub_add_cancel h2
  exact Nat.mul_lt_mul_of_pos_left h4 (by decide : 0 < 4)

theorem su_deg_casimir_diag (k N : Nat) (hk : 1 ≤ k) :
    k * (N * N - 1) - k * (k - 1) = k * (N * N - k) := by
  rw [← Nat.mul_sub_left_distrib]
  congr 1
  have h1 : N * N - 1 - (k - 1) = N * N - (1 + (k - 1)) := Nat.sub_sub (N * N) 1 (k - 1)
  rw [h1, Nat.add_sub_of_le hk]

/-! ## 5. Exact constructive rational certificates (`CQ`, 0 `Classical.choice`) -/

/-- `c0 = 0.090230210`, a rational point just below `c_*(4) = (sqrt 37 - 5)/12`. -/
def c0 : CQ := ⟨90230210, 1000000000, by decide⟩

theorem c0_pos : CQ.lt CQ.zero c0 := by unfold CQ.lt CQ.zero c0 CQ.ofInt; decide

theorem c0_star_poly :
    10 * 90230210 * 1000000000 + 12 * 90230210 * 90230210 < (1000000000000000000 : Int) := by
  decide

theorem c0_plus_ulp_star_poly_exceeds :
    (1000000000000000000 : Int) <
      10 * 90230211 * 1000000000 + 12 * 90230211 * 90230211 := by
  decide

/-- For every rational `0 ≤ c ≤ c0`: the `d = 4` denominator is positive and `lambda_4(c) < 1`. -/
theorem star4_contracts_below_c0 (num : Int) (den : Nat) (hden : 0 < den)
    (hc : (0 : Int) ≤ num) (hle : num * 1000000000 ≤ 90230210 * (den : Int)) :
    (0 : Int) < (den : Int) * den - 4 * num * den - 6 * num * num ∧
    6 * num * (den + num) < (den : Int) * den - 4 * num * den - 6 * num * num := by
  have hS : 10 * num * den + 12 * num * num < (den : Int) * den := by
    have hD : (0 : Int) < den := Int.ofNat_lt.mpr hden
    have hD2 : (0 : Int) < (den : Int) * den := Int.mul_pos hD hD
    have h1 : (10 * num * den + 12 * num * num) * (1000000000 * 1000000000) <
              ((den : Int) * den) * (1000000000 * 1000000000) := by
      have ha : num * 1000000000 ≤ 90230210 * (den : Int) := hle
      have hterm1 : 10 * (num * 1000000000) * (1000000000 * den) ≤ 10 * (90230210 * den) * (1000000000 * den) :=
        Int.mul_le_mul_of_nonneg_right
          (Int.mul_le_mul_of_nonneg_left ha (by decide : (0 : Int) ≤ 10))
          (Int.mul_nonneg (by decide : (0 : Int) ≤ 1000000000) (Int.le_of_lt hD))
      have hsq : (num * 1000000000) * (num * 1000000000) ≤ (90230210 * den) * (90230210 * den) :=
        Int.mul_le_mul ha ha (Int.mul_nonneg hc (by decide : (0 : Int) ≤ 1000000000))
          (Int.mul_nonneg (by decide : (0 : Int) ≤ 90230210) (Int.le_of_lt hD))
      have hterm2 : 12 * ((num * 1000000000) * (num * 1000000000)) ≤ 12 * ((90230210 * den) * (90230210 * den)) :=
        Int.mul_le_mul_of_nonneg_left hsq (by decide : (0 : Int) ≤ 12)
      have hsum := Int.add_le_add hterm1 hterm2
      have hstrict : (10 * 90230210 * 1000000000 + 12 * 90230210 * 90230210) * ((den : Int) * den) <
                   (1000000000000000000 : Int) * ((den : Int) * den) :=
        Int.mul_lt_mul_of_pos_right c0_star_poly hD2
      have eL : (10 * num * den + 12 * num * num) * (1000000000 * 1000000000) =
          10 * (num * 1000000000) * (1000000000 * den) + 12 * ((num * 1000000000) * (num * 1000000000)) := by
        simp only [Int.add_mul, Int.mul_assoc]; ac_rfl
      have eM : 10 * (90230210 * den) * (1000000000 * den) + 12 * ((90230210 * den) * (90230210 * den)) =
          (10 * 90230210 * 1000000000 + 12 * 90230210 * 90230210) * ((den : Int) * den) := by
        simp only [Int.add_mul, Int.mul_assoc]; ac_rfl
      rw [eL]
      rw [eM] at hsum
      rw [Int.mul_comm ((den : Int) * den)]
      exact Int.lt_of_le_of_lt hsum hstrict
    exact Int.lt_of_mul_lt_mul_right h1 (by decide : (0 : Int) ≤ 1000000000 * 1000000000)
  have h10 : ∀ x : Int, 4 * x + 6 * x = 10 * x := fun x => by
    rw [← Int.add_mul]; rfl
  have h12 : ∀ x : Int, 6 * x + 6 * x = 12 * x := fun x => by
    rw [← Int.add_mul]; rfl
  have hpos : (0 : Int) < (den : Int) * den - (10 * num * den + 12 * num * num) := Int.sub_pos_of_lt hS
  have hlin : (den : Int) * den - 4 * num * den - 6 * num * num - 6 * num * (den + num) =
      (den : Int) * den - (10 * num * den + 12 * num * num) := by
    have h46 : 4 * (num * (den : Int)) + 6 * (num * (den : Int)) = 10 * (num * (den : Int)) := h10 _
    have h66 : 6 * (num * num) + 6 * (num * num) = 12 * (num * num) := h12 _
    rw [Int.mul_add (6 * num) (den : Int) num]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.mul_assoc]
    rw [show (den : Int) * den + -(4 * (num * den)) + -(6 * (num * num)) + (-(6 * (num * den)) + -(6 * (num * num))) =
          (den : Int) * den + (-(4 * (num * den) + 6 * (num * den)) + -(6 * (num * num) + 6 * (num * num))) by
          simp only [Int.neg_add]; ac_rfl,
        h46, h66]
  constructor
  · have hnn : (0 : Int) ≤ 6 * num * (den + num) :=
      Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) hc)
        (Int.add_nonneg (Int.natCast_nonneg den) hc)
    have hge : (den : Int) * den - 4 * num * den - 6 * num * num =
        ((den : Int) * den - (10 * num * den + 12 * num * num)) + 6 * num * (den + num) := by
      rw [← hlin]; exact (Int.sub_add_cancel _ _).symm
    rw [hge]
    exact Int.lt_of_lt_of_le hpos (Int.le_add_of_nonneg_right hnn)
  · exact Int.lt_of_sub_pos (by rwa [hlin])

/-- Non-vacuity of `star_den_pos_implies_D_pos` at `d = 4`, `c = c0`. -/
theorem star_D_pos_at_c0 :
    (0 : Int) < (1000000000 : Int) * 1000000000 - 2 * 90230210 * 1000000000 - 4 * 90230210 * 90230210 := by
  decide

/-- The printed upper bounds `10^6 * c_ub`, one per table row (synchronised with the JSON). -/
def cubTable : List Nat := [
  90227, 90230, 90229, 90227, 90229, 90229, 90227, 90228, 90229, 90227,
  90227, 90229, 90230, 90229, 90229, 90227, 90229, 90227, 90227, 90225,
  90226, 90229, 90227, 90225, 90224, 90228, 90225, 90223, 90228, 90225,
  90225, 90220, 90226, 90223, 90228, 90225, 90224]

/-- Numeral check only: each printed `c_ub` is below `c0`. -/
theorem cubTable_below_c0 : ∀ n ∈ cubTable, 1000 * n ≤ 90230210 := by decide

end SDCTCov55
