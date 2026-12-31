/-
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE:
  https://airr.science/papers/ARR-2026-54ZMBKMA0N9EABRN/
  Paper: Direct Lipschitz-Covariance Resolvent Closure for Compact-Group Lattice Yang-Mills Mass Gaps
  Source: papers/2026/12/54/ARR-2026-54ZMBKMA0N9EABRN/src/lean/LipCov56.lean (2026-12-26)
  Constructive pure-Init Lean 4.36.0 port (TEP-BUILDER v2 Sprint 14): replaces Lean.Grind,
  omega, and Classical.choice-dependent Init.Data.Rat with an explicit constructive linearly
  ordered commutative ring (COrdRing, satisfied by Z, Q, R) + verified constructive multivariate
  polynomial normalizer over Int + exact integer-scaled rational certificates (0 sorry, 0 warnings,
  0 Classical.choice, 0 Lean.ofReduceBool).
  Scope: algebraic steps only. No measure, Lie group, Laplacian or Gibbs statement is formalized.
-/
import Init

namespace LipCov56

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
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c
  lt_irrefl : ∀ a : α, ¬ (a < a)
  lt_of_le_of_lt : ∀ {a b c : α}, a ≤ b → b < c → a < c
  lt_of_lt_of_le : ∀ {a b c : α}, a < b → b ≤ c → a < c
  le_or_lt : ∀ a b : α, a ≤ b ∨ b < a
  nonneg_of_mul_nonneg_left : ∀ {a b : α}, zero < b → zero ≤ a * b → zero ≤ a
  pos_of_mul_pos_left : ∀ {a b : α}, zero < b → zero < a * b → zero < a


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


/-! ## 4. The maximum-ratio principle, arbitrary size `n` -/

/-- `sumTo f n = f 0 + ... + f (n-1)`. -/
def sumTo (f : Nat → α) : Nat → α
  | 0 => COrdRing.zero
  | n + 1 => sumTo f n + f n

theorem sum_ratio_le (n : Nat) (b L X : Nat → α) (Li Xi : α)
    (hb : ∀ j, j < n → COrdRing.zero ≤ b j)
    (h : ∀ j, j < n → L j * Xi ≤ Li * X j) :
    sumTo (fun j => b j * L j) n * Xi ≤ Li * sumTo (fun j => b j * X j) n := by
  induction n with
  | zero =>
    simp only [sumTo, r_zero_mul, COrdRing.mul_zero]
    exact COrdRing.le_refl _
  | succ k ih =>
    have h1 := ih (fun j hj => hb j (Nat.lt_succ_of_lt hj)) (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 : COrdRing.zero ≤ Li * X k - L k * Xi := (COrdRing.le_iff_sub_nonneg).mp (h k (Nat.lt_succ_self k))
    have h3 := mul_nn (hb k (Nat.lt_succ_self k)) h2
    have hd : Li * sumTo (fun j => b j * X j) (k + 1) - sumTo (fun j => b j * L j) (k + 1) * Xi =
        (Li * sumTo (fun j => b j * X j) k - sumTo (fun j => b j * L j) k * Xi) +
          b k * (Li * X k - L k * Xi) := by
      simp only [sumTo]
      exact poly_eq_of_norm [Li, Xi, sumTo (fun j => b j * X j) k, sumTo (fun j => b j * L j) k, b k, L k, X k]
        (e1 := PExpr.sub (PExpr.mul p0 (PExpr.add p2 (PExpr.mul p4 p6)))
                         (PExpr.mul (PExpr.add p3 (PExpr.mul p4 p5)) p1))
        (e2 := PExpr.add (PExpr.sub (PExpr.mul p0 p2) (PExpr.mul p3 p1))
                         (PExpr.mul p4 (PExpr.sub (PExpr.mul p0 p6) (PExpr.mul p5 p1))))
        (by decide)
    exact le_of_sub_eq_nonneg hd (COrdRing.add_nonneg ((COrdRing.le_iff_sub_nonneg).mp h1) h3)

theorem ratio_trans {a b cv Xa Xb Xc : α}
    (hXa : COrdRing.zero < Xa) (hXb : COrdRing.zero < Xb) (hXc : COrdRing.zero < Xc)
    (h1 : a * Xb ≤ b * Xa) (h2 : b * Xc ≤ cv * Xb) : a * Xc ≤ cv * Xa := by
  have _ := hXa
  have hp1 := mul_nn ((COrdRing.le_iff_sub_nonneg).mp h1) (COrdRing.le_of_lt hXc)
  have hp2 := mul_nn ((COrdRing.le_iff_sub_nonneg).mp h2) (COrdRing.le_of_lt hXa)
  have heq : (cv * Xa - a * Xc) * Xb =
      (b * Xa - a * Xb) * Xc + (cv * Xb - b * Xc) * Xa := by
    exact poly_eq_of_norm [a, b, cv, Xa, Xb, Xc]
      (e1 := PExpr.mul (PExpr.sub (PExpr.mul p2 p3) (PExpr.mul p0 p5)) p4)
      (e2 := PExpr.add (PExpr.mul (PExpr.sub (PExpr.mul p1 p3) (PExpr.mul p0 p4)) p5)
                       (PExpr.mul (PExpr.sub (PExpr.mul p2 p4) (PExpr.mul p1 p5)) p3))
      (by decide)
  have hnn : COrdRing.zero ≤ (cv * Xa - a * Xc) * Xb := by
    rw [heq]; exact COrdRing.add_nonneg hp1 hp2
  exact (COrdRing.le_iff_sub_nonneg).mpr (COrdRing.nonneg_of_mul_nonneg_left hXb hnn)

theorem exists_max_ratio (n : Nat) (L X : Nat → α) (hX : ∀ i, i < n + 1 → COrdRing.zero < X i) :
    ∃ i, i < n + 1 ∧ ∀ j, j < n + 1 → L j * X i ≤ L i * X j := by
  induction n with
  | zero =>
    refine ⟨0, Nat.zero_lt_one, fun j hj => ?_⟩
    have : j = 0 := Nat.lt_one_iff.mp hj
    subst this
    exact COrdRing.le_refl _
  | succ k ih =>
    obtain ⟨i, hi, hmax⟩ := ih (fun j hj => hX j (Nat.lt_succ_of_lt hj))
    cases COrdRing.le_or_lt (L (k + 1) * X i) (L i * X (k + 1)) with
    | inl hc =>
      refine ⟨i, Nat.lt_succ_of_lt hi, fun j hj => ?_⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hj' => exact hmax j hj'
      | inr hje => subst hje; exact hc
    | inr hlt =>
      have hc' : L i * X (k + 1) ≤ L (k + 1) * X i := COrdRing.le_of_lt hlt
      refine ⟨k + 1, Nat.lt_succ_self (k + 1), fun j hj => ?_⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hj' =>
        exact ratio_trans (hX j (Nat.lt_succ_of_lt hj')) (hX i (Nat.lt_succ_of_lt hi))
          (hX (k + 1) (Nat.lt_succ_self (k + 1))) (hmax j hj') hc'
      | inr hje => subst hje; exact COrdRing.le_refl _

/-- Maximum-ratio principle: a strict positive super-solution `X` dominates every solution
`L` of the system of inequalities. No sign or invertibility condition on `D` is needed. -/
theorem max_ratio (n : Nat) (D r L X : Nat → α) (B : Nat → Nat → α)
    (hB : ∀ i j, i < n → j < n → COrdRing.zero ≤ B i j)
    (hr : ∀ i, i < n → COrdRing.zero ≤ r i)
    (hX : ∀ i, i < n → COrdRing.zero < X i)
    (hsub : ∀ i, i < n → D i * L i ≤ sumTo (fun j => B i j * L j) n + r i)
    (hsup : ∀ i, i < n → sumTo (fun j => B i j * X j) n + r i < D i * X i) :
    ∀ i, i < n → L i < X i := by
  intro i0 hi0
  match n, hi0 with
  | m + 1, hi0 =>
  obtain ⟨i, hi, hmax⟩ := exists_max_ratio m L X hX
  have hXi := hX i hi
  have key : L i < X i := by
    cases COrdRing.le_or_lt (X i) (L i) with
    | inr hlt => exact hlt
    | inl hle =>
      exfalso
      have hs := sum_ratio_le (m + 1) (B i) L X (L i) (X i) (fun j hj => hB i j hi hj) hmax
      have hLi : COrdRing.zero < L i := COrdRing.lt_of_lt_of_le hXi hle
      have a1 := mul_nn ((COrdRing.le_iff_sub_nonneg).mp (hsub i hi)) (COrdRing.le_of_lt hXi)
      have a2 := mul_ps ((COrdRing.lt_iff_sub_pos).mp (hsup i hi)) hLi
      have a3 := mul_nn (hr i hi) ((COrdRing.le_iff_sub_nonneg).mp hle)
      have a4 := (COrdRing.le_iff_sub_nonneg).mp hs
      have hsum : COrdRing.zero <
          (sumTo (fun j => B i j * L j) (m + 1) + r i - D i * L i) * X i +
          ((D i * X i - (sumTo (fun j => B i j * X j) (m + 1) + r i)) * L i +
          (r i * (L i - X i) +
           (L i * sumTo (fun j => B i j * X j) (m + 1) - sumTo (fun j => B i j * L j) (m + 1) * X i))) :=
        by
          rw [COrdRing.add_comm]
          exact COrdRing.add_pos_of_pos_of_nonneg
            (COrdRing.add_pos_of_pos_of_nonneg a2 (COrdRing.add_nonneg a3 a4)) a1
      have hzero :
          (sumTo (fun j => B i j * L j) (m + 1) + r i - D i * L i) * X i +
          ((D i * X i - (sumTo (fun j => B i j * X j) (m + 1) + r i)) * L i +
          (r i * (L i - X i) +
           (L i * sumTo (fun j => B i j * X j) (m + 1) - sumTo (fun j => B i j * L j) (m + 1) * X i))) =
          COrdRing.zero := by
        exact poly_eq_of_norm [D i, r i, L i, X i, sumTo (fun j => B i j * L j) (m + 1), sumTo (fun j => B i j * X j) (m + 1)]
          (e1 := PExpr.add (PExpr.mul (PExpr.sub (PExpr.add p4 p1) (PExpr.mul p0 p2)) p3)
                           (PExpr.add (PExpr.mul (PExpr.sub (PExpr.mul p0 p3) (PExpr.add p5 p1)) p2)
                                      (PExpr.add (PExpr.mul p1 (PExpr.sub p2 p3))
                                                 (PExpr.sub (PExpr.mul p2 p5) (PExpr.mul p4 p3)))))
          (e2 := c 0)
          (by decide)
      exact COrdRing.lt_irrefl COrdRing.zero (by rwa [hzero] at hsum)
  have h0 := hmax i0 hi0
  have hX0 := hX i0 hi0
  cases COrdRing.le_or_lt (X i0) (L i0) with
  | inr hlt => exact hlt
  | inl hle =>
    exfalso
    have b1 := mul_nn ((COrdRing.le_iff_sub_nonneg).mp hle) (COrdRing.le_of_lt hXi)
    have b2 := mul_ps ((COrdRing.lt_iff_sub_pos).mp key) hX0
    have b3 := (COrdRing.le_iff_sub_nonneg).mp h0
    have hpos : COrdRing.zero <
        (L i0 - X i0) * X i + ((X i - L i) * X i0 + (L i * X i0 - L i0 * X i)) := by
      have := COrdRing.add_pos_of_pos_of_nonneg b2 b3
      rw [COrdRing.add_comm]
      exact COrdRing.add_pos_of_pos_of_nonneg this b1
    have hzero : (L i0 - X i0) * X i + ((X i - L i) * X i0 + (L i * X i0 - L i0 * X i)) = COrdRing.zero := by
      exact poly_eq_of_norm [L i0, X i0, L i, X i]
        (e1 := PExpr.add (PExpr.mul (PExpr.sub p0 p1) p3)
                         (PExpr.add (PExpr.mul (PExpr.sub p3 p2) p1)
                                    (PExpr.sub (PExpr.mul p2 p1) (PExpr.mul p0 p3))))
        (e2 := c 0)
        (by decide)
    exact COrdRing.lt_irrefl COrdRing.zero (by rwa [hzero] at hpos)

/-- A point where a quadratic with `A > 0`, `C >= 0` is strictly positive exceeds every
nonnegative `y` with `A y^2 <= B y + C`. Used to certify the `y` entry without square roots. -/
theorem quad_exceeds (A B C X y : α) (hA : COrdRing.zero < A) (hC : COrdRing.zero ≤ C)
    (hX : COrdRing.zero < X)
    (hy : A * y * y ≤ B * y + C) (hs : B * X + C < A * X * X) : y < X := by
  cases COrdRing.le_or_lt X y with
  | inr hlt => exact hlt
  | inl hle =>
    exfalso
    have hsub : COrdRing.zero ≤ y - X := (COrdRing.le_iff_sub_nonneg).mp hle
    have hy0 : COrdRing.zero < y := COrdRing.lt_of_lt_of_le hX hle
    have hp1 := mul_nn ((COrdRing.le_iff_sub_nonneg).mp hy) (COrdRing.le_of_lt hX)
    have hp2 := mul_ps ((COrdRing.lt_iff_sub_pos).mp hs) hy0
    have hp3 := mul_nn (mul_nn (COrdRing.le_of_lt (mul_ps hA hX)) (COrdRing.le_of_lt hy0)) hsub
    have hp4 := mul_nn hC hsub
    have hpos : COrdRing.zero <
        (B * y + C - A * y * y) * X +
        ((A * X * X - (B * X + C)) * y + (A * X * y * (y - X) + C * (y - X))) := by
      have t1 := COrdRing.add_pos_of_pos_of_nonneg hp2 (COrdRing.add_nonneg hp3 hp4)
      rw [COrdRing.add_comm]
      exact COrdRing.add_pos_of_pos_of_nonneg t1 hp1
    have hzero :
        (B * y + C - A * y * y) * X +
        ((A * X * X - (B * X + C)) * y + (A * X * y * (y - X) + C * (y - X))) =
        COrdRing.zero := by
      exact poly_eq_of_norm [A, B, C, X, y]
        (e1 := PExpr.add (PExpr.mul (PExpr.sub (PExpr.add (PExpr.mul p1 p4) p2) (PExpr.mul (PExpr.mul p0 p4) p4)) p3)
                         (PExpr.add (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.mul p0 p3) p3) (PExpr.add (PExpr.mul p1 p3) p2)) p4)
                                    (PExpr.add (PExpr.mul (PExpr.mul (PExpr.mul p0 p3) p4) (PExpr.sub p4 p3))
                                               (PExpr.mul p2 (PExpr.sub p4 p3)))))
        (e2 := c 0)
        (by decide)
    exact COrdRing.lt_irrefl COrdRing.zero (by rwa [hzero] at hpos)

end OrderedRing

/-! ## 5. Exact rational certificate at `c0 = 0.090230210` (0 `Classical.choice`) -/

theorem c0_star_poly :
    10 * 90230210 * 1000000000 + 12 * 90230210 * 90230210 < (1000000000000000000 : Int) := by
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
  have h10 : ∀ x : Int, 4 * x + 6 * x = 10 * x := fun x => by rw [← Int.add_mul]; rfl
  have h12 : ∀ x : Int, 6 * x + 6 * x = 12 * x := fun x => by rw [← Int.add_mul]; rfl
  have hpos : (0 : Int) < (den : Int) * den - (10 * num * den + 12 * num * num) := Int.sub_pos_of_lt hS
  have hlin : (den : Int) * den - 4 * num * den - 6 * num * num - 6 * num * (den + num) =
      (den : Int) * den - (10 * num * den + 12 * num * num) := by
    have h46 := h10 (num * (den : Int))
    have h66 := h12 (num * num)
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

end LipCov56
