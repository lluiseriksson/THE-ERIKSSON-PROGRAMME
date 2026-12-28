/-
  BgwRigidity.lean -- Pure-Init Constructive Lean 4.36.0 Formalization for Cycle #49
  (Brezin-Gross-Witten Bakry-Emery Curvature, N<=3 vs N>=4 SU(N) CP-Breaking Dichotomy,
   Dashen Theta-Vacuum Morse Theory, Goldstone Plateau, and O(N)<->Sp(n) Jack Duality).

  Pure Init certificates over Int, Nat and lists. The 42 statements selected
  in AuditAxioms.lean use at most propext and Quot.sound. The geometric,
  trigonometric and analytic arguments are in the manuscript.
-/

namespace ZRing

structure ZVal where
  pos : Nat
  neg : Nat
  deriving DecidableEq

def zToInt (z : ZVal) : Int := (z.pos : Int) - (z.neg : Int)

def natLe : Nat -> Nat -> Bool
  | 0, _ => true
  | x + 1, y => match y with
    | 0 => false
    | y + 1 => natLe x y

theorem natLe_true_le : ∀ {x y : Nat}, natLe x y = true -> x <= y
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => by cases h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (natLe_true_le h)

theorem natLe_false_le : ∀ {x y : Nat}, natLe x y = false -> y <= x
  | 0, _, h => by cases h
  | _ + 1, 0, _ => Nat.zero_le _
  | _ + 1, _ + 1, h => Nat.succ_le_succ (natLe_false_le h)

def zNorm (p n : Nat) : ZVal :=
  match natLe n p with
  | true => ⟨p - n, 0⟩
  | false => ⟨0, n - p⟩

def zAdd (a b : ZVal) : ZVal := zNorm (a.pos + b.pos) (a.neg + b.neg)
def zMul (a b : ZVal) : ZVal := zNorm (a.pos * b.pos + a.neg * b.neg) (a.pos * b.neg + a.neg * b.pos)
def zIsZero (a : ZVal) : Bool :=
  match a.pos, a.neg with
  | 0, 0 => true
  | _, _ => false

theorem zToInt_zNorm (p n : Nat) : zToInt (zNorm p n) = (p : Int) - (n : Int) := by
  unfold zNorm zToInt
  cases h : natLe n p with
  | true =>
    have hle : n <= p := natLe_true_le h
    dsimp only
    have hcast : ((p - n : Nat) : Int) + (n : Int) = (p : Int) := by
      rw [← Int.natCast_add, Nat.sub_add_cancel hle]
    rw [Int.natCast_zero, Int.sub_zero, ← hcast, Int.add_sub_cancel]
  | false =>
    have hle : p <= n := natLe_false_le h
    dsimp only
    have hcast : ((n - p : Nat) : Int) + (p : Int) = (n : Int) := by
      rw [← Int.natCast_add, Nat.sub_add_cancel hle]
    rw [Int.natCast_zero, Int.zero_sub, ← hcast, Int.sub_eq_add_neg, Int.neg_add,
        Int.add_comm (-((n - p : Nat) : Int)) (-(p : Int)), ← Int.add_assoc, Int.add_right_neg, Int.zero_add]

theorem zToInt_zAdd (a b : ZVal) : zToInt (zAdd a b) = zToInt a + zToInt b := by
  unfold zAdd
  rw [zToInt_zNorm]
  unfold zToInt
  rw [Int.natCast_add, Int.natCast_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
  ac_rfl

theorem zToInt_zMul (a b : ZVal) : zToInt (zMul a b) = zToInt a * zToInt b := by
  unfold zMul
  rw [zToInt_zNorm]
  unfold zToInt
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, Int.neg_add, Int.neg_neg]
  ac_rfl

theorem zToInt_of_zIsZero_true {a : ZVal} (h : zIsZero a = true) : zToInt a = 0 := by
  cases a with | mk p n =>
  cases p with
  | zero => cases n with | zero => rfl | succ _ => cases h
  | succ _ => cases h

def natCmp : Nat -> Nat -> Ordering
  | 0, y => match y with | 0 => .eq | _ + 1 => .lt
  | x + 1, y => match y with | 0 => .gt | y + 1 => natCmp x y

theorem natCmp_eq : ∀ {x y : Nat}, natCmp x y = .eq -> x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natCmp_eq h)

def insertVar (x : Nat) : List Nat -> List Nat
  | [] => [x]
  | y :: ys =>
    match natLe x y with
    | true => x :: y :: ys
    | false => y :: insertVar x ys

def mergeMon : List Nat -> List Nat -> List Nat
  | [], ys => ys
  | x :: xs, ys => insertVar x (mergeMon xs ys)

def cmpMon : List Nat -> List Nat -> Ordering
  | [], ys => match ys with | [] => .eq | _ :: _ => .lt
  | x :: xs, ys => match ys with
    | [] => .gt
    | y :: ys =>
      match natCmp x y with
      | .eq => cmpMon xs ys
      | o => o

theorem cmpMon_eq : ∀ {m1 m2 : List Nat}, cmpMon m1 m2 = .eq -> m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    unfold cmpMon at h
    dsimp only at h
    cases hc : natCmp x y with
    | eq => rw [hc] at h; rw [natCmp_eq hc, cmpMon_eq h]
    | lt => rw [hc] at h; cases h
    | gt => rw [hc] at h; cases h

def evalMon (env : Nat -> Int) : List Nat -> Int
  | [] => 1
  | i :: is => env i * evalMon env is

theorem evalMon_insertVar (env : Nat -> Int) (x : Nat) :
    ∀ ys, evalMon env (insertVar x ys) = env x * evalMon env ys
  | [] => by simp [insertVar, evalMon]
  | y :: ys => by
    unfold insertVar
    cases natLe x y with
    | true => rfl
    | false => simp only [evalMon, evalMon_insertVar env x ys]; ac_rfl

theorem evalMon_merge (env : Nat -> Int) : ∀ xs ys, evalMon env (mergeMon xs ys) = evalMon env xs * evalMon env ys
  | [], ys => by simp [mergeMon, evalMon]
  | x :: xs, ys => by
    simp only [mergeMon, evalMon_insertVar, evalMon_merge env xs ys, evalMon]
    ac_rfl

abbrev NormPoly := List (List Nat × ZVal)

def evalNorm (env : Nat -> Int) : NormPoly -> Int
  | [] => 0
  | (m, c) :: rest => zToInt c * evalMon env m + evalNorm env rest

def insertTerm (m : List Nat) (c : ZVal) : NormPoly -> NormPoly
  | [] => match zIsZero c with | true => [] | false => [(m, c)]
  | (m2, c2) :: rest =>
    match cmpMon m m2 with
    | .lt => match zIsZero c with | true => (m2, c2) :: rest | false => (m, c) :: (m2, c2) :: rest
    | .gt => (m2, c2) :: insertTerm m c rest
    | .eq =>
      let c3 := zAdd c c2
      match zIsZero c3 with
      | true => rest
      | false => (m2, c3) :: rest

theorem evalNorm_insertTerm (env : Nat -> Int) (m : List Nat) (c : ZVal) :
    ∀ p, evalNorm env (insertTerm m c p) = zToInt c * evalMon env m + evalNorm env p
  | [] => by
    unfold insertTerm
    cases hc : zIsZero c with
    | true => simp [evalNorm, zToInt_of_zIsZero_true hc]
    | false => simp [evalNorm]
  | (m2, c2) :: rest => by
    unfold insertTerm
    cases hcmp : cmpMon m m2 with
    | lt =>
      cases hc : zIsZero c with
      | true => simp [evalNorm, zToInt_of_zIsZero_true hc]
      | false => simp [evalNorm]
    | gt =>
      simp only [evalNorm, evalNorm_insertTerm env m c rest]
      ac_rfl
    | eq =>
      have hm : m = m2 := cmpMon_eq hcmp
      subst hm
      dsimp only
      cases hc : zIsZero (zAdd c c2) with
      | true =>
        have h0 : zToInt c + zToInt c2 = 0 := by rw [← zToInt_zAdd]; exact zToInt_of_zIsZero_true hc
        simp only [evalNorm]
        rw [← Int.add_assoc, ← Int.add_mul, h0, Int.zero_mul, Int.zero_add]
      | false =>
        simp only [evalNorm, zToInt_zAdd]
        rw [← Int.add_assoc, Int.add_mul]

def addNorm : NormPoly -> NormPoly -> NormPoly
  | [], q => q
  | (m, c) :: rest, q => addNorm rest (insertTerm m c q)

theorem evalNorm_addNorm (env : Nat -> Int) :
    ∀ p q, evalNorm env (addNorm p q) = evalNorm env p + evalNorm env q
  | [], q => by simp [addNorm, evalNorm]
  | (m, c) :: rest, q => by
    simp only [addNorm, evalNorm_addNorm env rest, evalNorm_insertTerm, evalNorm]
    ac_rfl

def scaleNormAux (m : List Nat) (c : ZVal) : NormPoly -> NormPoly -> NormPoly
  | [], acc => acc
  | (m2, c2) :: rest, acc => scaleNormAux m c rest (insertTerm (mergeMon m m2) (zMul c c2) acc)

def scaleNorm (m : List Nat) (c : ZVal) (q : NormPoly) : NormPoly := scaleNormAux m c q []

theorem evalNorm_scaleNormAux (env : Nat -> Int) (m : List Nat) (c : ZVal) :
    ∀ q acc, evalNorm env (scaleNormAux m c q acc) = (zToInt c * evalMon env m) * evalNorm env q + evalNorm env acc
  | [], acc => by simp [scaleNormAux, evalNorm]
  | (m2, c2) :: rest, acc => by
    simp only [scaleNormAux, evalNorm_scaleNormAux env m c rest, evalNorm_insertTerm, evalMon_merge, zToInt_zMul, evalNorm]
    have hmul : zToInt c * zToInt c2 * (evalMon env m * evalMon env m2) = zToInt c * evalMon env m * (zToInt c2 * evalMon env m2) := by ac_rfl
    rw [hmul, Int.mul_add]
    ac_rfl

def mulNormAux (q : NormPoly) : NormPoly -> NormPoly -> NormPoly
  | [], acc => acc
  | (m, c) :: rest, acc => mulNormAux q rest (addNorm (scaleNorm m c q) acc)

def mulNorm (p q : NormPoly) : NormPoly := mulNormAux q p []

theorem evalNorm_mulNormAux (env : Nat -> Int) (q : NormPoly) :
    ∀ p acc, evalNorm env (mulNormAux q p acc) = evalNorm env p * evalNorm env q + evalNorm env acc
  | [], acc => by simp [mulNormAux, evalNorm]
  | (m, c) :: rest, acc => by
    simp only [mulNormAux, evalNorm_mulNormAux env q rest, evalNorm_addNorm, scaleNorm, evalNorm_scaleNormAux, evalNorm, Int.add_zero]
    rw [Int.add_mul]
    ac_rfl

inductive PExpr where
  | c : ZVal -> PExpr
  | v : Nat -> PExpr
  | add : PExpr -> PExpr -> PExpr
  | sub : PExpr -> PExpr -> PExpr
  | mul : PExpr -> PExpr -> PExpr

instance : Add PExpr := ⟨PExpr.add⟩
instance : Sub PExpr := ⟨PExpr.sub⟩
instance : Mul PExpr := ⟨PExpr.mul⟩

def pc (n : Nat) : PExpr := PExpr.c ⟨n, 0⟩
def pv (i : Nat) : PExpr := PExpr.v i

def eval (env : Nat -> Int) : PExpr -> Int
  | .c k => zToInt k
  | .v i => env i
  | .add a b => eval env a + eval env b
  | .sub a b => eval env a - eval env b
  | .mul a b => eval env a * eval env b

@[simp] theorem eval_add (env : Nat -> Int) (a b : PExpr) : eval env (a + b) = eval env a + eval env b := rfl
@[simp] theorem eval_sub (env : Nat -> Int) (a b : PExpr) : eval env (a - b) = eval env a - eval env b := rfl
@[simp] theorem eval_mul (env : Nat -> Int) (a b : PExpr) : eval env (a * b) = eval env a * eval env b := rfl

def norm : PExpr -> NormPoly
  | .c k => match zIsZero k with | true => [] | false => [([], k)]
  | .v i => [([i], ⟨1, 0⟩)]
  | .add a b => addNorm (norm a) (norm b)
  | .sub a b => addNorm (norm a) (scaleNorm [] ⟨0, 1⟩ (norm b))
  | .mul a b => mulNorm (norm a) (norm b)

theorem evalNorm_norm (env : Nat -> Int) : ∀ e, evalNorm env (norm e) = eval env e
  | .c k => by
    unfold norm eval
    cases hk : zIsZero k with
    | true => simp [evalNorm, zToInt_of_zIsZero_true hk]
    | false => simp [evalNorm, evalMon]
  | .v i => by simp [norm, eval, evalNorm, evalMon, zToInt]
  | .add a b => by simp [norm, eval, evalNorm_addNorm, evalNorm_norm]
  | .sub a b => by
    simp only [norm, eval, evalNorm_addNorm, scaleNorm, evalNorm_scaleNormAux, evalNorm, evalMon, evalNorm_norm, Int.add_zero, Int.mul_one, zToInt]
    rw [Int.natCast_zero, Int.natCast_one, Int.zero_sub, Int.neg_one_mul, Int.sub_eq_add_neg]
  | .mul a b => by
    simp only [norm, eval, mulNorm, evalNorm_mulNormAux, evalNorm, evalNorm_norm, Int.add_zero]

theorem eq_of_norm_eq (env : Nat -> Int) (e1 e2 : PExpr) (h : norm e1 = norm e2) :
    eval env e1 = eval env e2 := by
  rw [← evalNorm_norm env e1, ← evalNorm_norm env e2, h]

end ZRing

namespace BgwRigidity

open ZRing

private theorem sq_nonneg (a : Int) : 0 <= a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h2 : 0 <= -a := Int.neg_nonneg_of_nonpos h
    have eq : a * a = (-a) * (-a) := (Int.neg_mul_neg a a).symm
    rw [eq]
    exact Int.mul_nonneg h2 h2

-- ============================================================================
-- Section 1: Two Ricci arithmetic checks and the cleared secular equation
-- ============================================================================

theorem ricci_su2_eq_sp1 : 2 * (2 : Nat) = 2 * ((1 : Nat) + 1) := by rfl

theorem ricci_su4_eq_twice_so6 : 2 * (4 : Nat) = 2 * ((6 : Nat) - 2) := by rfl

private def pSecularLHS : PExpr :=
  let x := pv 0; let y := pv 1; let z := pv 2
  let D := pc 2 * x + y + pc 2 * z
  let a3 := z
  let a2 := z + y
  let mu := z + y + x
  let a1D := D * mu + x * (pc 2 * z + y + x)
  (D * mu - a1D) * (mu - a2) + (D * mu - a1D) * (mu + a3) + D * (mu - a2) * (mu + a3)

theorem su3_secular_parametrization (x y z : Int) :
    let D := 2 * x + y + 2 * z
    let a3 := z
    let a2 := z + y
    let mu := z + y + x
    let a1D := D * mu + x * (2 * z + y + x)
    (D * mu - a1D) * (mu - a2) + (D * mu - a1D) * (mu + a3) + D * (mu - a2) * (mu + a3) = 0 := by
  have h := eq_of_norm_eq (fun | 0 => x | 1 => y | _ => z) pSecularLHS (pc 0) (rfl : norm pSecularLHS = norm (pc 0))
  simpa [pSecularLHS, pc, pv, eval, zToInt] using h

-- ============================================================================
-- Section 2: SU(3) polynomial identities and integer inequalities (Theorem 1.2a)
-- ============================================================================

def su3TraceNum (x y z t1 t2 : Int) : Int :=
  let D := 2 * x + y + 2 * z
  let a3 := z
  let a2 := z + y
  let mu := z + y + x
  let a1D := D * mu + x * (2 * z + y + x)
  let q1 := 1 + t1 * t1
  let q2 := 1 + t2 * t2
  let c1n := 1 - t1 * t1
  let c2n := 1 - t2 * t2
  let c3n := 4 * t1 * t2 - c1n * c2n
  3 * D * mu * q1 * q2 - a1D * c1n * q2 - D * a2 * c2n * q1 - D * a3 * c3n

def su3TraceRem (x y z t1 t2 : Int) : Int :=
    9 * x * x * (t1 * t1) * (t2 * t2)
    + 9 * x * x * (t1 * t1)
    + 3 * x * x * (t2 * t2)
    + 3 * x * x
    + 15 * x * y * (t1 * t1) * (t2 * t2)
    + 11 * x * y * (t1 * t1)
    + 7 * x * y * (t2 * t2)
    + 3 * x * y
    + 22 * x * z * (t1 * t1) * (t2 * t2)
    + 10 * x * z * (t1 * t1)
    + 2 * x * z * (t2 * t2)
    + 6 * x * z
    + 5 * y * y * (t1 * t1) * (t2 * t2)
    + 3 * y * y * (t1 * t1)
    + 3 * y * y * (t2 * t2)
    + 1 * y * y
    + 16 * y * z * (t1 * t1) * (t2 * t2)
    + 6 * y * z * (t1 * t1)
    + 6 * y * z * (t2 * t2)
    + 4 * y * z
    + 12 * z * z * (t1 * t1) * (t2 * t2)
    + 4 * z * z

private def pTraceLHS : PExpr :=
  let x := pv 0; let y := pv 1; let z := pv 2; let t1 := pv 3; let t2 := pv 4
  let D := pc 2 * x + y + pc 2 * z
  let a3 := z
  let a2 := z + y
  let mu := z + y + x
  let a1D := D * mu + x * (pc 2 * z + y + x)
  let q1 := pc 1 + t1 * t1
  let q2 := pc 1 + t2 * t2
  let c1n := pc 1 - t1 * t1
  let c2n := pc 1 - t2 * t2
  let c3n := pc 4 * t1 * t2 - c1n * c2n
  pc 3 * D * mu * q1 * q2 - a1D * c1n * q2 - D * a2 * c2n * q1 - D * a3 * c3n

private def pTraceRHS : PExpr :=
  let x := pv 0; let y := pv 1; let z := pv 2; let t1 := pv 3; let t2 := pv 4
  pc 2 * z * (pc 2 * x + y + pc 2 * z) * ((t1 - t2) * (t1 - t2)) + (
    pc 9 * pv 0 * pv 0 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 9 * pv 0 * pv 0 * (pv 3 * pv 3)
    + pc 3 * pv 0 * pv 0 * (pv 4 * pv 4)
    + pc 3 * pv 0 * pv 0
    + pc 15 * pv 0 * pv 1 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 11 * pv 0 * pv 1 * (pv 3 * pv 3)
    + pc 7 * pv 0 * pv 1 * (pv 4 * pv 4)
    + pc 3 * pv 0 * pv 1
    + pc 22 * pv 0 * pv 2 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 10 * pv 0 * pv 2 * (pv 3 * pv 3)
    + pc 2 * pv 0 * pv 2 * (pv 4 * pv 4)
    + pc 6 * pv 0 * pv 2
    + pc 5 * pv 1 * pv 1 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 3 * pv 1 * pv 1 * (pv 3 * pv 3)
    + pc 3 * pv 1 * pv 1 * (pv 4 * pv 4)
    + pc 1 * pv 1 * pv 1
    + pc 16 * pv 1 * pv 2 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 6 * pv 1 * pv 2 * (pv 3 * pv 3)
    + pc 6 * pv 1 * pv 2 * (pv 4 * pv 4)
    + pc 4 * pv 1 * pv 2
    + pc 12 * pv 2 * pv 2 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 4 * pv 2 * pv 2
  )

theorem su3_trace_sos_identity (x y z t1 t2 : Int) :
    su3TraceNum x y z t1 t2 =
      2 * z * (2 * x + y + 2 * z) * ((t1 - t2) * (t1 - t2)) + su3TraceRem x y z t1 t2 := by
  have h := eq_of_norm_eq (fun | 0 => x | 1 => y | 2 => z | 3 => t1 | _ => t2)
    pTraceLHS pTraceRHS (rfl : norm pTraceLHS = norm pTraceRHS)
  simpa [su3TraceNum, su3TraceRem, pTraceLHS, pTraceRHS, pc, pv, eval, zToInt] using h

theorem su3_trace_nonneg (x y z t1 t2 : Int) (hx : 0 <= x) (hy : 0 <= y) (hz : 0 <= z) :
    0 <= su3TraceNum x y z t1 t2 := by
  rw [su3_trace_sos_identity]
  have hD : 0 <= 2 * x + y + 2 * z :=
    Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg 2) hx) hy)
      (Int.mul_nonneg (Int.natCast_nonneg 2) hz)
  have hsos : 0 <= 2 * z * (2 * x + y + 2 * z) * ((t1 - t2) * (t1 - t2)) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg 2) hz) hD) (sq_nonneg _)
  have hrem : 0 <= su3TraceRem x y z t1 t2 := by
    unfold su3TraceRem
    repeat (first | apply Int.add_nonneg | exact sq_nonneg _ | exact Int.natCast_nonneg _ | exact hx | exact hy | exact hz | apply Int.mul_nonneg)
  exact Int.add_nonneg hsos hrem

def su3SecularNum (x y z t1 t2 : Int) : Int :=
  let D := 2 * x + y + 2 * z
  let a3 := z
  let a2 := z + y
  let mu := z + y + x
  let a1D := D * mu + x * (2 * z + y + x)
  let q1 := 1 + t1 * t1
  let q2 := 1 + t2 * t2
  let c1n := 1 - t1 * t1
  let c2n := 1 - t2 * t2
  let c3n := 4 * t1 * t2 - c1n * c2n
  let T1 := D * mu * q1 - a1D * c1n
  let T2 := mu * q2 - a2 * c2n
  let T3 := mu * q1 * q2 - a3 * c3n
  T1 * T2 * q1 * q2 + T1 * T3 * q2 + D * T2 * T3 * q1

def su3SecularSOS (x y z t1 t2 : Int) : Int :=
  let C31 := 7 * (x * x) + 8 * x * y + 12 * x * z + 2 * (y * y) + 6 * y * z + 4 * (z * z)
  let C13r := 4 * x * y + 2 * (y * y) + 6 * y * z + 4 * (z * z)
  let C33 := 7 * (x * x) + 12 * x * y + 16 * x * z + 4 * (y * y) + 12 * y * z + 8 * (z * z)
  2 * x * ((x * t1 - z * t2) * (x * t1 - z * t2))
  + 2 * z * C31 * ((t1 - t1 * t1 * t2) * (t1 - t1 * t1 * t2))
  + 2 * x * ((z * t2 - x * t1 * t2 * t2) * (z * t2 - x * t1 * t2 * t2))
  + 4 * x * (z * z) * ((t2 - 2 * t1 * t2 * t2) * (t2 - 2 * t1 * t2 * t2))
  + 2 * z * C13r * ((t2 - t1 * t2 * t2) * (t2 - t1 * t2 * t2))
  + 2 * z * C33 * ((t1 * t2 - t1 * t1 * t2 * t2) * (t1 * t2 - t1 * t1 * t2 * t2))

def su3SecularRem (x y z t1 t2 : Int) : Int :=
    12 * x * x * x * ((t1 * t1) * (t1 * t1)) * ((t2 * t2) * (t2 * t2))
    + 24 * x * x * x * ((t1 * t1) * (t1 * t1)) * (t2 * t2)
    + 12 * x * x * x * ((t1 * t1) * (t1 * t1))
    + 10 * x * x * x * (t1 * t1) * ((t2 * t2) * (t2 * t2))
    + 24 * x * x * x * (t1 * t1) * (t2 * t2)
    + 10 * x * x * x * (t1 * t1)
    + 36 * x * x * y * ((t1 * t1) * (t1 * t1)) * ((t2 * t2) * (t2 * t2))
    + 58 * x * x * y * ((t1 * t1) * (t1 * t1)) * (t2 * t2)
    + 22 * x * x * y * ((t1 * t1) * (t1 * t1))
    + 38 * x * x * y * (t1 * t1) * ((t2 * t2) * (t2 * t2))
    + 60 * x * x * y * (t1 * t1) * (t2 * t2)
    + 22 * x * x * y * (t1 * t1)
    + 2 * x * x * y * ((t2 * t2) * (t2 * t2))
    + 2 * x * x * y * (t2 * t2)
    + 36 * x * x * z * ((t1 * t1) * (t1 * t1)) * ((t2 * t2) * (t2 * t2))
    + 58 * x * x * z * ((t1 * t1) * (t1 * t1)) * (t2 * t2)
    + 22 * x * x * z * ((t1 * t1) * (t1 * t1))
    + 38 * x * x * z * (t1 * t1) * ((t2 * t2) * (t2 * t2))
    + 58 * x * x * z * (t1 * t1) * (t2 * t2)
    + 20 * x * x * z * (t1 * t1)
    + 32 * x * y * y * ((t1 * t1) * (t1 * t1)) * ((t2 * t2) * (t2 * t2))
    + 44 * x * y * y * ((t1 * t1) * (t1 * t1)) * (t2 * t2)
    + 12 * x * y * y * ((t1 * t1) * (t1 * t1))
    + 36 * x * y * y * (t1 * t1) * ((t2 * t2) * (t2 * t2))
    + 48 * x * y * y * (t1 * t1) * (t2 * t2)
    + 12 * x * y * y * (t1 * t1)
    + 4 * x * y * y * ((t2 * t2) * (t2 * t2))
    + 4 * x * y * y * (t2 * t2)
    + 68 * x * y * z * ((t1 * t1) * (t1 * t1)) * ((t2 * t2) * (t2 * t2))
    + 92 * x * y * z * ((t1 * t1) * (t1 * t1)) * (t2 * t2)
    + 24 * x * y * z * ((t1 * t1) * (t1 * t1))
    + 72 * x * y * z * (t1 * t1) * ((t2 * t2) * (t2 * t2))
    + 96 * x * y * z * (t1 * t1) * (t2 * t2)
    + 24 * x * y * z * (t1 * t1)
    + 4 * x * y * z * ((t2 * t2) * (t2 * t2))
    + 4 * x * y * z * (t2 * t2)
    + 32 * x * z * z * ((t1 * t1) * (t1 * t1)) * ((t2 * t2) * (t2 * t2))
    + 40 * x * z * z * ((t1 * t1) * (t1 * t1)) * (t2 * t2)
    + 8 * x * z * z * ((t1 * t1) * (t1 * t1))
    + 24 * x * z * z * (t1 * t1) * ((t2 * t2) * (t2 * t2))
    + 40 * x * z * z * (t1 * t1) * (t2 * t2)
    + 8 * x * z * z * (t1 * t1)
    + 8 * y * y * y * ((t1 * t1) * (t1 * t1)) * ((t2 * t2) * (t2 * t2))
    + 10 * y * y * y * ((t1 * t1) * (t1 * t1)) * (t2 * t2)
    + 2 * y * y * y * ((t1 * t1) * (t1 * t1))
    + 10 * y * y * y * (t1 * t1) * ((t2 * t2) * (t2 * t2))
    + 12 * y * y * y * (t1 * t1) * (t2 * t2)
    + 2 * y * y * y * (t1 * t1)
    + 2 * y * y * y * ((t2 * t2) * (t2 * t2))
    + 2 * y * y * y * (t2 * t2)
    + 28 * y * y * z * ((t1 * t1) * (t1 * t1)) * ((t2 * t2) * (t2 * t2))
    + 34 * y * y * z * ((t1 * t1) * (t1 * t1)) * (t2 * t2)
    + 6 * y * y * z * ((t1 * t1) * (t1 * t1))
    + 34 * y * y * z * (t1 * t1) * ((t2 * t2) * (t2 * t2))
    + 40 * y * y * z * (t1 * t1) * (t2 * t2)
    + 6 * y * y * z * (t1 * t1)
    + 6 * y * y * z * ((t2 * t2) * (t2 * t2))
    + 6 * y * y * z * (t2 * t2)
    + 28 * y * z * z * ((t1 * t1) * (t1 * t1)) * ((t2 * t2) * (t2 * t2))
    + 32 * y * z * z * ((t1 * t1) * (t1 * t1)) * (t2 * t2)
    + 4 * y * z * z * ((t1 * t1) * (t1 * t1))
    + 32 * y * z * z * (t1 * t1) * ((t2 * t2) * (t2 * t2))
    + 36 * y * z * z * (t1 * t1) * (t2 * t2)
    + 4 * y * z * z * (t1 * t1)
    + 4 * y * z * z * ((t2 * t2) * (t2 * t2))
    + 4 * y * z * z * (t2 * t2)
    + 8 * z * z * z * ((t1 * t1) * (t1 * t1)) * ((t2 * t2) * (t2 * t2))
    + 8 * z * z * z * ((t1 * t1) * (t1 * t1)) * (t2 * t2)
    + 8 * z * z * z * (t1 * t1) * ((t2 * t2) * (t2 * t2))
    + 8 * z * z * z * (t1 * t1) * (t2 * t2)

private def pSecNumLHS : PExpr :=
  let x := pv 0; let y := pv 1; let z := pv 2; let t1 := pv 3; let t2 := pv 4
  let D := pc 2 * x + y + pc 2 * z
  let a3 := z
  let a2 := z + y
  let mu := z + y + x
  let a1D := D * mu + x * (pc 2 * z + y + x)
  let q1 := pc 1 + t1 * t1
  let q2 := pc 1 + t2 * t2
  let c1n := pc 1 - t1 * t1
  let c2n := pc 1 - t2 * t2
  let c3n := pc 4 * t1 * t2 - c1n * c2n
  let T1 := D * mu * q1 - a1D * c1n
  let T2 := mu * q2 - a2 * c2n
  let T3 := mu * q1 * q2 - a3 * c3n
  T1 * T2 * q1 * q2 + T1 * T3 * q2 + D * T2 * T3 * q1

private def pSecNumRHS : PExpr :=
  let x := pv 0; let y := pv 1; let z := pv 2; let t1 := pv 3; let t2 := pv 4
  let C31 := pc 7 * (x * x) + pc 8 * x * y + pc 12 * x * z + pc 2 * (y * y) + pc 6 * y * z + pc 4 * (z * z)
  let C13r := pc 4 * x * y + pc 2 * (y * y) + pc 6 * y * z + pc 4 * (z * z)
  let C33 := pc 7 * (x * x) + pc 12 * x * y + pc 16 * x * z + pc 4 * (y * y) + pc 12 * y * z + pc 8 * (z * z)
  let sos :=
    pc 2 * x * ((x * t1 - z * t2) * (x * t1 - z * t2))
    + pc 2 * z * C31 * ((t1 - t1 * t1 * t2) * (t1 - t1 * t1 * t2))
    + pc 2 * x * ((z * t2 - x * t1 * t2 * t2) * (z * t2 - x * t1 * t2 * t2))
    + pc 4 * x * (z * z) * ((t2 - pc 2 * t1 * t2 * t2) * (t2 - pc 2 * t1 * t2 * t2))
    + pc 2 * z * C13r * ((t2 - t1 * t2 * t2) * (t2 - t1 * t2 * t2))
    + pc 2 * z * C33 * ((t1 * t2 - t1 * t1 * t2 * t2) * (t1 * t2 - t1 * t1 * t2 * t2))
  let rem := (
    pc 12 * pv 0 * pv 0 * pv 0 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 24 * pv 0 * pv 0 * pv 0 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * (pv 4 * pv 4)
    + pc 12 * pv 0 * pv 0 * pv 0 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 10 * pv 0 * pv 0 * pv 0 * (pv 3 * pv 3) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 24 * pv 0 * pv 0 * pv 0 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 10 * pv 0 * pv 0 * pv 0 * (pv 3 * pv 3)
    + pc 36 * pv 0 * pv 0 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 58 * pv 0 * pv 0 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * (pv 4 * pv 4)
    + pc 22 * pv 0 * pv 0 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 38 * pv 0 * pv 0 * pv 1 * (pv 3 * pv 3) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 60 * pv 0 * pv 0 * pv 1 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 22 * pv 0 * pv 0 * pv 1 * (pv 3 * pv 3)
    + pc 2 * pv 0 * pv 0 * pv 1 * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 2 * pv 0 * pv 0 * pv 1 * (pv 4 * pv 4)
    + pc 36 * pv 0 * pv 0 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 58 * pv 0 * pv 0 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * (pv 4 * pv 4)
    + pc 22 * pv 0 * pv 0 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 38 * pv 0 * pv 0 * pv 2 * (pv 3 * pv 3) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 58 * pv 0 * pv 0 * pv 2 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 20 * pv 0 * pv 0 * pv 2 * (pv 3 * pv 3)
    + pc 32 * pv 0 * pv 1 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 44 * pv 0 * pv 1 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * (pv 4 * pv 4)
    + pc 12 * pv 0 * pv 1 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 36 * pv 0 * pv 1 * pv 1 * (pv 3 * pv 3) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 48 * pv 0 * pv 1 * pv 1 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 12 * pv 0 * pv 1 * pv 1 * (pv 3 * pv 3)
    + pc 4 * pv 0 * pv 1 * pv 1 * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 4 * pv 0 * pv 1 * pv 1 * (pv 4 * pv 4)
    + pc 68 * pv 0 * pv 1 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 92 * pv 0 * pv 1 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * (pv 4 * pv 4)
    + pc 24 * pv 0 * pv 1 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 72 * pv 0 * pv 1 * pv 2 * (pv 3 * pv 3) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 96 * pv 0 * pv 1 * pv 2 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 24 * pv 0 * pv 1 * pv 2 * (pv 3 * pv 3)
    + pc 4 * pv 0 * pv 1 * pv 2 * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 4 * pv 0 * pv 1 * pv 2 * (pv 4 * pv 4)
    + pc 32 * pv 0 * pv 2 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 40 * pv 0 * pv 2 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * (pv 4 * pv 4)
    + pc 8 * pv 0 * pv 2 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 24 * pv 0 * pv 2 * pv 2 * (pv 3 * pv 3) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 40 * pv 0 * pv 2 * pv 2 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 8 * pv 0 * pv 2 * pv 2 * (pv 3 * pv 3)
    + pc 8 * pv 1 * pv 1 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 10 * pv 1 * pv 1 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * (pv 4 * pv 4)
    + pc 2 * pv 1 * pv 1 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 10 * pv 1 * pv 1 * pv 1 * (pv 3 * pv 3) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 12 * pv 1 * pv 1 * pv 1 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 2 * pv 1 * pv 1 * pv 1 * (pv 3 * pv 3)
    + pc 2 * pv 1 * pv 1 * pv 1 * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 2 * pv 1 * pv 1 * pv 1 * (pv 4 * pv 4)
    + pc 28 * pv 1 * pv 1 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 34 * pv 1 * pv 1 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * (pv 4 * pv 4)
    + pc 6 * pv 1 * pv 1 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 34 * pv 1 * pv 1 * pv 2 * (pv 3 * pv 3) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 40 * pv 1 * pv 1 * pv 2 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 6 * pv 1 * pv 1 * pv 2 * (pv 3 * pv 3)
    + pc 6 * pv 1 * pv 1 * pv 2 * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 6 * pv 1 * pv 1 * pv 2 * (pv 4 * pv 4)
    + pc 28 * pv 1 * pv 2 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 32 * pv 1 * pv 2 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * (pv 4 * pv 4)
    + pc 4 * pv 1 * pv 2 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 32 * pv 1 * pv 2 * pv 2 * (pv 3 * pv 3) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 36 * pv 1 * pv 2 * pv 2 * (pv 3 * pv 3) * (pv 4 * pv 4)
    + pc 4 * pv 1 * pv 2 * pv 2 * (pv 3 * pv 3)
    + pc 4 * pv 1 * pv 2 * pv 2 * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 4 * pv 1 * pv 2 * pv 2 * (pv 4 * pv 4)
    + pc 8 * pv 2 * pv 2 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 8 * pv 2 * pv 2 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3)) * (pv 4 * pv 4)
    + pc 8 * pv 2 * pv 2 * pv 2 * (pv 3 * pv 3) * ((pv 4 * pv 4) * (pv 4 * pv 4))
    + pc 8 * pv 2 * pv 2 * pv 2 * (pv 3 * pv 3) * (pv 4 * pv 4)
  )
  sos + rem

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
theorem su3_secular_sos_identity (x y z t1 t2 : Int) :
    su3SecularNum x y z t1 t2 = su3SecularSOS x y z t1 t2 + su3SecularRem x y z t1 t2 := by
  have h := eq_of_norm_eq (fun | 0 => x | 1 => y | 2 => z | 3 => t1 | _ => t2)
    pSecNumLHS pSecNumRHS (rfl : norm pSecNumLHS = norm pSecNumRHS)
  simpa [su3SecularNum, su3SecularSOS, su3SecularRem, pSecNumLHS, pSecNumRHS, pc, pv, eval, zToInt] using h

set_option maxHeartbeats 400000 in
theorem su3_secular_nonneg (x y z t1 t2 : Int) (hx : 0 <= x) (hy : 0 <= y) (hz : 0 <= z) :
    0 <= su3SecularNum x y z t1 t2 := by
  rw [su3_secular_sos_identity]
  have hsos : 0 <= su3SecularSOS x y z t1 t2 := by
    unfold su3SecularSOS
    repeat (first | apply Int.add_nonneg | exact sq_nonneg _ | exact Int.natCast_nonneg _ | exact hx | exact hy | exact hz | apply Int.mul_nonneg)
  have hrem : 0 <= su3SecularRem x y z t1 t2 := by
    unfold su3SecularRem
    repeat (first | apply Int.add_nonneg | exact sq_nonneg _ | exact Int.natCast_nonneg _ | exact hx | exact hy | exact hz | apply Int.mul_nonneg)
  exact Int.add_nonneg hsos hrem

def su3BoundaryPsi1Pi (x y z t2 : Int) : Int :=
  let D := 2 * x + y + 2 * z
  let a3 := z
  let a2 := z + y
  let mu := z + y + x
  let a1D := D * mu + x * (2 * z + y + x)
  let q2 := 1 + t2 * t2
  let c2n := 1 - t2 * t2
  let T1 := D * mu + a1D
  let T2 := mu * q2 - a2 * c2n
  let T3 := mu * q2 - a3 * c2n
  T1 * T2 * q2 + T1 * T3 * q2 + D * T2 * T3

def su3BoundaryPsi1PiExpanded (x y z t2 : Int) : Int :=
    12 * x * x * x * ((t2 * t2) * (t2 * t2))
    + 24 * x * x * x * (t2 * t2)
    + 12 * x * x * x
    + 36 * x * x * y * ((t2 * t2) * (t2 * t2))
    + 58 * x * x * y * (t2 * t2)
    + 22 * x * x * y
    + 50 * x * x * z * ((t2 * t2) * (t2 * t2))
    + 72 * x * x * z * (t2 * t2)
    + 22 * x * x * z
    + 32 * x * y * y * ((t2 * t2) * (t2 * t2))
    + 44 * x * y * y * (t2 * t2)
    + 12 * x * y * y
    + 92 * x * y * z * ((t2 * t2) * (t2 * t2))
    + 108 * x * y * z * (t2 * t2)
    + 24 * x * y * z
    + 64 * x * z * z * ((t2 * t2) * (t2 * t2))
    + 64 * x * z * z * (t2 * t2)
    + 8 * x * z * z
    + 8 * y * y * y * ((t2 * t2) * (t2 * t2))
    + 10 * y * y * y * (t2 * t2)
    + 2 * y * y * y
    + 36 * y * y * z * ((t2 * t2) * (t2 * t2))
    + 38 * y * y * z * (t2 * t2)
    + 6 * y * y * z
    + 52 * y * z * z * ((t2 * t2) * (t2 * t2))
    + 44 * y * z * z * (t2 * t2)
    + 4 * y * z * z
    + 24 * z * z * z * ((t2 * t2) * (t2 * t2))
    + 16 * z * z * z * (t2 * t2)

private def pB1LHS : PExpr :=
  let x := pv 0; let y := pv 1; let z := pv 2; let t2 := pv 3
  let D := pc 2 * x + y + pc 2 * z
  let a3 := z
  let a2 := z + y
  let mu := z + y + x
  let a1D := D * mu + x * (pc 2 * z + y + x)
  let q2 := pc 1 + t2 * t2
  let c2n := pc 1 - t2 * t2
  let T1 := D * mu + a1D
  let T2 := mu * q2 - a2 * c2n
  let T3 := mu * q2 - a3 * c2n
  T1 * T2 * q2 + T1 * T3 * q2 + D * T2 * T3

private def pB1RHS : PExpr :=
    pc 12 * pv 0 * pv 0 * pv 0 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 24 * pv 0 * pv 0 * pv 0 * (pv 3 * pv 3)
    + pc 12 * pv 0 * pv 0 * pv 0
    + pc 36 * pv 0 * pv 0 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 58 * pv 0 * pv 0 * pv 1 * (pv 3 * pv 3)
    + pc 22 * pv 0 * pv 0 * pv 1
    + pc 50 * pv 0 * pv 0 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 72 * pv 0 * pv 0 * pv 2 * (pv 3 * pv 3)
    + pc 22 * pv 0 * pv 0 * pv 2
    + pc 32 * pv 0 * pv 1 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 44 * pv 0 * pv 1 * pv 1 * (pv 3 * pv 3)
    + pc 12 * pv 0 * pv 1 * pv 1
    + pc 92 * pv 0 * pv 1 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 108 * pv 0 * pv 1 * pv 2 * (pv 3 * pv 3)
    + pc 24 * pv 0 * pv 1 * pv 2
    + pc 64 * pv 0 * pv 2 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 64 * pv 0 * pv 2 * pv 2 * (pv 3 * pv 3)
    + pc 8 * pv 0 * pv 2 * pv 2
    + pc 8 * pv 1 * pv 1 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 10 * pv 1 * pv 1 * pv 1 * (pv 3 * pv 3)
    + pc 2 * pv 1 * pv 1 * pv 1
    + pc 36 * pv 1 * pv 1 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 38 * pv 1 * pv 1 * pv 2 * (pv 3 * pv 3)
    + pc 6 * pv 1 * pv 1 * pv 2
    + pc 52 * pv 1 * pv 2 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 44 * pv 1 * pv 2 * pv 2 * (pv 3 * pv 3)
    + pc 4 * pv 1 * pv 2 * pv 2
    + pc 24 * pv 2 * pv 2 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 16 * pv 2 * pv 2 * pv 2 * (pv 3 * pv 3)

set_option maxHeartbeats 800000 in
theorem su3_boundary_psi1_pi_nonneg (x y z t2 : Int) (hx : 0 <= x) (hy : 0 <= y) (hz : 0 <= z) :
    0 <= su3BoundaryPsi1Pi x y z t2 := by
  have heq : su3BoundaryPsi1Pi x y z t2 = su3BoundaryPsi1PiExpanded x y z t2 := by
    have h := eq_of_norm_eq (fun | 0 => x | 1 => y | 2 => z | _ => t2)
      pB1LHS pB1RHS (rfl : norm pB1LHS = norm pB1RHS)
    simpa [su3BoundaryPsi1Pi, su3BoundaryPsi1PiExpanded, pB1LHS, pB1RHS, pc, pv, eval, zToInt] using h
  rw [heq]
  unfold su3BoundaryPsi1PiExpanded
  repeat (first | apply Int.add_nonneg | exact sq_nonneg _ | exact Int.natCast_nonneg _ | exact hx | exact hy | exact hz | apply Int.mul_nonneg)

def su3BoundaryPsi2Pi (x y z t1 : Int) : Int :=
  let D := 2 * x + y + 2 * z
  let a3 := z
  let a2 := z + y
  let mu := z + y + x
  let a1D := D * mu + x * (2 * z + y + x)
  let q1 := 1 + t1 * t1
  let c1n := 1 - t1 * t1
  let T1 := D * mu * q1 - a1D * c1n
  let T2 := mu + a2
  let T3 := mu * q1 - a3 * c1n
  T1 * T2 * q1 + T1 * T3 + D * T2 * T3 * q1

def su3BoundaryPsi2PiExpanded (x y z t1 : Int) : Int :=
    12 * x * x * x * ((t1 * t1) * (t1 * t1))
    + 12 * x * x * x * (t1 * t1)
    + 36 * x * x * y * ((t1 * t1) * (t1 * t1))
    + 38 * x * x * y * (t1 * t1)
    + 2 * x * x * y
    + 50 * x * x * z * ((t1 * t1) * (t1 * t1))
    + 38 * x * x * z * (t1 * t1)
    + 32 * x * y * y * ((t1 * t1) * (t1 * t1))
    + 36 * x * y * y * (t1 * t1)
    + 4 * x * y * y
    + 92 * x * y * z * ((t1 * t1) * (t1 * t1))
    + 80 * x * y * z * (t1 * t1)
    + 4 * x * y * z
    + 64 * x * z * z * ((t1 * t1) * (t1 * t1))
    + 40 * x * z * z * (t1 * t1)
    + 8 * y * y * y * ((t1 * t1) * (t1 * t1))
    + 10 * y * y * y * (t1 * t1)
    + 2 * y * y * y
    + 36 * y * y * z * ((t1 * t1) * (t1 * t1))
    + 38 * y * y * z * (t1 * t1)
    + 6 * y * y * z
    + 52 * y * z * z * ((t1 * t1) * (t1 * t1))
    + 44 * y * z * z * (t1 * t1)
    + 4 * y * z * z
    + 24 * z * z * z * ((t1 * t1) * (t1 * t1))
    + 16 * z * z * z * (t1 * t1)

private def pB2LHS : PExpr :=
  let x := pv 0; let y := pv 1; let z := pv 2; let t1 := pv 3
  let D := pc 2 * x + y + pc 2 * z
  let a3 := z
  let a2 := z + y
  let mu := z + y + x
  let a1D := D * mu + x * (pc 2 * z + y + x)
  let q1 := pc 1 + t1 * t1
  let c1n := pc 1 - t1 * t1
  let T1 := D * mu * q1 - a1D * c1n
  let T2 := mu + a2
  let T3 := mu * q1 - a3 * c1n
  T1 * T2 * q1 + T1 * T3 + D * T2 * T3 * q1

private def pB2RHS : PExpr :=
    pc 12 * pv 0 * pv 0 * pv 0 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 12 * pv 0 * pv 0 * pv 0 * (pv 3 * pv 3)
    + pc 36 * pv 0 * pv 0 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 38 * pv 0 * pv 0 * pv 1 * (pv 3 * pv 3)
    + pc 2 * pv 0 * pv 0 * pv 1
    + pc 50 * pv 0 * pv 0 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 38 * pv 0 * pv 0 * pv 2 * (pv 3 * pv 3)
    + pc 32 * pv 0 * pv 1 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 36 * pv 0 * pv 1 * pv 1 * (pv 3 * pv 3)
    + pc 4 * pv 0 * pv 1 * pv 1
    + pc 92 * pv 0 * pv 1 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 80 * pv 0 * pv 1 * pv 2 * (pv 3 * pv 3)
    + pc 4 * pv 0 * pv 1 * pv 2
    + pc 64 * pv 0 * pv 2 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 40 * pv 0 * pv 2 * pv 2 * (pv 3 * pv 3)
    + pc 8 * pv 1 * pv 1 * pv 1 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 10 * pv 1 * pv 1 * pv 1 * (pv 3 * pv 3)
    + pc 2 * pv 1 * pv 1 * pv 1
    + pc 36 * pv 1 * pv 1 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 38 * pv 1 * pv 1 * pv 2 * (pv 3 * pv 3)
    + pc 6 * pv 1 * pv 1 * pv 2
    + pc 52 * pv 1 * pv 2 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 44 * pv 1 * pv 2 * pv 2 * (pv 3 * pv 3)
    + pc 4 * pv 1 * pv 2 * pv 2
    + pc 24 * pv 2 * pv 2 * pv 2 * ((pv 3 * pv 3) * (pv 3 * pv 3))
    + pc 16 * pv 2 * pv 2 * pv 2 * (pv 3 * pv 3)

set_option maxHeartbeats 800000 in
theorem su3_boundary_psi2_pi_nonneg (x y z t1 : Int) (hx : 0 <= x) (hy : 0 <= y) (hz : 0 <= z) :
    0 <= su3BoundaryPsi2Pi x y z t1 := by
  have heq : su3BoundaryPsi2Pi x y z t1 = su3BoundaryPsi2PiExpanded x y z t1 := by
    have h := eq_of_norm_eq (fun | 0 => x | 1 => y | 2 => z | _ => t1)
      pB2LHS pB2RHS (rfl : norm pB2LHS = norm pB2RHS)
    simpa [su3BoundaryPsi2Pi, su3BoundaryPsi2PiExpanded, pB2LHS, pB2RHS, pc, pv, eval, zToInt] using h
  rw [heq]
  unfold su3BoundaryPsi2PiExpanded
  repeat (first | apply Int.add_nonneg | exact sq_nonneg _ | exact Int.natCast_nonneg _ | exact hx | exact hy | exact hz | apply Int.mul_nonneg)

-- ============================================================================
-- Section 3: Rational witnesses and algebra for monotonicity (Theorem 1.2b)
-- ============================================================================

theorem cos_pi_4_lb : 2 * (707 : Nat) * (2 * 707) < 2 * 1000 * 1000 := by decide
theorem cos_pi_5_lb : (4 * (809 : Nat) - 1000) * (4 * 809 - 1000) < 5 * 1000 * 1000 := by decide
theorem cos_pi_6_lb : 4 * (866 : Nat) * 866 < 3 * 1000 * 1000 := by decide

theorem cp_breaking_witness_N4_r7 :
    let N : Int := 4; let r : Int := 7; let num : Int := 43; let den : Int := 8
    N * num * num - ((N - 1) * r - (N - 3)) * num * den - ((N - 3) * r + 1) * den * den > 0 := by
  decide

theorem cp_breaking_witness_N5_r4 :
    let N : Int := 5; let r : Int := 4; let num : Int := 16707; let den : Int := 5000
    N * num * num - ((N - 1) * r - (N - 3)) * num * den - ((N - 3) * r + 1) * den * den > 0 := by
  decide

theorem cp_breaking_witness_N6_r3 :
    let N : Int := 6; let r : Int := 3; let num : Int := 15809; let den : Int := 6000
    N * num * num - ((N - 1) * r - (N - 3)) * num * den - ((N - 3) * r + 1) * den * den > 0 := by
  decide

theorem cp_breaking_witness_N7_r3 :
    let N : Int := 7; let r : Int := 3; let num : Int := 9433; let den : Int := 3500
    N * num * num - ((N - 1) * r - (N - 3)) * num * den - ((N - 3) * r + 1) * den * den > 0 := by
  decide

theorem monotonicity_margin_N_ge_4 (N : Nat) (hN : 4 <= N) : 12 <= 2 * (N - 2) * (N - 1) := by
  have h1 : 4 <= 2 * (N - 2) := by omega
  have h2 : 3 <= N - 1 := by omega
  exact Nat.mul_le_mul h1 h2

private def pEigLHS : PExpr :=
  let N := pv 0; let x2 := pv 1; let xN := pv 2
  let x1 := pc 0 - ((N - pc 2) * x2 + xN)
  let S := x1 * x1 + (N - pc 2) * (x2 * x2) + xN * xN
  (N - pc 1) * S - N * (x1 * x1)

private def pEigRHS : PExpr :=
  let N := pv 0; let x2 := pv 1; let xN := pv 2
  (N - pc 2) * ((x2 - xN) * (x2 - xN))

theorem eigenvector_excess_identity (N x2 xN : Int) :
    let x1 := -((N - 2) * x2 + xN)
    let S := x1 * x1 + (N - 2) * (x2 * x2) + xN * xN
    (N - 1) * S - N * (x1 * x1) = (N - 2) * ((x2 - xN) * (x2 - xN)) := by
  have h := eq_of_norm_eq (fun | 0 => N | 1 => x2 | _ => xN) pEigLHS pEigRHS (rfl : norm pEigLHS = norm pEigRHS)
  simpa [pEigLHS, pEigRHS, pc, pv, eval, zToInt] using h

-- ============================================================================
-- Section 4: Heron identity and cubic superadditivity on integer lists (Theorem 1.3)
-- ============================================================================

private def pHeronLHS : PExpr :=
  let a1 := pv 0; let a2 := pv 1; let a3 := pv 2
  (a1 * a1 * a2 * a2 + a2 * a2 * a3 * a3 + a3 * a3 * a1 * a1) - pc 2 * a1 * a2 * a3 * (a1 + a2 - a3)

private def pHeronRHS : PExpr :=
  let a1 := pv 0; let a2 := pv 1; let a3 := pv 2
  let d := a1 * a2 - a1 * a3 - a2 * a3
  d * d

theorem dashen_heron_barrier_identity (a1 a2 a3 : Int) :
    (a1 * a1 * a2 * a2 + a2 * a2 * a3 * a3 + a3 * a3 * a1 * a1)
      - 2 * a1 * a2 * a3 * (a1 + a2 - a3)
    = (a1 * a2 - a1 * a3 - a2 * a3) * (a1 * a2 - a1 * a3 - a2 * a3) := by
  have h := eq_of_norm_eq (fun | 0 => a1 | 1 => a2 | _ => a3) pHeronLHS pHeronRHS (rfl : norm pHeronLHS = norm pHeronRHS)
  simpa [pHeronLHS, pHeronRHS, pc, pv, eval, zToInt] using h

private def pCubLHS : PExpr :=
  let u := pv 0; let v := pv 1
  (u + v) * (u + v) * (u + v) - u * u * u - v * v * v

private def pCubRHS : PExpr :=
  let u := pv 0; let v := pv 1
  pc 3 * u * v * (u + v)

theorem cubic_superadditivity_binary (u v : Int) :
    (u + v) * (u + v) * (u + v) - u * u * u - v * v * v = 3 * u * v * (u + v) := by
  have h := eq_of_norm_eq (fun | 0 => u | _ => v) pCubLHS pCubRHS (rfl : norm pCubLHS = norm pCubRHS)
  simpa [pCubLHS, pCubRHS, pc, pv, eval, zToInt] using h

theorem cubic_superadditivity_binary_pos (u v : Int) (hu : 0 < u) (hv : 0 < v) :
    u * u * u + v * v * v < (u + v) * (u + v) * (u + v) := by
  have h := cubic_superadditivity_binary u v
  have huv : 0 < u + v := Int.add_pos hu hv
  have hpos : 0 < 3 * u * v * (u + v) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) hu) hv) huv
  have hsub : 0 < (u + v) * (u + v) * (u + v) - (u * u * u + v * v * v) := by
    rw [← Int.sub_sub, h]; exact hpos
  exact Int.lt_of_sub_pos hsub

def listSum : List Int -> Int
  | [] => 0
  | h :: t => h + listSum t

def listCubeSum : List Int -> Int
  | [] => 0
  | h :: t => h * h * h + listCubeSum t

def allPos : List Int -> Prop
  | [] => True
  | h :: t => 0 < h ∧ allPos t

private theorem listSum_pos_of_nonempty : ∀ (xs : List Int), xs ≠ [] -> allPos xs -> 0 < listSum xs
  | [], hne, _ => False.elim (hne rfl)
  | [a], _, ⟨ha, _⟩ => by simp [listSum]; exact ha
  | a :: b :: rest, _, ⟨ha, hb, hrest⟩ => by
    have htail : 0 < listSum (b :: rest) := listSum_pos_of_nonempty (b :: rest) (List.cons_ne_nil _ _) ⟨hb, hrest⟩
    exact Int.add_pos ha htail

theorem all_N_cubic_superadditivity :
    ∀ (a b : Int) (rest : List Int), allPos (a :: b :: rest) ->
      listCubeSum (a :: b :: rest) <
        listSum (a :: b :: rest) * listSum (a :: b :: rest) * listSum (a :: b :: rest)
  | a, b, [], ⟨ha, hb, _⟩ => by
    simp only [listSum, listCubeSum, Int.add_zero]
    exact cubic_superadditivity_binary_pos a b ha hb
  | a, b, c :: rest, ⟨ha, hb, hc, hrest⟩ => by
    have ih := all_N_cubic_superadditivity b c rest ⟨hb, hc, hrest⟩
    have hS : 0 < listSum (b :: c :: rest) := listSum_pos_of_nonempty (b :: c :: rest) (List.cons_ne_nil _ _) ⟨hb, hc, hrest⟩
    have hbin := cubic_superadditivity_binary_pos a (listSum (b :: c :: rest)) ha hS
    change a * a * a + listCubeSum (b :: c :: rest) < (a + listSum (b :: c :: rest)) * (a + listSum (b :: c :: rest)) * (a + listSum (b :: c :: rest))
    have hstep : a * a * a + listCubeSum (b :: c :: rest) < a * a * a + listSum (b :: c :: rest) * listSum (b :: c :: rest) * listSum (b :: c :: rest) :=
      Int.add_lt_add_left ih (a * a * a)
    exact Int.lt_trans hstep hbin

-- ============================================================================
-- Section 5: Entry-bound arithmetic, Jack identities and one-column hook bound
-- ============================================================================

private def pGoldLHS : PExpr := pv 0 * (pv 0 + pc 2) - pc 4
private def pGoldRHS : PExpr := (pv 0 + pc 1) * (pv 0 + pc 1) - pc 5

theorem goldstone_rayleigh_identity (m : Int) :
    m * (m + 2) - 4 = (m + 1) * (m + 1) - 5 := by
  have h := eq_of_norm_eq (fun _ => m) pGoldLHS pGoldRHS (rfl : norm pGoldLHS = norm pGoldRHS)
  simpa [pGoldLHS, pGoldRHS, pc, pv, eval, zToInt] using h

private def pVar2LHS : PExpr := pc 2 * (pv 0 * pv 0 + pv 1 * pv 1) - (pv 0 + pv 1) * (pv 0 + pv 1)
private def pVar2RHS : PExpr := (pv 0 - pv 1) * (pv 0 - pv 1)

theorem central_var_N2 (x1 x2 : Int) :
    2 * (x1 * x1 + x2 * x2) - (x1 + x2) * (x1 + x2) = (x1 - x2) * (x1 - x2) := by
  have h := eq_of_norm_eq (fun | 0 => x1 | _ => x2) pVar2LHS pVar2RHS (rfl : norm pVar2LHS = norm pVar2RHS)
  simpa [pVar2LHS, pVar2RHS, pc, pv, eval, zToInt] using h

private def pVar3LHS : PExpr :=
  let a := pv 0; let b := pv 1; let c := pv 2
  pc 3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c)
private def pVar3RHS : PExpr :=
  let a := pv 0; let b := pv 1; let c := pv 2
  (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)

theorem central_var_N3 (x1 x2 x3 : Int) :
    3 * (x1 * x1 + x2 * x2 + x3 * x3) - (x1 + x2 + x3) * (x1 + x2 + x3)
    = (x1 - x2) * (x1 - x2) + (x2 - x3) * (x2 - x3) + (x3 - x1) * (x3 - x1) := by
  have h := eq_of_norm_eq (fun | 0 => x1 | 1 => x2 | _ => x3) pVar3LHS pVar3RHS (rfl : norm pVar3LHS = norm pVar3RHS)
  simpa [pVar3LHS, pVar3RHS, pc, pv, eval, zToInt] using h

private def pVar4LHS : PExpr :=
  let a := pv 0; let b := pv 1; let c := pv 2; let d := pv 3
  pc 4 * (a * a + b * b + c * c + d * d) - (a + b + c + d) * (a + b + c + d)
private def pVar4RHS : PExpr :=
  let a := pv 0; let b := pv 1; let c := pv 2; let d := pv 3
  (a - b) * (a - b) + (a - c) * (a - c) + (a - d) * (a - d)
    + (b - c) * (b - c) + (b - d) * (b - d) + (c - d) * (c - d)

theorem central_var_N4 (x1 x2 x3 x4 : Int) :
    4 * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) - (x1 + x2 + x3 + x4) * (x1 + x2 + x3 + x4)
    = (x1 - x2) * (x1 - x2) + (x1 - x3) * (x1 - x3) + (x1 - x4) * (x1 - x4)
      + (x2 - x3) * (x2 - x3) + (x2 - x4) * (x2 - x4) + (x3 - x4) * (x3 - x4) := by
  have h := eq_of_norm_eq (fun | 0 => x1 | 1 => x2 | 2 => x3 | _ => x4) pVar4LHS pVar4RHS (rfl : norm pVar4LHS = norm pVar4RHS)
  simpa [pVar4LHS, pVar4RHS, pc, pv, eval, zToInt] using h

private def pSkew3LHS : PExpr :=
  let x1 := pv 0; let x2 := pv 1; let x3 := pv 2
  let P1 := x1 + x2 + x3
  (pc 3 * x1 - P1) * (pc 3 * x1 - P1) * (pc 3 * x1 - P1)
  + (pc 3 * x2 - P1) * (pc 3 * x2 - P1) * (pc 3 * x2 - P1)
  + (pc 3 * x3 - P1) * (pc 3 * x3 - P1) * (pc 3 * x3 - P1)

private def pSkew3RHS : PExpr :=
  let x1 := pv 0; let x2 := pv 1; let x3 := pv 2
  let P1 := x1 + x2 + x3
  let P2 := x1 * x1 + x2 * x2 + x3 * x3
  let P3 := x1 * x1 * x1 + x2 * x2 * x2 + x3 * x3 * x3
  pc 3 * (pc 9 * P3 - pc 9 * P1 * P2 + pc 2 * P1 * P1 * P1)

theorem central_skew_N3 (x1 x2 x3 : Int) :
    let P1 := x1 + x2 + x3
    let P2 := x1 * x1 + x2 * x2 + x3 * x3
    let P3 := x1 * x1 * x1 + x2 * x2 * x2 + x3 * x3 * x3
    (3 * x1 - P1) * (3 * x1 - P1) * (3 * x1 - P1)
    + (3 * x2 - P1) * (3 * x2 - P1) * (3 * x2 - P1)
    + (3 * x3 - P1) * (3 * x3 - P1) * (3 * x3 - P1)
    = 3 * (9 * P3 - 9 * P1 * P2 + 2 * P1 * P1 * P1) := by
  have h := eq_of_norm_eq (fun | 0 => x1 | 1 => x2 | _ => x3) pSkew3LHS pSkew3RHS (rfl : norm pSkew3LHS = norm pSkew3RHS)
  simpa [pSkew3LHS, pSkew3RHS, pc, pv, eval, zToInt] using h

private def pJ2LHS : PExpr :=
  let a := pv 0; let p1 := pv 1; let p2 := pv 2
  (p1 * p1 + a * p2) + a * (p1 * p1 - p2)
private def pJ2RHS : PExpr := (pc 1 + pv 0) * (pv 1 * pv 1)

theorem jack_partition_sum_deg2 (alpha p1 p2 : Int) :
    (p1 * p1 + alpha * p2) + alpha * (p1 * p1 - p2) = (1 + alpha) * (p1 * p1) := by
  have h := eq_of_norm_eq (fun | 0 => alpha | 1 => p1 | _ => p2) pJ2LHS pJ2RHS (rfl : norm pJ2LHS = norm pJ2RHS)
  simpa [pJ2LHS, pJ2RHS, pc, pv, eval, zToInt] using h

private def pJ3LHS : PExpr :=
  let a := pv 0; let p1 := pv 1; let p2 := pv 2; let p3 := pv 3
  let m3 := p3
  let m21 := p1 * p2 - p3
  let m111 := p1 * p1 * p1 - pc 3 * p1 * p2 + pc 2 * p3
  let C3 := pc 6 * (pc 1 + a) * (pc 1 + pc 2 * a) * m3 + pc 18 * (pc 1 + a) * m21 + pc 6 * m111
  let C21 := pc 6 * a * (pc 1 + a) * (pc 6 * (pc 2 + a) * m21 + pc 6 * m111)
  let C111 := pc 6 * a * a * (pc 1 + pc 2 * a) * m111
  (pc 2 + a) * C3 + C21 + C111

private def pJ3RHS : PExpr :=
  let a := pv 0; let p1 := pv 1
  pc 6 * (pc 1 + a) * (pc 2 + a) * (pc 1 + pc 2 * a) * (p1 * p1 * p1)

theorem jack_partition_sum_deg3 (alpha p1 p2 p3 : Int) :
    let m3 := p3
    let m21 := p1 * p2 - p3
    let m111_6 := p1 * p1 * p1 - 3 * p1 * p2 + 2 * p3
    let C3_num := 6 * (1 + alpha) * (1 + 2 * alpha) * m3 + 18 * (1 + alpha) * m21 + 6 * m111_6
    let C21_num := 6 * alpha * (1 + alpha) * (6 * (2 + alpha) * m21 + 6 * m111_6)
    let C111_num := 6 * alpha * alpha * (1 + 2 * alpha) * m111_6
    (2 + alpha) * C3_num + C21_num + C111_num
      = 6 * (1 + alpha) * (2 + alpha) * (1 + 2 * alpha) * (p1 * p1 * p1) := by
  have h := eq_of_norm_eq (fun | 0 => alpha | 1 => p1 | 2 => p2 | _ => p3) pJ3LHS pJ3RHS (rfl : norm pJ3LHS = norm pJ3RHS)
  simpa [pJ3LHS, pJ3RHS, pc, pv, eval, zToInt] using h

private def pD2LHS : PExpr := (PExpr.c ⟨0, 2⟩ * pv 1) * (pc 2 * pv 0)
private def pD2RHS : PExpr := pv 1 * (pc 2 * (PExpr.c ⟨0, 2⟩ * pv 0))

theorem jack_neg_dim_duality_order2 (n q1 : Int) :
    let N := -2 * n
    let p1 := -2 * q1
    p1 * (2 * n) = q1 * (2 * N) := by
  have h := eq_of_norm_eq (fun | 0 => n | _ => q1) pD2LHS pD2RHS (rfl : norm pD2LHS = norm pD2RHS)
  simpa [pD2LHS, pD2RHS, pc, pv, eval, zToInt] using h

private def pD4LHS : PExpr :=
  let n := pv 0; let q1 := pv 1; let q2 := pv 2
  let N := PExpr.c ⟨0, 2⟩ * n
  let p1 := PExpr.c ⟨0, 2⟩ * q1
  let p2 := PExpr.c ⟨0, 2⟩ * q2
  (p1 * p1 - N * p2) * (pc 8 * n * n * (n - pc 1) * (pc 2 * n + pc 1))

private def pD4RHS : PExpr :=
  let n := pv 0; let q1 := pv 1; let q2 := pv 2
  let N := PExpr.c ⟨0, 2⟩ * n
  (q1 * q1 - n * q2) * (pc 4 * N * N * (N - pc 1) * (N + pc 2))

theorem jack_neg_dim_duality_order4 (n q1 q2 : Int) :
    let N := -2 * n
    let p1 := -2 * q1
    let p2 := -2 * q2
    (p1 * p1 - N * p2) * (8 * n * n * (n - 1) * (2 * n + 1))
    = (q1 * q1 - n * q2) * (4 * N * N * (N - 1) * (N + 2)) := by
  have h := eq_of_norm_eq (fun | 0 => n | 1 => q1 | _ => q2) pD4LHS pD4RHS (rfl : norm pD4LHS = norm pD4RHS)
  simpa [pD4LHS, pD4RHS, pc, pv, eval, zToInt] using h

private def pD6LHS : PExpr :=
  let n := pv 0; let q1 := pv 1; let q2 := pv 2; let q3 := pv 3
  let N := PExpr.c ⟨0, 2⟩ * n
  let p1 := PExpr.c ⟨0, 2⟩ * q1
  let p2 := PExpr.c ⟨0, 2⟩ * q2
  let p3 := PExpr.c ⟨0, 2⟩ * q3
  (N * N * p3 - pc 3 * N * p1 * p2 + pc 2 * p1 * p1 * p1)
    * (pc 24 * n * n * n * (n - pc 2) * (n - pc 1) * (n + pc 1) * (pc 2 * n + pc 1))

private def pD6RHS : PExpr :=
  let n := pv 0; let q1 := pv 1; let q2 := pv 2; let q3 := pv 3
  let N := PExpr.c ⟨0, 2⟩ * n
  (n * n * q3 - pc 3 * n * q1 * q2 + pc 2 * q1 * q1 * q1)
    * (pc 3 * N * N * N * (N - pc 2) * (N - pc 1) * (N + pc 2) * (N + pc 4))

theorem jack_neg_dim_duality_order6 (n q1 q2 q3 : Int) :
    let N := -2 * n
    let p1 := -2 * q1
    let p2 := -2 * q2
    let p3 := -2 * q3
    (N * N * p3 - 3 * N * p1 * p2 + 2 * p1 * p1 * p1)
      * (24 * n * n * n * (n - 2) * (n - 1) * (n + 1) * (2 * n + 1))
    = (n * n * q3 - 3 * n * q1 * q2 + 2 * q1 * q1 * q1)
      * (3 * N * N * N * (N - 2) * (N - 1) * (N + 2) * (N + 4)) := by
  have h := eq_of_norm_eq (fun | 0 => n | 1 => q1 | 2 => q2 | _ => q3) pD6LHS pD6RHS (rfl : norm pD6LHS = norm pD6RHS)
  simpa [pD6LHS, pD6RHS, pc, pv, eval, zToInt] using h

def natFact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

def shiftedProd : List Nat -> Nat
  | [] => 1
  | m :: rest => (m + rest.length + 1) * shiftedProd rest

theorem hook_length_prod_ge_fact : ∀ (mu : List Nat), natFact mu.length <= shiftedProd mu
  | [] => by simp [natFact, shiftedProd]
  | m :: rest => by
    have ih := hook_length_prod_ge_fact rest
    simp only [List.length_cons, natFact, shiftedProd]
    have hle : rest.length + 1 <= m + rest.length + 1 := by omega
    exact Nat.mul_le_mul hle ih


/-- Rational lower cut of (b + sqrt d) / a at p / q.
    The witness t/u lies strictly below the nonnegative square root. -/
def belowRadical (p q a b d : Nat) : Prop :=
  ∃ t u : Nat, 0 < u ∧ t*t < d*u*u ∧ a*p*u ≤ b*q*u + t*q

theorem radical_cut_iff (p q a b d : Nat) (hq : 0 < q) (hb : b*q ≤ a*p) :
    belowRadical p q a b d ↔ (a*p - b*q)*(a*p - b*q) < d*q*q := by
  let z := a*p - b*q
  have hz : b*q + z = a*p := Nat.add_sub_of_le hb
  constructor
  · rintro ⟨t, u, _, ht, h⟩
    rw [← hz, Nat.add_mul] at h
    have hu := Nat.add_le_add_iff_left.mp h
    have hs := Nat.mul_le_mul hu hu
    have ht' := Nat.mul_lt_mul_of_pos_left ht (Nat.mul_pos hq hq)
    -- Use decidable Nat order directly to avoid classical cancellation.
    have cancel (x y m : Nat) (hxy : x*m < y*m) : x < y := by
      cases Nat.lt_or_ge x y with
      | inl hlt => exact hlt
      | inr hge => exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right m hge) hxy)
    apply cancel _ _ (u*u)
    change z*z*(u*u) < d*q*q*(u*u)
    calc
      _ = z*u*(z*u) := by ac_rfl
      _ ≤ t*q*(t*q) := hs
      _ = q*q*(t*t) := by ac_rfl
      _ < q*q*(d*u*u) := ht'
      _ = _ := by ac_rfl
  · intro h
    exact ⟨z, q, hq, h, by rw [← Nat.add_mul, hz]; exact Nat.le_refl _⟩

theorem cos_pi_4_cut : belowRadical 707 1000 2 0 2 :=
  (radical_cut_iff _ _ _ _ _ (by decide) (by decide)).mpr cos_pi_4_lb

theorem cos_pi_5_cut : belowRadical 809 1000 4 1 5 :=
  (radical_cut_iff _ _ _ _ _ (by decide) (by decide)).mpr cos_pi_5_lb

theorem cos_pi_6_cut : belowRadical 866 1000 2 0 3 :=
  (radical_cut_iff _ _ _ _ _ (by decide) (by decide)).mpr cos_pi_6_lb

/-- Peel the leftmost box of a row. Its hook consists of the row and
    one box in each nonempty lower row. Remove this column and repeat. -/
def rowHooks : Nat → List Nat → Nat
  | 0, _ => 1
  | n+1, tail => (n+1 + (tail.filter (· > 0)).length) *
      rowHooks n (tail.map Nat.pred)

def hooks : List Nat → Nat
  | [] => 1
  | n :: tail => rowHooks n tail * hooks tail

def addCols (rows : List Nat) (k : Nat) := rows.map (· + k)

theorem hooks_one_more (rows : List Nat) :
    hooks (rows.map Nat.succ) = shiftedProd rows * hooks rows := by
  induction rows with
  | nil => rfl
  | cons n tail ih =>
    have hf : ((tail.map Nat.succ).filter (· > 0)) = tail.map Nat.succ := by
      apply List.filter_eq_self.mpr
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      simp
    have hp : (tail.map Nat.succ).map Nat.pred = tail := by
      simp [List.map_map, Function.comp_def]
    simp only [List.map_cons, hooks, rowHooks, hf, hp, List.length_map, ih, shiftedProd]
    ac_rfl

def rising (k : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (k+n+1) * rising k n

theorem rising_fact (k n : Nat) : rising k n = natFact (k+n) / natFact k := by
  have pos : 0 < natFact k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih
  apply Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt pos)
  induction n with
  | zero => exact Nat.mul_one _
  | succ n ih =>
    rw [rising, Nat.add_succ k n, natFact, ← ih]
    ac_rfl

theorem column_bounds (rows : List Nat) (k : Nat) :
    natFact rows.length ≤ rising k rows.length ∧
    rising k rows.length ≤ shiftedProd (addCols rows k) := by
  induction rows with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons n tail ih =>
    simp only [List.length_cons, natFact, rising, addCols, List.map_cons,
      shiftedProd, List.length_map]
    exact ⟨Nat.mul_le_mul (by omega) ih.1, Nat.mul_le_mul (by omega) ih.2⟩

def barnes (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => barnes n k * (natFact (k+n) / natFact k)

theorem hooks_rectangle_bound (rows : List Nat) (w : Nat) :
    natFact rows.length ^ w ≤ barnes rows.length w ∧
    hooks rows * barnes rows.length w ≤ hooks (addCols rows w) := by
  induction w with
  | zero => simp [barnes, addCols]
  | succ k ih =>
    have he : addCols rows (k+1) = (addCols rows k).map Nat.succ := by
      simp [addCols, List.map_map, Function.comp_def, Nat.add_assoc]
    rw [Nat.pow_succ, barnes, ← rising_fact, he, hooks_one_more,
        ← Nat.mul_assoc, Nat.mul_comm (shiftedProd _)]
    have hc := column_bounds rows k
    exact ⟨Nat.mul_le_mul ih.1 hc.1, Nat.mul_le_mul ih.2 hc.2⟩

theorem hooks_empty_rectangle (n w : Nat) :
    hooks (List.replicate n w) = barnes n w := by
  have hc (k : Nat) : shiftedProd (List.replicate n k) = rising k n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, shiftedProd, List.length_replicate, ih, rising]
  induction w with
  | zero =>
    simp only [barnes]
    clear hc
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, hooks, rowHooks, Nat.one_mul, ih]
  | succ k ih =>
    have he : List.replicate n (k+1) = (List.replicate n k).map Nat.succ := by simp
    rw [he, hooks_one_more, hc, rising_fact, ih, barnes, Nat.mul_comm]

end BgwRigidity
