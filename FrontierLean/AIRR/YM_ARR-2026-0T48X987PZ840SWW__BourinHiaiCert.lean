/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-0T48X987PZ840SWW/
  Paper: Log-Supermajorization and Doubly Concave Anti-Norm Inequalities for Geometrically Convex Operator Means: Resolution of Two Problems of Bourin and Hiai
  Source: papers/2026/12/0T/ARR-2026-0T48X987PZ840SWW/src/lean/BourinHiaiCert.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  BourinHiaiCert.lean
  Pure Init-only constructive Lean 4.36.0 formal verification of the algebraic,
  rational, and combinatorial backbone for the resolution of Bourin and Hiai
  (2011/2014).

  No Mathlib imports, no sorry, no admit, no native_decide, no Classical.choice.
  Every exported theorem depends only on a subset of {propext, Quot.sound}.
-/

namespace BourinHiaiCert

-- ==========================================================================
-- 0. Constructive integer arithmetic helpers (zero Classical.choice)
-- ==========================================================================

/-- Constructive sign case split on Int (uses decidable Int.le, no Classical.choice). -/
private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  match h : decide (0 ≤ x) with
  | true =>
    have hx : 0 ≤ x := of_decide_eq_true h
    exact Int.mul_nonneg hx hx
  | false =>
    have hnot : ¬ (0 ≤ x) := of_decide_eq_false h
    have hlt : x < 0 := Int.lt_of_not_ge hnot
    have hneg : 0 ≤ -x := Int.le_of_lt (Int.neg_pos_of_neg hlt)
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg hneg hneg

private theorem int_add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Int.add_le_add ha hb
  rw [Int.zero_add] at h
  exact h

private theorem int_sub_nonneg_of_le {a b : Int} (h : b ≤ a) : 0 ≤ a - b :=
  Int.sub_nonneg.mpr h

private theorem int_sub_pos_of_lt {a b : Int} (h : b < a) : 0 < a - b :=
  Int.sub_pos.mpr h

private theorem int_add_pos_of_pos_of_nonneg {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 : 0 + 0 < a + b := Int.add_lt_add_of_lt_of_le ha hb
  rw [Int.zero_add] at h1
  exact h1

private theorem int_lt_of_sub_eq_neg_pos {a b d : Int} (heq : a - b = -d) (hd : 0 < d) : a < b := by
  have h1 : a - b < 0 := by
    rw [heq]
    exact Int.neg_neg_of_pos hd
  have h2 : a - b + b < 0 + b := Int.add_lt_add_right h1 b
  rw [Int.sub_add_cancel, Int.zero_add] at h2
  exact h2

private theorem int_le_of_eq_neg_nonneg {x d : Int} (heq : x = -d) (hd : 0 ≤ d) : x ≤ 0 := by
  rw [heq]
  exact Int.neg_nonpos_of_nonneg hd

-- ==========================================================================
-- 0b. Tiny constructive 4-variable polynomial normalizer over Int
--     (zero Classical.choice; proves universal polynomial identities over Z)
-- ==========================================================================

/-- Monomial x0^e0 * x1^e1 * x2^e2 * x3^e3 with coefficient c. -/
private structure Term where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  c  : Int
  deriving DecidableEq

private def evalPow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * evalPow x n

private theorem evalPow_add (x : Int) : ∀ m n : Nat, evalPow x (m + n) = evalPow x m * evalPow x n
  | 0, n => by simp only [Nat.zero_add, evalPow, Int.one_mul]
  | m + 1, n => by
    simp only [Nat.succ_add, evalPow, evalPow_add x m n, Int.mul_assoc]

private def evalMon (v0 v1 v2 v3 : Int) (e0 e1 e2 e3 : Nat) : Int :=
  evalPow v0 e0 * evalPow v1 e1 * evalPow v2 e2 * evalPow v3 e3

private def evalTerm (v0 v1 v2 v3 : Int) (t : Term) : Int :=
  t.c * evalMon v0 v1 v2 v3 t.e0 t.e1 t.e2 t.e3

private def evalPoly (v0 v1 v2 v3 : Int) : List Term → Int
  | [] => 0
  | t :: ts => evalTerm v0 v1 v2 v3 t + evalPoly v0 v1 v2 v3 ts

private def natCmp : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | m + 1, n + 1 => natCmp m n

private theorem natCmp_eq : ∀ m n : Nat, natCmp m n = .eq → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | m + 1, n + 1, h => congrArg Nat.succ (natCmp_eq m n h)

private def monCmp (a b : Term) : Ordering :=
  match natCmp a.e0 b.e0 with
  | .eq =>
    match natCmp a.e1 b.e1 with
    | .eq =>
      match natCmp a.e2 b.e2 with
      | .eq => natCmp a.e3 b.e3
      | o => o
    | o => o
  | o => o

private theorem monCmp_eq_imp (a b : Term) (h : monCmp a b = .eq) :
    a.e0 = b.e0 ∧ a.e1 = b.e1 ∧ a.e2 = b.e2 ∧ a.e3 = b.e3 := by
  unfold monCmp at h
  cases h0 : natCmp a.e0 b.e0 <;> rw [h0] at h
  · cases h
  · cases h1 : natCmp a.e1 b.e1 <;> rw [h1] at h
    · cases h
    · cases h2 : natCmp a.e2 b.e2 <;> rw [h2] at h
      · cases h
      · exact ⟨natCmp_eq a.e0 b.e0 h0, natCmp_eq a.e1 b.e1 h1,
               natCmp_eq a.e2 b.e2 h2, natCmp_eq a.e3 b.e3 h⟩
      · cases h
    · cases h
  · cases h

private def insertTerm (t : Term) : List Term → List Term
  | [] => match Int.decEq t.c 0 with | isTrue _ => [] | isFalse _ => [t]
  | s :: rest =>
    match monCmp t s with
    | .lt => match Int.decEq t.c 0 with | isTrue _ => s :: rest | isFalse _ => t :: s :: rest
    | .gt => s :: insertTerm t rest
    | .eq =>
      let c' := t.c + s.c
      match Int.decEq c' 0 with | isTrue _ => rest | isFalse _ => { s with c := c' } :: rest

private theorem evalPoly_insertTerm (v0 v1 v2 v3 : Int) (t : Term) (p : List Term) :
    evalPoly v0 v1 v2 v3 (insertTerm t p) = evalTerm v0 v1 v2 v3 t + evalPoly v0 v1 v2 v3 p := by
  induction p with
  | nil =>
    unfold insertTerm
    cases hc : Int.decEq t.c 0 with
    | isTrue h0 =>
      simp only [evalPoly, evalTerm]
      rw [h0, Int.zero_mul, Int.zero_add]
    | isFalse _ =>
      simp only [evalPoly, Int.add_zero]
  | cons s rest ih =>
    unfold insertTerm
    cases hm : monCmp t s
    · -- lt
      cases hc : Int.decEq t.c 0 with
      | isTrue h0 =>
        simp only [evalTerm]
        rw [h0, Int.zero_mul, Int.zero_add]
      | isFalse _ =>
        simp only [evalPoly]
    · -- eq
      have ⟨h0, h1, h2, h3⟩ := monCmp_eq_imp t s hm
      dsimp only
      have hmon : evalMon v0 v1 v2 v3 t.e0 t.e1 t.e2 t.e3 = evalMon v0 v1 v2 v3 s.e0 s.e1 s.e2 s.e3 := by
        rw [h0, h1, h2, h3]
      cases hc : Int.decEq (t.c + s.c) 0 with
      | isTrue hz =>
        simp only [evalPoly, evalTerm, hmon]
        rw [← Int.add_assoc, ← Int.add_mul, hz, Int.zero_mul, Int.zero_add]
      | isFalse _ =>
        simp only [evalPoly, evalTerm, hmon]
        rw [Int.add_mul, Int.add_assoc]
    · -- gt
      simp only [evalPoly, ih]
      exact Int.add_left_comm (evalTerm v0 v1 v2 v3 s) (evalTerm v0 v1 v2 v3 t) (evalPoly v0 v1 v2 v3 rest)

private def addPoly (p q : List Term) : List Term :=
  p.foldr insertTerm q

private theorem evalPoly_addPoly (v0 v1 v2 v3 : Int) (p q : List Term) :
    evalPoly v0 v1 v2 v3 (addPoly p q) = evalPoly v0 v1 v2 v3 p + evalPoly v0 v1 v2 v3 q := by
  induction p with
  | nil => simp only [addPoly, List.foldr_nil, evalPoly, Int.zero_add]
  | cons t ts ih =>
    simp only [addPoly, List.foldr_cons, evalPoly_insertTerm, evalPoly]
    change evalTerm v0 v1 v2 v3 t + evalPoly v0 v1 v2 v3 (addPoly ts q) = _
    rw [ih, Int.add_assoc]

private def negPoly (p : List Term) : List Term :=
  p.map (fun t => { t with c := -t.c })

private theorem evalPoly_negPoly (v0 v1 v2 v3 : Int) (p : List Term) :
    evalPoly v0 v1 v2 v3 (negPoly p) = -evalPoly v0 v1 v2 v3 p := by
  induction p with
  | nil => simp only [negPoly, List.map_nil, evalPoly, Int.neg_zero]
  | cons t ts ih =>
    simp only [negPoly, List.map_cons, evalPoly, evalTerm, Int.neg_mul, Int.neg_add]
    change -(t.c * evalMon v0 v1 v2 v3 t.e0 t.e1 t.e2 t.e3) + evalPoly v0 v1 v2 v3 (negPoly ts) = _
    rw [ih]

private def mulTerm (a b : Term) : Term :=
  { e0 := a.e0 + b.e0, e1 := a.e1 + b.e1, e2 := a.e2 + b.e2, e3 := a.e3 + b.e3, c := a.c * b.c }

private theorem evalTerm_mulTerm (v0 v1 v2 v3 : Int) (a b : Term) :
    evalTerm v0 v1 v2 v3 (mulTerm a b) = evalTerm v0 v1 v2 v3 a * evalTerm v0 v1 v2 v3 b := by
  simp only [mulTerm, evalTerm, evalMon, evalPow_add]
  have swap4 : ∀ p0 p1 p2 p3 q0 q1 q2 q3 : Int,
      (p0 * q0) * (p1 * q1) * (p2 * q2) * (p3 * q3) =
        (p0 * p1 * p2 * p3) * (q0 * q1 * q2 * q3) := by
    intro p0 p1 p2 p3 q0 q1 q2 q3
    have h1 : (p0 * q0) * (p1 * q1) = (p0 * p1) * (q0 * q1) := by
      rw [Int.mul_assoc p0 q0 (p1 * q1), Int.mul_left_comm q0 p1 q1, ← Int.mul_assoc]
    have h2 : ((p0 * p1) * (q0 * q1)) * (p2 * q2) = ((p0 * p1) * p2) * ((q0 * q1) * q2) := by
      rw [Int.mul_assoc (p0 * p1) (q0 * q1) (p2 * q2), Int.mul_left_comm (q0 * q1) p2 q2,
          ← Int.mul_assoc]
    have h3 : (((p0 * p1) * p2) * ((q0 * q1) * q2)) * (p3 * q3) =
        (((p0 * p1) * p2) * p3) * (((q0 * q1) * q2) * q3) := by
      rw [Int.mul_assoc ((p0 * p1) * p2) ((q0 * q1) * q2) (p3 * q3),
          Int.mul_left_comm ((q0 * q1) * q2) p3 q3, ← Int.mul_assoc]
    rw [h1, h2, h3]
  rw [swap4, Int.mul_assoc a.c b.c, Int.mul_left_comm b.c, ← Int.mul_assoc]

private def mulTermPoly (t : Term) (q : List Term) : List Term :=
  q.foldr (fun s acc => insertTerm (mulTerm t s) acc) []

private theorem evalPoly_mulTermPoly (v0 v1 v2 v3 : Int) (t : Term) (q : List Term) :
    evalPoly v0 v1 v2 v3 (mulTermPoly t q) = evalTerm v0 v1 v2 v3 t * evalPoly v0 v1 v2 v3 q := by
  induction q with
  | nil => simp only [mulTermPoly, List.foldr_nil, evalPoly, Int.mul_zero]
  | cons s ss ih =>
    simp only [mulTermPoly, List.foldr_cons, evalPoly_insertTerm, evalTerm_mulTerm, evalPoly, Int.mul_add]
    change evalTerm v0 v1 v2 v3 t * evalTerm v0 v1 v2 v3 s + evalPoly v0 v1 v2 v3 (mulTermPoly t ss) = _
    rw [ih]

private def mulPoly (p q : List Term) : List Term :=
  p.foldr (fun t acc => addPoly (mulTermPoly t q) acc) []

private theorem evalPoly_mulPoly (v0 v1 v2 v3 : Int) (p q : List Term) :
    evalPoly v0 v1 v2 v3 (mulPoly p q) = evalPoly v0 v1 v2 v3 p * evalPoly v0 v1 v2 v3 q := by
  induction p with
  | nil => simp only [mulPoly, List.foldr_nil, evalPoly, Int.zero_mul]
  | cons t ts ih =>
    simp only [mulPoly, List.foldr_cons, evalPoly_addPoly, evalPoly_mulTermPoly, evalPoly, Int.add_mul]
    change evalTerm v0 v1 v2 v3 t * evalPoly v0 v1 v2 v3 q + evalPoly v0 v1 v2 v3 (mulPoly ts q) = _
    rw [ih]

private inductive PExpr where
  | const (k : Int)
  | v0 | v1 | v2 | v3
  | add (a b : PExpr)
  | sub (a b : PExpr)
  | neg (a : PExpr)
  | mul (a b : PExpr)

private def evalExpr (x0 x1 x2 x3 : Int) : PExpr → Int
  | .const k => k
  | .v0 => x0
  | .v1 => x1
  | .v2 => x2
  | .v3 => x3
  | .add a b => evalExpr x0 x1 x2 x3 a + evalExpr x0 x1 x2 x3 b
  | .sub a b => evalExpr x0 x1 x2 x3 a - evalExpr x0 x1 x2 x3 b
  | .neg a => -evalExpr x0 x1 x2 x3 a
  | .mul a b => evalExpr x0 x1 x2 x3 a * evalExpr x0 x1 x2 x3 b

private def normExpr : PExpr → List Term
  | .const k => insertTerm { e0 := 0, e1 := 0, e2 := 0, e3 := 0, c := k } []
  | .v0 => [{ e0 := 1, e1 := 0, e2 := 0, e3 := 0, c := 1 }]
  | .v1 => [{ e0 := 0, e1 := 1, e2 := 0, e3 := 0, c := 1 }]
  | .v2 => [{ e0 := 0, e1 := 0, e2 := 1, e3 := 0, c := 1 }]
  | .v3 => [{ e0 := 0, e1 := 0, e2 := 0, e3 := 1, c := 1 }]
  | .add a b => addPoly (normExpr a) (normExpr b)
  | .sub a b => addPoly (normExpr a) (negPoly (normExpr b))
  | .neg a => negPoly (normExpr a)
  | .mul a b => mulPoly (normExpr a) (normExpr b)

private theorem evalPoly_normExpr (x0 x1 x2 x3 : Int) (e : PExpr) :
    evalPoly x0 x1 x2 x3 (normExpr e) = evalExpr x0 x1 x2 x3 e := by
  induction e with
  | const k =>
    simp only [normExpr, evalPoly_insertTerm, evalTerm, evalMon, evalPow, evalPoly, evalExpr,
               Int.mul_one, Int.add_zero]
  | v0 => simp only [normExpr, evalPoly, evalTerm, evalMon, evalPow, evalExpr, Int.one_mul, Int.mul_one, Int.add_zero]
  | v1 => simp only [normExpr, evalPoly, evalTerm, evalMon, evalPow, evalExpr, Int.one_mul, Int.mul_one, Int.add_zero]
  | v2 => simp only [normExpr, evalPoly, evalTerm, evalMon, evalPow, evalExpr, Int.one_mul, Int.mul_one, Int.add_zero]
  | v3 => simp only [normExpr, evalPoly, evalTerm, evalMon, evalPow, evalExpr, Int.one_mul, Int.mul_one, Int.add_zero]
  | add a b iha ihb =>
    simp only [normExpr, evalPoly_addPoly, iha, ihb, evalExpr]
  | sub a b iha ihb =>
    simp only [normExpr, evalPoly_addPoly, evalPoly_negPoly, iha, ihb, evalExpr, Int.sub_eq_add_neg]
  | neg a iha =>
    simp only [normExpr, evalPoly_negPoly, iha, evalExpr]
  | mul a b iha ihb =>
    simp only [normExpr, evalPoly_mulPoly, iha, ihb, evalExpr]

private theorem poly_reflect (x0 x1 x2 x3 : Int) (a b : PExpr)
    (h : normExpr a = normExpr b) :
    evalExpr x0 x1 x2 x3 a = evalExpr x0 x1 x2 x3 b := by
  rw [← evalPoly_normExpr, ← evalPoly_normExpr, h]

-- ==========================================================================
-- 1. Curvature numerator identity for the non-geodesic threshold family h_c
--    h_c(t) = 2 * (1 + t + c*t/(t+1)) / (4 + c), u = cosh(x) >= 1.
-- ==========================================================================

/-- Integer curvature numerator for h_c at u = cosh(x). -/
def curvNumInt (c u : Int) : Int :=
  4 * (u + 1) * ((2 + c) * u + 2) - (2 * u + 2 + c) * (2 * u + 2 + c)

/-- Factored sum-of-nonnegative-terms form of curvNumInt. -/
def curvNumFactored (c u : Int) : Int :=
  4 * (1 + c) * ((u - 1) * (u - 1)) + (8 * c + 16) * (u - 1) + (4 - c) * (4 + c)

/-- Exact universal polynomial identity over Z:
    4(u+1)((2+c)u + 2) - (2u + 2 + c)^2
      = 4(1+c)(u-1)^2 + (8c + 16)(u-1) + (4-c)(4+c). -/
theorem curv_num_identity (c u : Int) : curvNumInt c u = curvNumFactored c u := by
  let lhs : PExpr := .sub
    (.mul (.mul (.const 4) (.add .v1 (.const 1)))
          (.add (.mul (.add (.const 2) .v0) .v1) (.const 2)))
    (.mul (.add (.add (.mul (.const 2) .v1) (.const 2)) .v0)
          (.add (.add (.mul (.const 2) .v1) (.const 2)) .v0))
  let rhs : PExpr := .add
    (.add
      (.mul (.mul (.const 4) (.add (.const 1) .v0))
            (.mul (.sub .v1 (.const 1)) (.sub .v1 (.const 1))))
      (.mul (.add (.mul (.const 8) .v0) (.const 16)) (.sub .v1 (.const 1))))
    (.mul (.sub (.const 4) .v0) (.add (.const 4) .v0))
  exact poly_reflect c u 0 0 lhs rhs (by decide)

/-- Homogeneous cleared-denominator curvature numerator for rational c = p/q
    and rational u = a/b: q^2 * b^2 * curvNumInt(p/q, a/b). -/
def curvNumRat (p q a b : Int) : Int :=
  4 * q * (a + b) * ((2 * q + p) * a + 2 * q * b)
    - (2 * q * a + 2 * q * b + p * b) * (2 * q * a + 2 * q * b + p * b)

/-- Factored form of the cleared-denominator rational curvature numerator. -/
def curvNumRatFactored (p q a b : Int) : Int :=
  4 * q * (q + p) * ((a - b) * (a - b))
    + (8 * p + 16 * q) * q * b * (a - b)
    + (4 * q - p) * (4 * q + p) * (b * b)

/-- Universal polynomial identity for rational c = p/q and u = a/b. -/
theorem curv_num_rat_identity (p q a b : Int) :
    curvNumRat p q a b = curvNumRatFactored p q a b := by
  let lhs : PExpr := .sub
    (.mul (.mul (.mul (.const 4) .v1) (.add .v2 .v3))
          (.add (.mul (.add (.mul (.const 2) .v1) .v0) .v2)
                (.mul (.mul (.const 2) .v1) .v3)))
    (.mul (.add (.add (.mul (.mul (.const 2) .v1) .v2) (.mul (.mul (.const 2) .v1) .v3)) (.mul .v0 .v3))
          (.add (.add (.mul (.mul (.const 2) .v1) .v2) (.mul (.mul (.const 2) .v1) .v3)) (.mul .v0 .v3)))
  let rhs : PExpr := .add
    (.add
      (.mul (.mul (.mul (.const 4) .v1) (.add .v1 .v0))
            (.mul (.sub .v2 .v3) (.sub .v2 .v3)))
      (.mul (.mul (.mul (.add (.mul (.const 8) .v0) (.mul (.const 16) .v1)) .v1) .v3)
            (.sub .v2 .v3)))
    (.mul (.mul (.sub (.mul (.const 4) .v1) .v0) (.add (.mul (.const 4) .v1) .v0))
          (.mul .v3 .v3))
  exact poly_reflect p q a b lhs rhs (by decide)

/-- Universal nonnegativity for ALL rational c = p/q in [0, 4] and u = a/b >= 1:
    proves g_c''(x) >= 0 everywhere on R for all c in [0, 4]. -/
theorem curv_num_nonneg_rat (p q a b : Int)
    (hq : 0 < q) (hb : 0 < b)
    (hp0 : 0 ≤ p) (hp4 : p ≤ 4 * q) (hab : b ≤ a) :
    0 ≤ curvNumRat p q a b := by
  rw [curv_num_rat_identity]
  unfold curvNumRatFactored
  have hq0 : 0 ≤ q := Int.le_of_lt hq
  have hb0 : 0 ≤ b := Int.le_of_lt hb
  have hs0 : 0 ≤ a - b := int_sub_nonneg_of_le hab
  have h1 : 0 ≤ 4 * q * (q + p) * ((a - b) * (a - b)) :=
    Int.mul_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) hq0) (int_add_nonneg hq0 hp0))
      (int_sq_nonneg (a - b))
  have h2 : 0 ≤ (8 * p + 16 * q) * q * b * (a - b) :=
    Int.mul_nonneg
      (Int.mul_nonneg
        (Int.mul_nonneg
          (int_add_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 8) hp0)
                          (Int.mul_nonneg (by decide : (0 : Int) ≤ 16) hq0))
          hq0)
        hb0)
      hs0
  have h3 : 0 ≤ (4 * q - p) * (4 * q + p) * (b * b) :=
    Int.mul_nonneg
      (Int.mul_nonneg
        (int_sub_nonneg_of_le hp4)
        (int_add_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) hq0) hp0))
      (int_sq_nonneg b)
  exact int_add_nonneg (int_add_nonneg h1 h2) h3

/-- Strict negativity at u = 1 (a = b > 0) for ALL rational c = p/q > 4. -/
theorem curv_num_neg_at_one_rat (p q b : Int)
    (hq : 0 < q) (hb : 0 < b) (hgt : 4 * q < p) :
    curvNumRat p q b b < 0 := by
  rw [curv_num_rat_identity]
  unfold curvNumRatFactored
  rw [Int.sub_self, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.zero_add, Int.zero_add]
  have h4q_pos : 0 < 4 * q := Int.mul_pos (by decide : (0 : Int) < 4) hq
  have hp_pos : 0 < p := Int.lt_trans h4q_pos hgt
  have hpos1 : 0 < p - 4 * q := int_sub_pos_of_lt hgt
  have hpos2 : 0 < 4 * q + p := int_add_pos_of_pos_of_nonneg h4q_pos (Int.le_of_lt hp_pos)
  have hpos3 : 0 < b * b := Int.mul_pos hb hb
  have hprod : 0 < (p - 4 * q) * (4 * q + p) * (b * b) :=
    Int.mul_pos (Int.mul_pos hpos1 hpos2) hpos3
  have hneg : (4 * q - p) * (4 * q + p) * (b * b) =
      -((p - 4 * q) * (4 * q + p) * (b * b)) := by
    rw [show 4 * q - p = -(p - 4 * q) from (Int.neg_sub p (4 * q)).symm, Int.neg_mul, Int.neg_mul]
  rw [hneg]
  exact Int.neg_neg_of_pos hprod

-- ==========================================================================
-- 2. Universal rational witness disproving log-supermajorization and
--    determinantal Minkowski for h_c for EVERY rational c = p/q > 4.
--    At r = (c - 2)/2 > 1:
--      2(3p - 4q)^2 * q - (p - 2q)(p + 4q)^2 = -(p - 4q)^3 < 0.
-- ==========================================================================

/-- Universal cleared-denominator cubic identity:
    2*(3p - 4q)^2 * q - (p - 2q)*(p + 4q)^2 = -(p - 4q)^3. -/
theorem hc_cubic_witness_identity (p q : Int) :
    2 * (3 * p - 4 * q) * (3 * p - 4 * q) * q
      - (p - 2 * q) * (p + 4 * q) * (p + 4 * q)
    = -((p - 4 * q) * (p - 4 * q) * (p - 4 * q)) := by
  let t34 : PExpr := .sub (.mul (.const 3) .v0) (.mul (.const 4) .v1)
  let t12 : PExpr := .sub .v0 (.mul (.const 2) .v1)
  let t14 : PExpr := .add .v0 (.mul (.const 4) .v1)
  let td  : PExpr := .sub .v0 (.mul (.const 4) .v1)
  let lhs : PExpr := .sub
    (.mul (.mul (.mul (.const 2) t34) t34) .v1)
    (.mul (.mul t12 t14) t14)
  let rhs : PExpr := .neg (.mul (.mul td td) td)
  exact poly_reflect p q 0 0 lhs rhs (by decide)

/-- Universal strict violation h_c(1/r)*h_c(r) < 1 at r = (c - 2)/2 for ALL
    rational c = p/q > 4 (cleared positive denominator q*(p - 2q)*(p + 4q)^2). -/
theorem hc_witness_strict_all_gt_four (p q : Int) (hgt : 4 * q < p) :
    2 * (3 * p - 4 * q) * (3 * p - 4 * q) * q
      < (p - 2 * q) * (p + 4 * q) * (p + 4 * q) := by
  have hid := hc_cubic_witness_identity p q
  have hpos : 0 < p - 4 * q := int_sub_pos_of_lt hgt
  have hcube : 0 < (p - 4 * q) * (p - 4 * q) * (p - 4 * q) :=
    Int.mul_pos (Int.mul_pos hpos hpos) hpos
  exact int_lt_of_sub_eq_neg_pos hid hcube

/-- Concrete exact deficit checks for c = 5, 6, 8, 10 (matching verify_zero_float.py). -/
theorem hc_concrete_witnesses :
    (2 * (3 * 5 - 4 * 1) * (3 * 5 - 4 * 1) = (242 : Int) ∧ (5 - 2) * (5 + 4) * (5 + 4) = (243 : Int)) ∧
    (2 * (3 * 6 - 4 * 1) * (3 * 6 - 4 * 1) = (392 : Int) ∧ (6 - 2) * (6 + 4) * (6 + 4) = (400 : Int)) ∧
    (2 * (3 * 8 - 4 * 1) * (3 * 8 - 4 * 1) = (800 : Int) ∧ (8 - 2) * (8 + 4) * (8 + 4) = (864 : Int)) ∧
    (2 * (3 * 10 - 4 * 1) * (3 * 10 - 4 * 1) = (1352 : Int) ∧ (10 - 2) * (10 + 4) * (10 + 4) = (1568 : Int)) := by
  decide

-- ==========================================================================
-- 3. Universal rational witness for the harmonic mean h_harm(t) = 2t/(t+1)
--    h_harm(1/r)*h_harm(r) = 4r/(r+1)^2 < 1 for EVERY rational r = a/b > 1.
-- ==========================================================================

/-- Universal algebraic identity: (a + b)^2 - 4ab = (a - b)^2. -/
theorem harmonic_gap_identity (a b : Int) :
    (a + b) * (a + b) - 4 * a * b = (a - b) * (a - b) := by
  let lhs : PExpr := .sub (.mul (.add .v0 .v1) (.add .v0 .v1)) (.mul (.mul (.const 4) .v0) .v1)
  let rhs : PExpr := .mul (.sub .v0 .v1) (.sub .v0 .v1)
  exact poly_reflect a b 0 0 lhs rhs (by decide)

/-- Universal strict violation h_harm(1/r)*h_harm(r) < 1 for ALL r = a/b > 1. -/
theorem harmonic_witness_strict_rat (a b : Int) (hgt : b < a) :
    4 * a * b < (a + b) * (a + b) := by
  have hid := harmonic_gap_identity a b
  have hpos : 0 < a - b := int_sub_pos_of_lt hgt
  have hsq : 0 < (a - b) * (a - b) := Int.mul_pos hpos hpos
  have hneg : 4 * a * b - (a + b) * (a + b) = -((a - b) * (a - b)) := by
    rw [← hid, Int.neg_sub]
  exact int_lt_of_sub_eq_neg_pos hneg hsq

-- ==========================================================================
-- 4. Flag dimension duality (Poincare-dual Schubert dimensions for Lemma B)
-- ==========================================================================

/-- Complementary flag dimensions sum to n + 1, forcing dim(E_r cap F_r) >= 1. -/
theorem flag_dim_sum (n i : Nat) (hin : i ≤ n) :
    (n - i + 1) + i = n + 1 := by
  omega

/-- Strict index separation i_{m-1} < i_m forces dim(E_m) + dim(F_{m-1}) <= n,
    so E_m cap F_{m-1} = {0} for transverse flags. -/
theorem flag_transverse_disjoint (n im1 im : Nat) (h1 : im1 < im) (h2 : im ≤ n) :
    (n - im + 1) + im1 ≤ n := by
  omega

-- ==========================================================================
-- 5. Unimodal partial-sum clipping lemma (core discrete step of Theorem 3)
-- ==========================================================================

/-- Sum of the first m entries of a list of integers. -/
def prefixSum : Nat → List Int → Int
  | 0, _ => 0
  | _, [] => 0
  | m + 1, x :: xs => x + prefixSum m xs

/-- Positive part clip: max(x, 0). -/
def clipPos (x : Int) : Int :=
  if 0 ≤ x then x else 0

/-- Predicate: every entry of a list is nonnegative. -/
def AllNonneg : List Int → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ AllNonneg xs

/-- Predicate: a list is nonincreasing. -/
def Noninc : List Int → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => y ≤ x ∧ Noninc (y :: xs)

private theorem le_clipPos (x : Int) : x ≤ clipPos x := by
  unfold clipPos
  match h : decide (0 ≤ x) with
  | true =>
    have hx : 0 ≤ x := of_decide_eq_true h
    rw [ite_eq_left hx]
    exact Int.le_refl x
  | false =>
    have hnot : ¬ (0 ≤ x) := of_decide_eq_false h
    rw [ite_eq_right hnot]
    exact Int.le_of_lt (Int.lt_of_not_ge hnot)

private theorem clipPos_eq_zero_of_nonpos {x : Int} (hx : x ≤ 0) : clipPos x = 0 := by
  unfold clipPos
  match h : decide (0 ≤ x) with
  | true =>
    have hx' : 0 ≤ x := of_decide_eq_true h
    rw [ite_eq_left hx']
    exact Int.le_antisymm hx hx'
  | false =>
    have hnot : ¬ (0 ≤ x) := of_decide_eq_false h
    rw [ite_eq_right hnot]

/-- Helper: if all entries of a list are <= 0, its prefix sum is <= 0. -/
private theorem prefixSum_nonpos_of_head_nonpos :
    ∀ (v : List Int) (m : Nat), Noninc v → (∀ x, v.head? = some x → x ≤ 0) →
      prefixSum m v ≤ 0
  | [], m, _, _ => by
      cases m <;> exact Int.le_refl 0
  | [x], m, _, hhead => by
      have hx : x ≤ 0 := hhead x rfl
      cases m with
      | zero => exact Int.le_refl 0
      | succ k =>
        cases k with
        | zero =>
          simp only [prefixSum, Int.add_zero]
          exact hx
        | succ _ =>
          simp only [prefixSum, Int.add_zero]
          exact hx
  | x :: y :: xs, m, hni, hhead => by
      have hx : x ≤ 0 := hhead x rfl
      have hy : y ≤ x := hni.1
      have hy0 : y ≤ 0 := Int.le_trans hy hx
      cases m with
      | zero => exact Int.le_refl 0
      | succ k =>
        simp only [prefixSum]
        have ih := prefixSum_nonpos_of_head_nonpos (y :: xs) k hni.2
          (by intro z hz; injection hz with h; rw [← h]; exact hy0)
        have hsum := Int.add_le_add hx ih
        rw [Int.zero_add] at hsum
        exact hsum

/-- Prefix sum of a nonnegative list is monotone in the prefix length. -/
theorem prefixSum_mono_of_nonneg :
    ∀ (u : List Int) (m k : Nat), AllNonneg u → m ≤ k →
      prefixSum m u ≤ prefixSum k u
  | [], m, k, _, _ => by
      cases m <;> cases k <;> exact Int.le_refl 0
  | x :: xs, 0, 0, _, _ => Int.le_refl 0
  | x :: xs, 0, k + 1, hnn, _ => by
      simp only [prefixSum]
      have h0 : prefixSum 0 xs ≤ prefixSum k xs :=
        prefixSum_mono_of_nonneg xs 0 k hnn.2 (Nat.zero_le k)
      simp only [prefixSum] at h0
      exact int_add_nonneg hnn.1 h0
  | x :: xs, m + 1, k + 1, hnn, hle => by
      simp only [prefixSum]
      have ih := prefixSum_mono_of_nonneg xs m k hnn.2 (Nat.le_of_succ_le_succ hle)
      exact Int.add_le_add_left ih x

/-- Clipping a nonincreasing list at 0 yields 0 once the head is <= 0. -/
theorem prefixSum_clip_eq_of_head_nonpos :
    ∀ (v : List Int) (m : Nat), Noninc v → (∀ x, v.head? = some x → x ≤ 0) →
      prefixSum m (v.map clipPos) = 0
  | [], m, _, _ => by
      cases m <;> rfl
  | [x], m, _, hhead => by
      have hcx : clipPos x = 0 := clipPos_eq_zero_of_nonpos (hhead x rfl)
      cases m with
      | zero => rfl
      | succ k =>
        cases k <;> simp only [List.map_cons, List.map_nil, prefixSum, hcx, Int.add_zero]
  | x :: y :: xs, m, hni, hhead => by
      have hx : x ≤ 0 := hhead x rfl
      have hy0 : y ≤ 0 := Int.le_trans hni.1 hx
      have hcx : clipPos x = 0 := clipPos_eq_zero_of_nonpos hx
      cases m with
      | zero => rfl
      | succ k =>
        simp only [List.map_cons, prefixSum, hcx, Int.zero_add]
        have ih := prefixSum_clip_eq_of_head_nonpos (y :: xs) k hni.2
          (by intro z hz; injection hz with h; rw [← h]; exact hy0)
        simp only [List.map_cons] at ih
        exact ih

/-- For any list v, clipping at 0 never decreases any prefix sum. -/
private theorem prefixSum_le_clip :
    ∀ (v : List Int) (m : Nat), prefixSum m v ≤ prefixSum m (v.map clipPos)
  | [], m => by cases m <;> exact Int.le_refl 0
  | x :: xs, 0 => Int.le_refl 0
  | x :: xs, m + 1 => by
      simp only [List.map_cons, prefixSum]
      exact Int.add_le_add (le_clipPos x) (prefixSum_le_clip xs m)

/-- Unimodal partial-sum clipping preservation: for nonnegative u and nonincreasing v
    with prefixSum r u <= prefixSum r v for all r <= p, clipping v at 0 preserves
    every prefix inequality m <= p. -/
theorem unimodal_clip_partial_sums :
    ∀ (u v : List Int) (p : Nat),
      AllNonneg u →
      Noninc v →
      (∀ r, r ≤ p → prefixSum r u ≤ prefixSum r v) →
      (∀ m, m ≤ p → prefixSum m u ≤ prefixSum m (v.map clipPos)) := by
  intro u v p _ _ hdom m hm
  exact Int.le_trans (hdom m hm) (prefixSum_le_clip v m)

/-- Tail dominance after clipping: once all entries of v from index m onward are <= 0,
    prefixSum p v <= prefixSum m (v.map clipPos) for every m <= p. -/
theorem unimodal_clip_ge_full :
    ∀ (v : List Int) (m p : Nat),
      Noninc v →
      (∀ x, (v.drop m).head? = some x → x ≤ 0) →
      m ≤ p →
      prefixSum p v ≤ prefixSum m (v.map clipPos) := by
  intro v
  induction v with
  | nil =>
    intro m p _ _ _
    cases m <;> cases p <;> exact Int.le_refl 0
  | cons x xs ih =>
    intro m p hni hdrop hle
    cases m with
    | zero =>
      simp only [List.drop_zero] at hdrop
      have hnp := prefixSum_nonpos_of_head_nonpos (x :: xs) p hni hdrop
      exact hnp
    | succ m' =>
      cases p with
      | zero => exact absurd hle (Nat.not_succ_le_zero m')
      | succ p' =>
        simp only [List.map_cons, prefixSum]
        have hni' : Noninc xs := by
          cases xs with
          | nil => trivial
          | cons y ys => exact hni.2
        have hdrop' : ∀ z, (xs.drop m').head? = some z → z ≤ 0 := by
          intro z hz
          apply hdrop z
          simp only [List.drop_succ_cons]
          exact hz
        have hsub := ih m' p' hni' hdrop' (Nat.le_of_succ_le_succ hle)
        exact Int.add_le_add (le_clipPos x) hsub

-- ==========================================================================
-- 6. Concavity sign of psi_p(r) = h(r^{-1/p})^{-p} for derived anti-norms:
--    g'(x)(g'(x) - 1) - (1/p) * g''(x) <= 0
--    whenever 0 <= g' <= 1, g'' >= 0, and p > 0.
-- ==========================================================================

/-- Cleared-denominator nonpositivity of g'(g' - 1) - g''/p for ALL rational
    g' = a/b in [0, 1], g'' = c/d >= 0, and p = e/f > 0. -/
theorem diag_psi_second_deriv_nonpos
    (a b c d e f : Int)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hc0 : 0 ≤ c) :
    a * (a - b) * d * e - c * f * b * b ≤ 0 := by
  have hterm1 : 0 ≤ a * (b - a) * d * e :=
    Int.mul_nonneg
      (Int.mul_nonneg
        (Int.mul_nonneg ha0 (int_sub_nonneg_of_le hab))
        (Int.le_of_lt hd))
      (Int.le_of_lt he)
  have hterm2 : 0 ≤ c * f * (b * b) :=
    Int.mul_nonneg
      (Int.mul_nonneg hc0 (Int.le_of_lt hf))
      (int_sq_nonneg b)
  have hrewrite : a * (a - b) * d * e - c * f * b * b =
      -(a * (b - a) * d * e + c * f * (b * b)) := by
    rw [show a - b = -(b - a) from (Int.neg_sub b a).symm,
        Int.mul_neg, Int.neg_mul, Int.neg_mul,
        Int.sub_eq_add_neg, Int.neg_add, Int.mul_assoc (c * f) b b]
  exact int_le_of_eq_neg_nonneg hrewrite (int_add_nonneg hterm1 hterm2)

-- ==========================================================================
-- 7. Exact rational orthogonality of Q_2 and Q_3 and non-geodesic witness
--    for operator p-mean sigma_{2/3}: binom(3/2, 3) = -1/16 < 0.
-- ==========================================================================

/-- Exact orthogonality of 5*Q_2 = [[3, -4], [4, 3]]: (5 Q_2)^T (5 Q_2) = 25 I_2. -/
theorem ortho_Q2_exact :
    3 * 3 + 4 * 4 = (25 : Int) ∧
    3 * (-4) + 4 * 3 = (0 : Int) ∧
    (-4) * (-4) + 3 * 3 = (25 : Int) := by
  decide

/-- Exact orthogonality of 7*Q_3 = [[2, -3, 6], [3, 6, 2], [-6, 2, 3]]:
    (7 Q_3)^T (7 Q_3) = 49 I_3. -/
theorem ortho_Q3_exact :
    (2 * 2 + 3 * 3 + (-6) * (-6) = (49 : Int)) ∧
    ((-3) * (-3) + 6 * 6 + 2 * 2 = (49 : Int)) ∧
    (6 * 6 + 2 * 2 + 3 * 3 = (49 : Int)) ∧
    (2 * (-3) + 3 * 6 + (-6) * 2 = (0 : Int)) ∧
    (2 * 6 + 3 * 2 + (-6) * 3 = (0 : Int)) ∧
    ((-3) * 6 + 6 * 2 + 2 * 3 = (0 : Int)) := by
  decide

/-- Exact cleared-denominator generalized binomial coefficient for sigma_{2/3}:
    48 * binom(3/2, 3) = 3 * 1 * (-1) = -3 < 0 (i.e. binom(3/2, 3) = -1/16 < 0),
    certifying that sigma_{2/3} is not a geodesic mean. -/
theorem binom_non_geodesic_coeff :
    (3 : Int) * (3 - 2) * (3 - 4) = -3 ∧ (-3 : Int) < 0 := by
  decide

end BourinHiaiCert
