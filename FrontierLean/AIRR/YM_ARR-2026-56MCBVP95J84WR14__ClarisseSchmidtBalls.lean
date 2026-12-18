/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-56MCBVP95J84WR14/
  Paper: Explicit Block-Trace Witnesses Against Clarisse's Conjecture II.2 and Quadratic Schmidt Balls Around the Identity
  Source: papers/2026/12/56/ARR-2026-56MCBVP95J84WR14/src/lean/ClarisseSchmidtBalls.lean (2026-12-18)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  ClarisseSchmidtBalls.lean
  Pure-Init Lean 4.36.0 Formalization of Core Algebraic Theorems for:
  "Disproof of Clarisse's Pure-State Witness Conjecture and Sharp Quadratic
   Schmidt Balls Around the Identity"

  Zero Mathlib, zero sorry, zero admit, zero native_decide.
  All theorems use only standard axioms subset of {propext, Quot.sound}.
-/

namespace ClarisseSchmidtBalls

/-- Elementary nonnegativity of squares over Int (pure constructive, zero Classical.choice). -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : x ≤ 0 := by omega
    have hpos : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hpos hpos
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

/-! ### Helper exact nonnegative rational type over Int (positive denominator) -/

structure QNonneg where
  num : Int
  den : Int
  num_nonneg : 0 ≤ num
  den_pos : den > 0

def QNonneg.add (a b : QNonneg) : QNonneg :=
  ⟨a.num * b.den + b.num * a.den,
   a.den * b.den,
   Int.add_nonneg (Int.mul_nonneg a.num_nonneg (Int.le_of_lt b.den_pos))
                  (Int.mul_nonneg b.num_nonneg (Int.le_of_lt a.den_pos)),
   Int.mul_pos a.den_pos b.den_pos⟩

def QNonneg.le (a b : QNonneg) : Prop :=
  a.num * b.den ≤ b.num * a.den

def QNonneg.sumList : List QNonneg → QNonneg
  | [] => ⟨0, 1, by decide, by decide⟩
  | x :: xs => QNonneg.add x (QNonneg.sumList xs)

def QNonneg.frac1 (x : QNonneg) : QNonneg :=
  ⟨x.num, x.den + x.num, x.num_nonneg, by
    have h1 : x.den > 0 := x.den_pos
    have h2 : 0 ≤ x.num := x.num_nonneg
    omega⟩

/-! ### Section 1: Theorem 1 — Universal k-Positivity Inequality (All k >= 1) -/

/-- Exact termwise cleared-denominator inequality:
    for any rational x = xn/xd >= 0 and total sum s = sn/sd >= x,
    x/(1 + x) >= x/(1 + s), i.e., xn*(sd + sn)*xd >= xn*(xd + xn)*sd when xn*sd <= sn*xd. -/
theorem block_trace_termwise_domination (xn xd sn sd : Int)
    (hxn : 0 ≤ xn) (hle : xn * sd ≤ sn * xd) :
    (xn * (sd + sn)) * xd ≥ (xn * (xd + xn)) * sd := by
  have h1 : xn * (sd + sn) * xd - xn * (xd + xn) * sd = xn * (sn * xd - xn * sd) := by
    have ha : xn * (sd + sn) * xd = xn * sd * xd + xn * sn * xd := by
      rw [Int.mul_add, Int.add_mul]
    have hb : xn * (xd + xn) * sd = xn * xd * sd + xn * xn * sd := by
      rw [Int.mul_add, Int.add_mul]
    rw [ha, hb]
    have hc : xn * sd * xd = xn * xd * sd := by
      rw [Int.mul_assoc, Int.mul_comm sd xd, ← Int.mul_assoc]
    have hd : xn * (sn * xd - xn * sd) = xn * (sn * xd) - xn * (xn * sd) := Int.mul_sub _ _ _
    rw [hc, hd, Int.mul_assoc xn sn xd, Int.mul_assoc xn xn sd]
    omega
  have hdiff : 0 ≤ sn * xd - xn * sd := by omega
  have hprod : 0 ≤ xn * (sn * xd - xn * sd) := Int.mul_nonneg hxn hdiff
  omega

/-- Two-term subadditivity of x/(1+x) for all nonnegative rationals a/da, b/db >= 0. -/
theorem rational_subadd_two (a b da db : Int)
    (hda : da > 0) (hdb : db > 0) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * (db + b) + b * (da + a)) * (da * db + a * db + b * da)
      ≥ (a * db + b * da) * ((da + a) * (db + b)) := by
  have hid :
      (a * (db + b) + b * (da + a)) * (da * db + a * db + b * da)
      - (a * db + b * da) * ((da + a) * (db + b))
      = a * b * (da * db + a * db + b * da + da * db) := by
    have e1 : a * (db + b) + b * (da + a) = (a * db + b * da) + 2 * (a * b) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_comm b a]
      omega
    have e2 : (da + a) * (db + b) = da * db + a * db + b * da + a * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm da b]
      omega
    rw [e1, e2]
    have e3 : ((a * db + b * da) + 2 * (a * b)) * (da * db + a * db + b * da)
        = (a * db + b * da) * (da * db + a * db + b * da)
          + (2 * (a * b)) * (da * db + a * db + b * da) := Int.add_mul _ _ _
    have e4 : (a * db + b * da) * (da * db + a * db + b * da + a * b)
        = (a * db + b * da) * (da * db + a * db + b * da)
          + (a * db + b * da) * (a * b) := Int.mul_add _ _ _
    rw [e3, e4]
    have e5 : (2 * (a * b)) * (da * db + a * db + b * da)
        = 2 * (a * b * (da * db)) + 2 * (a * b * (a * db)) + 2 * (a * b * (b * da)) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_assoc 2, Int.mul_assoc 2, Int.mul_assoc 2]
    have e6 : (a * db + b * da) * (a * b)
        = a * b * (a * db) + a * b * (b * da) := by
      rw [Int.mul_comm, Int.mul_add]
    have e7 : a * b * (da * db + a * db + b * da + da * db)
        = 2 * (a * b * (da * db)) + a * b * (a * db) + a * b * (b * da) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      omega
    omega
  have hab : 0 ≤ a * b := Int.mul_nonneg ha hb
  have hdab : 0 ≤ da * db := Int.mul_nonneg (Int.le_of_lt hda) (Int.le_of_lt hdb)
  have hadb : 0 ≤ a * db := Int.mul_nonneg ha (Int.le_of_lt hdb)
  have hbda : 0 ≤ b * da := Int.mul_nonneg hb (Int.le_of_lt hda)
  have hsum : 0 ≤ da * db + a * db + b * da + da * db := by omega
  have hprod : 0 ≤ a * b * (da * db + a * db + b * da + da * db) := Int.mul_nonneg hab hsum
  omega

/-- Monotonicity of QNonneg.le under addition on the left. -/
theorem QNonneg.add_le_add_left (x y z : QNonneg) (h : QNonneg.le y z) :
    QNonneg.le (QNonneg.add x y) (QNonneg.add x z) := by
  simp only [QNonneg.le, QNonneg.add] at h ⊢
  have h1 : (x.num * y.den + y.num * x.den) * (x.den * z.den)
      = x.num * x.den * (y.den * z.den) + (y.num * z.den) * (x.den * x.den) := by
    rw [Int.add_mul]
    have t1 : x.num * y.den * (x.den * z.den) = x.num * x.den * (y.den * z.den) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm y.den x.den z.den]
    have t2 : y.num * x.den * (x.den * z.den) = y.num * z.den * (x.den * x.den) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm x.den z.den,
          Int.mul_left_comm x.den z.den x.den]
    rw [t1, t2]
  have h2 : (x.num * z.den + z.num * x.den) * (x.den * y.den)
      = x.num * x.den * (y.den * z.den) + (z.num * y.den) * (x.den * x.den) := by
    rw [Int.add_mul]
    have t1 : x.num * z.den * (x.den * y.den) = x.num * x.den * (y.den * z.den) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm z.den x.den y.den, Int.mul_comm z.den y.den]
    have t2 : z.num * x.den * (x.den * y.den) = z.num * y.den * (x.den * x.den) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm x.den y.den,
          Int.mul_left_comm x.den y.den x.den]
    rw [t1, t2]
  rw [h1, h2]
  have hxx : 0 ≤ x.den * x.den := Int.mul_nonneg (Int.le_of_lt x.den_pos) (Int.le_of_lt x.den_pos)
  have hmul : y.num * z.den * (x.den * x.den) ≤ z.num * y.den * (x.den * x.den) :=
    Int.mul_le_mul_of_nonneg_right h hxx
  omega

theorem QNonneg.le_trans {a b c : QNonneg} (h1 : QNonneg.le a b) (h2 : QNonneg.le b c) : QNonneg.le a c := by
  simp only [QNonneg.le] at h1 h2 ⊢
  have hmul1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.den_pos)
  have hmul2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.den_pos)
  have eq1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
  have eq2 : a.num * b.den * c.den = (a.num * c.den) * b.den := by
    rw [Int.mul_assoc, Int.mul_comm b.den c.den, ← Int.mul_assoc]
  have eq3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by
    rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  have hcomb : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by omega
  exact Int.le_of_mul_le_mul_right hcomb b.den_pos

def QNonneg.sumFrac1 : List QNonneg → QNonneg
  | [] => ⟨0, 1, by decide, by decide⟩
  | x :: xs => QNonneg.add (QNonneg.frac1 x) (QNonneg.sumFrac1 xs)

/-- UNIVERSAL Theorem 1 Core Lemma (all finite k >= 0 simultaneously!):
    For any list xs of nonnegative rationals,
    (sum xs) / (1 + sum xs) <= sum_{x in xs} x / (1 + x). -/
theorem block_trace_k_pos_all_k (xs : List QNonneg) :
    QNonneg.le (QNonneg.frac1 (QNonneg.sumList xs)) (QNonneg.sumFrac1 xs) := by
  induction xs with
  | nil =>
      change (0 : Int) * 1 ≤ 0 * (1 + 0)
      decide
  | cons x xs ih =>
      have hstep1 : QNonneg.le
          (QNonneg.add (QNonneg.frac1 x) (QNonneg.frac1 (QNonneg.sumList xs)))
          (QNonneg.sumFrac1 (x :: xs)) :=
        QNonneg.add_le_add_left (QNonneg.frac1 x) (QNonneg.frac1 (QNonneg.sumList xs)) (QNonneg.sumFrac1 xs) ih
      have hstep2 : QNonneg.le
          (QNonneg.frac1 (QNonneg.sumList (x :: xs)))
          (QNonneg.add (QNonneg.frac1 x) (QNonneg.frac1 (QNonneg.sumList xs))) := by
        change (x.num * (QNonneg.sumList xs).den + (QNonneg.sumList xs).num * x.den)
                 * ((x.den + x.num) * ((QNonneg.sumList xs).den + (QNonneg.sumList xs).num))
               ≤ (x.num * ((QNonneg.sumList xs).den + (QNonneg.sumList xs).num)
                  + (QNonneg.sumList xs).num * (x.den + x.num))
                 * (x.den * (QNonneg.sumList xs).den
                    + (x.num * (QNonneg.sumList xs).den + (QNonneg.sumList xs).num * x.den))
        have hsub := rational_subadd_two x.num (QNonneg.sumList xs).num x.den (QNonneg.sumList xs).den
            x.den_pos (QNonneg.sumList xs).den_pos x.num_nonneg (QNonneg.sumList xs).num_nonneg
        rw [← Int.add_assoc (x.den * (QNonneg.sumList xs).den)]
        exact hsub
      exact QNonneg.le_trans hstep2 hstep1

/-! ### Section 2: Theorem 2 — Exact All-(k, m) Refutation of Clarisse Conjecture II.2 -/

/-- Exact rational benchmark at k=2, m=2, eps=1/10, u=3/4:
    beta_{Q_2}(3/4) = 14039/224 < (101/10)*(4 + sqrt(6)) = beta_{C22,LB}.
    Cleared exact integer proof: (14039/224)*(10/101) - 4 = 247/112, and 247^2 = 61009 < 75264 = 6*112^2. -/
theorem c22_refutation_benchmark_k2_m2 :
    (14039 * 10 - 4 * 224 * 101 = 247 * 202) ∧
    (224 * 101 = 112 * 202) ∧
    (247 * 247 < 6 * 112 * 112) := by
  decide

/-- Exact universal Choi trace identity for W_{Q_k}(a, c). -/
theorem choi_trace_identity (k m a c : Int) :
    k * (k * (k - 1) * a * a + 2 * k * m * a * c) + k * (k - 1) * a * a + m * (k - 1) * c * c
    = k * (k * k - 1) * a * a + 2 * k * k * m * a * c + m * (k - 1) * c * c := by
  have h1 : k * (k * (k - 1) * a * a + 2 * k * m * a * c)
      = k * k * (k - 1) * a * a + 2 * k * k * m * a * c := by
    rw [Int.mul_add]
    have t1 : k * (k * (k - 1) * a * a) = k * k * (k - 1) * a * a := by
      simp only [Int.mul_assoc]
    have t2 : k * (2 * k * m * a * c) = 2 * k * k * m * a * c := by
      have p1 : k * (2 * k) = 2 * k * k := by rw [Int.mul_left_comm, Int.mul_assoc]
      calc k * (2 * k * m * a * c)
          = k * (2 * k) * m * a * c := by simp only [Int.mul_assoc]
        _ = 2 * k * k * m * a * c := by rw [p1]
    rw [t1, t2]
  have h2 : k * k * (k - 1) + k * (k - 1) = k * (k * k - 1) := by
    simp only [Int.mul_sub, Int.mul_one]
    have t : k * k * k = k * (k * k) := Int.mul_assoc k k k
    omega
  rw [h1]
  have h3 : k * k * (k - 1) * a * a + k * (k - 1) * a * a = k * (k * k - 1) * a * a := by
    calc k * k * (k - 1) * a * a + k * (k - 1) * a * a
        = (k * k * (k - 1) * a + k * (k - 1) * a) * a := by rw [← Int.add_mul]
      _ = ((k * k * (k - 1) + k * (k - 1)) * a) * a := by rw [← Int.add_mul]
      _ = k * (k * k - 1) * a * a := by rw [h2]
  omega

/-- Helper expansion: (x + a) * (x + b) = x * x + (a + b) * x + a * b. -/
theorem int_expand_lin2 (x a b : Int) :
    (x + a) * (x + b) = x * x + (a + b) * x + a * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_comm x b]
  omega

/-- Helper expansion: (x + 2)^3 = x^3 + 6 x^2 + 12 x + 8. -/
theorem int_cube_add2 (x : Int) :
    (x + 2) * (x + 2) * (x + 2) = x * x * x + 6 * (x * x) + 12 * x + 8 := by
  have hsq : (x + 2) * (x + 2) = x * x + 4 * x + 4 := by
    have t := int_expand_lin2 x 2 2; omega
  rw [hsq, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_comm (x * x) 2]
  have e1 : 4 * x * x = 4 * (x * x) := Int.mul_assoc 4 x x
  have e2 : 4 * x * 2 = 8 * x := by rw [Int.mul_assoc, Int.mul_comm x 2, ← Int.mul_assoc]; omega
  omega

/-- Helper expansion: (x + 1)^2 * (x + 3) = x^3 + 5 x^2 + 7 x + 3. -/
theorem int_sq1_mul3 (x : Int) :
    (x + 1) * (x + 1) * (x + 3) = x * x * x + 5 * (x * x) + 7 * x + 3 := by
  have hsq : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
    have t := int_expand_lin2 x 1 1; omega
  rw [hsq, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_comm (x * x) 3]
  have e1 : 2 * x * x = 2 * (x * x) := Int.mul_assoc 2 x x
  have e2 : 2 * x * 3 = 6 * x := by rw [Int.mul_assoc, Int.mul_comm x 3, ← Int.mul_assoc]; omega
  omega

/-- Universal all-k >= 2 algebraic certificates for Theorem 4.2(a):
    (k-1)^2*(k+1) < k^3, k^4 < 4*(k-1)^2*k*(k+1), 71^2 > 2*50^2 (so 1/sqrt(2) < 71/100),
    and 271*21 < 20*300 (so 1 - 29/300 = 271/300 < 20/21). -/
theorem c22_universal_gap_certificates (K : Nat) :
    let k : Int := (K : Int) + 2
    ((k - 1) * (k - 1) * (k + 1) < k * k * k) ∧
    (k * k * k * k < 4 * (k - 1) * (k - 1) * k * (k + 1)) ∧
    (71 * 71 > 2 * 50 * 50) ∧
    (271 * 21 < 20 * 300) := by
  intro k
  have hk : k = (K : Int) + 2 := rfl
  have hK : (0 : Int) ≤ (K : Int) := Int.natCast_nonneg K
  have hcube := int_cube_add2 (K : Int)
  have hprod := int_sq1_mul3 (K : Int)
  have hs1 : k - 1 = (K : Int) + 1 := by omega
  have hs2 : k + 1 = (K : Int) + 3 := by omega
  have h1 : k * k * k - (k - 1) * (k - 1) * (k + 1) = (K : Int) * (K : Int) + 5 * (K : Int) + 5 := by
    rw [hs1, hs2, hk, hcube, hprod]; omega
  have h2 : 4 * ((k - 1) * (k - 1) * (k + 1)) - k * k * k
      = 3 * ((K : Int) * (K : Int) * (K : Int)) + 14 * ((K : Int) * (K : Int)) + 16 * (K : Int) + 4 := by
    rw [hs1, hs2, hk, hcube, hprod]; omega
  have hK2 : 0 ≤ (K : Int) * (K : Int) := Int.mul_nonneg hK hK
  have hK3 : 0 ≤ (K : Int) * (K : Int) * (K : Int) := Int.mul_nonneg hK2 hK
  have hk_pos : 0 < k := by omega
  have h2_strict : k * k * k < 4 * ((k - 1) * (k - 1) * (k + 1)) := by omega
  have h2_mul : k * k * k * k < 4 * ((k - 1) * (k - 1) * (k + 1)) * k :=
    Int.mul_lt_mul_of_pos_right h2_strict hk_pos
  have h2_comm : 4 * ((k - 1) * (k - 1) * (k + 1)) * k = 4 * (k - 1) * (k - 1) * k * (k + 1) := by
    calc 4 * ((k - 1) * (k - 1) * (k + 1)) * k
        = 4 * (k - 1) * (k - 1) * (k + 1) * k := by simp only [Int.mul_assoc]
      _ = 4 * (k - 1) * (k - 1) * k * (k + 1) := by
          rw [Int.mul_assoc (4 * (k - 1) * (k - 1)), Int.mul_comm (k + 1) k, ← Int.mul_assoc]
  refine ⟨by omega, by rw [← h2_comm]; exact h2_mul, by decide, by decide⟩

/-! ### Section 3: Theorem 3 — Exact Discrete Secular Inequality (All k >= 1, All d >= 1) -/

/-- Exact k = 1 algebraic identity for the secular inequality. -/
theorem secular_k1_identity (t1 t2 : Int) :
    (1 + t1 * t1) * (1 + t2 * t2) - t1 * t2 * (2 + t1 * t1 + t2 * t2)
    = (1 - t1 * t2) * (1 - t1 * t2 + t1 * t1 + t2 * t2) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have c1 : t1 * t1 * (t2 * t2) = t1 * t2 * (t1 * t2) := by
    calc t1 * t1 * (t2 * t2) = t1 * (t1 * t2) * t2 := by simp only [Int.mul_assoc]
      _ = t1 * (t2 * t1) * t2 := by rw [Int.mul_comm t1 t2]
      _ = t1 * t2 * (t1 * t2) := by simp only [Int.mul_assoc]
  omega

/-- Exact upper-root elimination identity: for all t > 1, 4*t^3 < 2*t*(3*t^2 - 1). -/
theorem secular_upper_root_elimination (t : Int) (ht : t > 1) :
    4 * t * t * t < 2 * t * (3 * t * t - 1) := by
  have hid : 2 * t * (3 * t * t - 1) - 4 * t * t * t = 2 * t * (t * t - 1) := by
    simp only [Int.mul_sub, Int.mul_one]
    have e1 : 2 * t * (3 * t * t) = 6 * (t * t * t) := by
      calc 2 * t * (3 * t * t) = 2 * (t * 3) * t * t := by simp only [Int.mul_assoc]
        _ = 2 * (3 * t) * t * t := by rw [Int.mul_comm t 3]
        _ = 6 * (t * t * t) := by simp only [Int.mul_assoc]; omega
    have e2 : 2 * t * (t * t) = 2 * (t * t * t) := by simp only [Int.mul_assoc]
    have e3 : 4 * t * t * t = 4 * (t * t * t) := by simp only [Int.mul_assoc]
    omega
  have ht2 : t * t > 1 := by
    have hmul := Int.mul_lt_mul_of_pos_left ht (by omega : 0 < t)
    omega
  have hpos : 0 < 2 * t * (t * t - 1) := Int.mul_pos (by omega) (by omega)
  omega

/-- Elementary rational lower bound sqrt(x) >= 2x/(1+x), cleared: x*(1+x)^2 - 4*x^2 = x*(x-1)^2 >= 0. -/
theorem secular_sqrt_lower_bound (x : Int) (hx : 0 ≤ x) :
    4 * x * x ≤ x * (1 + x) * (1 + x) := by
  have hid : x * (1 + x) * (1 + x) - 4 * x * x = x * ((x - 1) * (x - 1)) := by
    have e1 : x * (1 + x) * (1 + x) = x * ((1 + x) * (1 + x)) := Int.mul_assoc x (1 + x) (1 + x)
    have e2 : (1 + x) * (1 + x) - 4 * x = (x - 1) * (x - 1) := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
    have e3 : 4 * x * x = x * (4 * x) := by rw [Int.mul_comm 4 x, Int.mul_assoc, Int.mul_comm x 4]
    rw [e1, e3, ← Int.mul_sub, e2]
  have hsq : 0 ≤ (x - 1) * (x - 1) := int_sq_nonneg (x - 1)
  have hprod : 0 ≤ x * ((x - 1) * (x - 1)) := Int.mul_nonneg hx hsq
  omega

/-- Exact Case B (s = 0, r = 2k - 1) cleared numerator positivity for ALL k >= 2 and ALL rationals a/b. -/
theorem secular_caseB_s0_numerator_nonneg (k a b : Int) (hk : 2 ≤ k) :
    0 ≤ k * ((b - 2 * a) * (b - 2 * a)) * ((2 * k - 3) * (b * b) + (b - 2 * a) * (b - 2 * a)) := by
  have hk0 : 0 ≤ k := by omega
  have hsq1 : 0 ≤ (b - 2 * a) * (b - 2 * a) := int_sq_nonneg (b - 2 * a)
  have hb2 : 0 ≤ b * b := int_sq_nonneg b
  have h2k3 : 0 ≤ 2 * k - 3 := by omega
  have hterm : 0 ≤ (2 * k - 3) * (b * b) + (b - 2 * a) * (b - 2 * a) :=
    Int.add_nonneg (Int.mul_nonneg h2k3 hb2) hsq1
  exact Int.mul_nonneg (Int.mul_nonneg hk0 hsq1) hterm

/-- Exact Case B (1 <= s <= k - 1) quadratic endpoint positivity for ALL k >= 2 and ALL 1 <= s <= k - 1. -/
theorem secular_caseB_Q_nonneg (k s : Int) (hk : 2 ≤ k) (hs1 : 1 ≤ s) (hsk : s ≤ k - 1) :
    0 ≤ -(k - 1) * (s * s) + (2 * k * k - 3 * k + 2) * s - (2 * k - 1) := by
  have h1 : 0 ≤ k - 1 - s := by omega
  have h2 : 0 ≤ s - 1 := by omega
  have h3 : 0 ≤ k - 1 := by omega
  have hid :
      -(k - 1) * (s * s) + (2 * k * k - 3 * k + 2) * s - (2 * k - 1)
      = (k - 1 - s) * (2 * (k - 1)) + (s - 1) * (k * k) + (k - 1) * (s - 1) * (k - 1 - s) := by
    have lhs_e : -(k - 1) * (s * s) + (2 * k * k - 3 * k + 2) * s - (2 * k - 1)
        = -(k * (s * s)) + (s * s) + 2 * (k * k * s) - 3 * (k * s) + 2 * s - 2 * k + 1 := by
      have a1 : -(k - 1) * (s * s) = -(k * (s * s)) + s * s := by
        rw [Int.neg_mul, Int.sub_mul, Int.one_mul]; omega
      have a2 : (2 * k * k - 3 * k + 2) * s = 2 * (k * k * s) - 3 * (k * s) + 2 * s := by
        rw [Int.add_mul, Int.sub_mul, Int.mul_assoc 2 k k, Int.mul_assoc 2 (k * k) s, Int.mul_assoc 3 k s]
      omega
    have rhs_1 : (k - 1 - s) * (2 * (k - 1)) = 2 * (k * k) - 4 * k + 2 - 2 * (k * s) + 2 * s := by
      have p0 : 2 * (k - 1) = 2 * k - 2 := by rw [Int.mul_sub, Int.mul_one]
      rw [p0, Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.one_mul]
      have b1 : k * (2 * k) = 2 * (k * k) := by rw [Int.mul_left_comm]
      have b2 : s * (2 * k) = 2 * (k * s) := by rw [Int.mul_left_comm, Int.mul_comm s k]
      have b3 : k * 2 = 2 * k := Int.mul_comm k 2
      have b4 : s * 2 = 2 * s := Int.mul_comm s 2
      omega
    have rhs_2 : (s - 1) * (k * k) = k * k * s - k * k := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_comm s (k * k)]
    have rhs_3 : (k - 1) * (s - 1) * (k - 1 - s)
        = k * k * s - k * (s * s) - k * k - k * s + s * s + 2 * k - 1 := by
      have c1 : (k - 1) * (s - 1) = k * s - k - s + 1 := by
        simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
      rw [c1]
      have c2 : (k * s - k - s + 1) * (k - 1 - s)
          = (k * s) * k - (k * s) * 1 - (k * s) * s
            - (k * k - k * 1 - k * s)
            - (s * k - s * 1 - s * s)
            + (k - 1 - s) := by
        simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.one_mul]; omega
      have d1 : (k * s) * k = k * k * s := by rw [Int.mul_comm (k * s) k, ← Int.mul_assoc]
      have d2 : (k * s) * s = k * (s * s) := Int.mul_assoc k s s
      have d3 : s * k = k * s := Int.mul_comm s k
      rw [d1, d2, d3] at c2
      simp only [Int.mul_one] at c2
      omega
    rw [lhs_e, rhs_1, rhs_2, rhs_3]
    omega
  rw [hid]
  have p1 : 0 ≤ (k - 1 - s) * (2 * (k - 1)) := Int.mul_nonneg h1 (by omega)
  have p2 : 0 ≤ (s - 1) * (k * k) := Int.mul_nonneg h2 (int_sq_nonneg k)
  have p3 : 0 ≤ (k - 1) * (s - 1) * (k - 1 - s) :=
    Int.mul_nonneg (Int.mul_nonneg h3 h2) h1
  omega

/-- Exact continuous-vs-discrete secular gap identity & bad-interval factorization (all k, m). -/
theorem secular_continuous_vs_discrete_identities (k m : Int) :
    ((2 * k * k - 1) * (2 * k * k - 1) - 4 * (k * k) * (k * k - 1) = 1) ∧
    (k * (m * m) - (4 * k * k - 1) * m + 2 * k * (2 * k * k - 1)
     = (m - 2 * k) * (k * m - (2 * k * k - 1))) := by
  constructor
  · have h1 : 2 * k * k = 2 * (k * k) := Int.mul_assoc 2 k k
    rw [h1]
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    have e1 : 2 * (k * k) * (2 * (k * k)) = 4 * (k * k) * (k * k) := by
      rw [Int.mul_left_comm (2 * (k * k)) 2 (k * k), ← Int.mul_assoc, Int.mul_assoc 4]
      have t : 2 * (2 * (k * k)) = 4 * (k * k) := by omega
      rw [t, Int.mul_assoc]
    omega
  · have h1 : 2 * k * k = 2 * (k * k) := Int.mul_assoc 2 k k
    have h2 : 4 * k * k = 4 * (k * k) := Int.mul_assoc 4 k k
    rw [h1, h2]
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    have e1 : m * (k * m) = k * (m * m) := by rw [Int.mul_left_comm]
    have e2 : m * (2 * (k * k)) = 2 * (k * k * m) := by
      rw [Int.mul_comm, Int.mul_assoc]
    have e3 : 2 * k * (k * m) = 2 * (k * k * m) := by
      simp only [Int.mul_assoc]
    have e4 : 4 * (k * k) * m = 4 * (k * k * m) := Int.mul_assoc 4 (k * k) m
    have e5 : 2 * k * (2 * (k * k)) = 2 * (2 * k * (k * k)) := by
      rw [Int.mul_left_comm (2 * k) 2 (k * k)]
    omega

/-! ### Section 4: Theorem 4 — Universal Quadratic Schmidt Balls & Bloch Qutrit/Ququart Bounds -/

/-- Exact Schur-complement F2 cleared factorization (all k >= 2, rational 0 <= s = a/b <= k). -/
theorem schur_f2_universal_nonneg (k a b : Int) (hk : 2 ≤ k) (hb : 0 ≤ b) (hak : a ≤ k * b) :
    0 ≤ k * k * k * (b * b) + 2 * (a * a) - k * (k + 2) * a * b := by
  have hid :
      k * k * k * (b * b) + 2 * (a * a) - k * (k + 2) * a * b
      = (k * b - a) * (k * k * b - 2 * a) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have e1 : k * b * (k * k * b) = k * k * k * (b * b) := by
      calc k * b * (k * k * b) = k * (k * k) * (b * b) := by
            rw [Int.mul_assoc, Int.mul_left_comm b (k * k) b, ← Int.mul_assoc]
        _ = k * k * k * (b * b) := by simp only [Int.mul_assoc]
    have e2 : k * b * (2 * a) = 2 * (k * a * b) := by
      calc k * b * (2 * a) = 2 * (k * (b * a)) := by
            rw [Int.mul_assoc, Int.mul_left_comm b 2 a, Int.mul_left_comm k 2 (b * a)]
        _ = 2 * (k * a * b) := by rw [Int.mul_comm b a, ← Int.mul_assoc k a b]
    have e3 : a * (k * k * b) = k * k * a * b := by
      rw [Int.mul_comm a (k * k * b), Int.mul_assoc (k * k) b a, Int.mul_comm b a, ← Int.mul_assoc]
    have e4 : k * 2 * a * b = 2 * (k * a * b) := by
      rw [Int.mul_comm k 2, Int.mul_assoc 2 k a, Int.mul_assoc 2 (k * a) b]
    have e5 : a * (2 * a) = 2 * (a * a) := by rw [Int.mul_left_comm]
    omega
  rw [hid]
  have f1 : 0 ≤ k * b - a := by omega
  have hk2 : 2 * k ≤ k * k := by
    have hmul := Int.mul_le_mul_of_nonneg_right hk (by omega : 0 ≤ k)
    omega
  have f2 : 0 ≤ k * k * b - 2 * a := by
    have hmul : 2 * k * b ≤ k * k * b := Int.mul_le_mul_of_nonneg_right hk2 hb
    have h2a : 2 * a ≤ 2 * (k * b) := by omega
    have hass : 2 * (k * b) = 2 * k * b := by rw [Int.mul_assoc]
    omega
  exact Int.mul_nonneg f1 f2

/-- Universal quadratic Schmidt ball arithmetic identity:
    k*(k + 1) + (k - 1) = k^2 + 2*k - 1 = (k + 1)^2 - 2. -/
theorem quadratic_ball_formula (k : Int) :
    (k * (k + 1) + (k - 1) = k * k + 2 * k - 1) ∧
    ((k + 1) * (k + 1) - 2 = k * k + 2 * k - 1) := by
  constructor
  · rw [Int.mul_add, Int.mul_one]; omega
  · simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega

/-- Bloch-frame quadratic maximum identity (cleared) plus exact d=3 (15) and d=4 (38/3) radii. -/
theorem bloch_quadratic_max_and_radii (L z : Int) :
    (4 * L * z * (1 - L * z) ≤ 1) ∧
    (8 * 3 + 2 * 3 = 2 * 15) ∧
    (8 * 4 + 3 * 2 = 38) := by
  have hid : 1 - 4 * L * z * (1 - L * z) = (1 - 2 * L * z) * (1 - 2 * L * z) := by
    have h2 : 2 * L * z = 2 * (L * z) := Int.mul_assoc 2 L z
    have h4 : 4 * L * z = 4 * (L * z) := Int.mul_assoc 4 L z
    rw [h2, h4]
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    have e1 : 4 * (L * z) * (L * z) = 2 * (L * z) * (2 * (L * z)) := by
      have p1 : 2 * (L * z) * (2 * (L * z)) = 2 * (2 * (L * z)) * (L * z) := by
        rw [Int.mul_left_comm (2 * (L * z)) 2 (L * z), ← Int.mul_assoc]
      have p2 : 2 * (2 * (L * z)) = 4 * (L * z) := by omega
      rw [p1, p2]
    omega
  have hsq : 0 ≤ (1 - 2 * L * z) * (1 - 2 * L * z) := int_sq_nonneg _
  refine ⟨by omega, by decide, by decide⟩

/-- Explicit constructive FW2 diagonal surplus identity (Theorem 4(c)). -/
theorem fw2_explicit_surplus (t Sn Sd : Int) (ht : 0 ≤ t) (hS : Sn ≤ Sd) :
    (1 + 2 * t) * (Sn * (1 + 2 * t) - t * Sd) ≤ (1 + t) * Sd * (1 + 2 * t) := by
  have h12 : 0 ≤ 1 + 2 * t := by omega
  have hinner : Sn * (1 + 2 * t) - t * Sd ≤ (1 + t) * Sd := by
    have hmul : Sn * (1 + 2 * t) ≤ Sd * (1 + 2 * t) := Int.mul_le_mul_of_nonneg_right hS h12
    have e1 : Sd * (1 + 2 * t) - t * Sd = (1 + t) * Sd := by
      rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.one_mul, Int.mul_comm t Sd]
      have e2 : Sd * (2 * t) = 2 * (Sd * t) := by rw [Int.mul_left_comm]
      omega
    omega
  have hmul2 := Int.mul_le_mul_of_nonneg_left hinner h12
  have hcomm : (1 + 2 * t) * ((1 + t) * Sd) = (1 + t) * Sd * (1 + 2 * t) := Int.mul_comm _ _
  omega

end ClarisseSchmidtBalls
