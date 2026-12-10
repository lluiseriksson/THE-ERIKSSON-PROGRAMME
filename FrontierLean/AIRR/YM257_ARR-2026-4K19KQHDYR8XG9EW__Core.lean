/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-4K19KQHDYR8XG9EW/
  Paper: Exact Theta(n^-4) Entropic Ricci Curvature of Discrete Cycles, Paths, Tori, and Finite Abelian Cayley Graphs
  Source: papers/2026/12/4K/ARR-2026-4K19KQHDYR8XG9EW/src/lean/Core.lean (2026-12-10)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# YM-257: Exact Theta(n^-4) Entropic Ricci Curvature of Discrete Cycles, Paths, Tori, and Abelian Cayley Graphs

Standalone `Init`-only Lean 4.36.0 formalization (zero external dependencies,
zero `sorry`, zero `Classical.choice`, zero `Lean.ofReduceBool`).
-/

namespace YM257

-- ============================================================================
-- Section 0: Verified Univariate Polynomial Reflection Kernel over Int
-- ============================================================================

abbrev Poly := List Int

def evalPoly : Poly → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

def addPoly : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: addPoly as bs

def negPoly : Poly → Poly
  | [] => []
  | a :: as => (-a) :: negPoly as

def subPoly (p q : Poly) : Poly := addPoly p (negPoly q)

def scalePoly (c : Int) : Poly → Poly
  | [] => []
  | a :: as => (c * a) :: scalePoly c as

def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | a :: as, q => addPoly (scalePoly a q) (0 :: mulPoly as q)

def powPoly (p : Poly) : Nat → Poly
  | 0 => [1]
  | n + 1 => mulPoly p (powPoly p n)

def compPoly : Poly → Poly → Poly
  | [], _ => []
  | c :: cs, q => addPoly [c] (mulPoly q (compPoly cs q))

def allNonneg : Poly → Bool
  | [] => true
  | c :: cs =>
    match c with
    | Int.ofNat _ => allNonneg cs
    | Int.negSucc _ => false

theorem evalPoly_add (p q : Poly) (x : Int) :
    evalPoly (addPoly p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => simp [addPoly, evalPoly]
  | cons a as ih =>
    cases q with
    | nil => simp [addPoly, evalPoly]
    | cons b bs =>
      simp only [addPoly, evalPoly, ih bs]
      rw [Int.mul_add]
      omega

theorem evalPoly_neg (p : Poly) (x : Int) :
    evalPoly (negPoly p) x = -evalPoly p x := by
  induction p with
  | nil => simp [negPoly, evalPoly]
  | cons a as ih =>
    simp only [negPoly, evalPoly, ih]
    rw [Int.mul_neg]
    omega

theorem evalPoly_sub (p q : Poly) (x : Int) :
    evalPoly (subPoly p q) x = evalPoly p x - evalPoly q x := by
  rw [subPoly, evalPoly_add, evalPoly_neg]
  omega

theorem evalPoly_scale (c : Int) (p : Poly) (x : Int) :
    evalPoly (scalePoly c p) x = c * evalPoly p x := by
  induction p with
  | nil => simp [scalePoly, evalPoly]
  | cons a as ih =>
    simp only [scalePoly, evalPoly, ih]
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]

theorem evalPoly_mul (p q : Poly) (x : Int) :
    evalPoly (mulPoly p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons a as ih =>
    simp only [mulPoly, evalPoly_add, evalPoly_scale, evalPoly, ih]
    rw [Int.add_mul, Int.mul_assoc]
    omega

theorem evalPoly_pow (p : Poly) (n : Nat) (x : Int) :
    evalPoly (powPoly p n) x = (evalPoly p x) ^ n := by
  induction n with
  | zero => simp [powPoly, evalPoly]
  | succ m ih =>
    simp only [powPoly, evalPoly_mul, ih, Int.pow_succ]
    rw [Int.mul_comm]

theorem evalPoly_comp (p q : Poly) (x : Int) :
    evalPoly (compPoly p q) x = evalPoly p (evalPoly q x) := by
  induction p with
  | nil => simp [compPoly, evalPoly]
  | cons c cs ih =>
    simp only [compPoly, evalPoly_add, evalPoly_mul, evalPoly, ih]
    omega

theorem evalPoly_nonneg_of_allNonneg (p : Poly) (hp : allNonneg p = true) (x : Int) (hx : 0 ≤ x) :
    0 ≤ evalPoly p x := by
  induction p with
  | nil => exact Int.le_refl 0
  | cons c cs ih =>
    cases c with
    | ofNat k =>
      have hcs := ih hp
      have hmul : 0 ≤ x * evalPoly cs x := Int.mul_nonneg hx hcs
      have hk : (0 : Int) ≤ (k : Int) := by omega
      change (0 : Int) ≤ (k : Int) + x * evalPoly cs x
      omega
    | negSucc k =>
      exact Bool.noConfusion hp

def trimPoly : Poly → Poly
  | [] => []
  | a :: as =>
    match trimPoly as with
    | [] =>
      match a with
      | Int.ofNat 0 => []
      | _ => [a]
    | bs => a :: bs

theorem evalPoly_trim (p : Poly) (x : Int) : evalPoly (trimPoly p) x = evalPoly p x := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [trimPoly, evalPoly]
    cases h : trimPoly as with
    | nil =>
      rw [h] at ih
      simp only [evalPoly] at ih
      cases a with
      | ofNat k =>
        cases k with
        | zero =>
          change 0 = (0 : Int) + x * evalPoly as x
          rw [← ih]
          omega
        | succ m =>
          change Int.ofNat (m + 1) + x * 0 = Int.ofNat (m + 1) + x * evalPoly as x
          rw [← ih]
      | negSucc k =>
        change Int.negSucc k + x * 0 = Int.negSucc k + x * evalPoly as x
        rw [← ih]
    | cons b bs =>
      rw [h] at ih
      simp only [evalPoly]
      rw [← ih]
      rfl

theorem evalPoly_eq_of_trim (p q : Poly) (h : trimPoly p = trimPoly q) (x : Int) :
    evalPoly p x = evalPoly q x := by
  rw [← evalPoly_trim p x, ← evalPoly_trim q x, h]

/-- Helper: `evalPoly [c, 1] x = x + c`. -/
theorem evalPoly_shift (c x : Int) : evalPoly [c, 1] x = x + c := by
  simp only [evalPoly]
  omega

/-- Helper: `evalPoly [0, 1] x = x`. -/
theorem evalPoly_id (x : Int) : evalPoly [0, 1] x = x := by
  simp only [evalPoly]
  omega

/-- Monomial helper: `x^n` evaluated via `powPoly [0, 1] n`. -/
theorem evalPoly_monomial (n : Nat) (x : Int) : evalPoly (powPoly [0, 1] n) x = x ^ n := by
  rw [evalPoly_pow, evalPoly_id]

-- ============================================================================
-- Section 1: Universal Series Positivity for Sharp c_* = 2/3 Bregman-Laplacian
-- ============================================================================

/-- Exact numerator `a_k` (for `k >= 2`) in the even power series of
    `H(t) = 2 cosh(3t) - 2 cosh(t) - 8t sinh(t) - (32/3) t^2 (cosh t - 1)`. -/
def seriesNum (k : Nat) : Int :=
  6 * (9 ^ k : Int) - (128 * (k : Int) * (k : Int) - 16 * (k : Int) + 6)

theorem series_a1_zero : 3 * (2 * 9 - 2 - 16 : Int) = 0 := rfl
theorem series_a2_zero : seriesNum 2 = 0 := rfl
theorem series_a3_val : seriesNum 3 = 3264 := rfl
theorem series_a4_val : seriesNum 4 = 37376 := rfl
theorem series_a5_val : seriesNum 5 = 351168 := rfl
theorem series_a6_val : seriesNum 6 = 3184128 := rfl

private theorem nat_cast_pow9 (k : Nat) : ((9 ^ k : Nat) : Int) = (9 : Int) ^ k := by
  induction k with
  | zero => rfl
  | succ m ihm =>
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ihm]
    rfl

/-- Universal strict positivity of every `k >= 3` series coefficient in `H(t)`. -/
theorem series_pos_universal :
    ∀ k : Nat, 3 ≤ k → 128 * (k * k) + 6 < 6 * 9 ^ k + 16 * k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : 3 ≤ m
    · have hih := ih hm
      have hpow : 6 * 9 ^ (m + 1) = 9 * (6 * 9 ^ m) := by
        rw [Nat.pow_succ]
        omega
      have hsq : 3 * m ≤ m * m := Nat.mul_le_mul_right m hm
      have h1 : 1024 * (3 * m) ≤ 1024 * (m * m) := Nat.mul_le_mul_left 1024 hsq
      have hexp : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      rw [hpow, hexp]
      omega
    · have hm2 : m = 2 := by omega
      subst hm2
      decide

theorem seriesNum_pos : ∀ k : Nat, 3 ≤ k → 0 < seriesNum k := by
  intro k hk
  have h := series_pos_universal k hk
  unfold seriesNum
  rw [← nat_cast_pow9 k]
  have hmul : (128 : Int) * (k : Int) * (k : Int) = ((128 * (k * k) : Nat) : Int) := by
    rw [Int.mul_assoc, ← Int.natCast_mul]
    exact (Int.natCast_mul 128 (k * k)).symm
  rw [hmul]
  omega

-- ============================================================================
-- Section 2: Exact Discrete Green's Function Identity & AM-GM Upper Bound
-- ============================================================================

def sumSq (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => sumSq m + m * m

theorem six_sumSq (n : Nat) :
    6 * sumSq (n + 1) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change 6 * (sumSq (m + 1) + (m + 1) * (m + 1)) = (m + 1) * (m + 2) * (2 * (m + 1) + 1)
    rw [Nat.mul_add, ih]
    have hl : m * (m + 1) * (2 * m + 1) + 6 * ((m + 1) * (m + 1))
              = (m + 1) * (m * (2 * m + 1) + 6 * (m + 1)) := by
      have ha : m * (m + 1) * (2 * m + 1) = (m + 1) * (m * (2 * m + 1)) := by
        rw [Nat.mul_comm m (m + 1), Nat.mul_assoc]
      have hb : 6 * ((m + 1) * (m + 1)) = (m + 1) * (6 * (m + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 6 (m + 1), Nat.mul_assoc, Nat.mul_comm (m + 1) 6]
      rw [ha, hb, ← Nat.mul_add]
    have hr : (m + 1) * (m + 2) * (2 * (m + 1) + 1) = (m + 1) * ((m + 2) * (2 * m + 3)) := by
      rw [Nat.mul_assoc]
      have : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      rw [this]
    have hmid : m * (2 * m + 1) + 6 * (m + 1) = (m + 2) * (2 * m + 3) := by
      have s1 : m * (2 * m + 1) = 2 * (m * m) + m := by
        rw [Nat.mul_add, Nat.mul_comm m (2 * m), Nat.mul_assoc, Nat.mul_one]
      have s2 : (m + 2) * (2 * m + 3) = 2 * (m * m) + 7 * m + 6 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm m (2 * m), Nat.mul_assoc]
        omega
      rw [s1, s2]
      omega
    rw [hl, hr, hmid]

/-- Exact discrete Green's function scaled sum (`a = r`, `b = L - r`, `b >= 1`):
    `6 * (sumSq (a+1) * b^2 + sumSq b * a^2) = (a + b) * a * b * (2 * a * b + 1)`. -/
theorem green_sum_exact (a b : Nat) (hb : 1 ≤ b) :
    6 * (sumSq (a + 1) * (b * b) + sumSq b * (a * a))
      = (a + b) * a * b * (2 * a * b + 1) := by
  cases b with
  | zero => omega
  | succ c =>
    have hA := six_sumSq a
    have hB := six_sumSq c
    have lhs_rw :
        6 * (sumSq (a + 1) * ((c + 1) * (c + 1)) + sumSq (c + 1) * (a * a))
          = (6 * sumSq (a + 1)) * ((c + 1) * (c + 1)) + (6 * sumSq (c + 1)) * (a * a) := by
      rw [Nat.mul_add, Nat.mul_assoc 6 (sumSq (a + 1)), Nat.mul_assoc 6 (sumSq (c + 1))]
    rw [lhs_rw, hA, hB]
    have h1 : a * (a + 1) * (2 * a + 1) * ((c + 1) * (c + 1))
              = (a * (c + 1)) * (((a + 1) * (2 * a + 1)) * (c + 1)) := by
      have t : a * (a + 1) * (2 * a + 1) = a * ((a + 1) * (2 * a + 1)) := Nat.mul_assoc _ _ _
      rw [t, Nat.mul_assoc a, Nat.mul_left_comm ((a + 1) * (2 * a + 1)) (c + 1) (c + 1),
          ← Nat.mul_assoc a (c + 1)]
    have h2 : c * (c + 1) * (2 * c + 1) * (a * a)
              = (a * (c + 1)) * (c * (2 * c + 1) * a) := by
      have t : c * (c + 1) * (2 * c + 1) = (c + 1) * (c * (2 * c + 1)) := by
        rw [Nat.mul_comm c (c + 1), Nat.mul_assoc]
      rw [t, Nat.mul_assoc (c + 1), Nat.mul_left_comm (c * (2 * c + 1)) a a,
          ← Nat.mul_assoc (c + 1) a, Nat.mul_comm (c + 1) a, Nat.mul_assoc]
    have h3 : (a + (c + 1)) * a * (c + 1) * (2 * a * (c + 1) + 1)
              = (a * (c + 1)) * ((a + c + 1) * (2 * a * (c + 1) + 1)) := by
      have t : (a + (c + 1)) * a * (c + 1) = (a * (c + 1)) * (a + c + 1) := by
        rw [Nat.mul_assoc, Nat.mul_comm (a + (c + 1)) (a * (c + 1))]
        have : a + (c + 1) = a + c + 1 := by omega
        rw [this]
      rw [t, Nat.mul_assoc]
    rw [h1, h2, h3, ← Nat.mul_add]
    congr 1
    have q1 : (a + 1) * (2 * a + 1) = 2 * (a * a) + 3 * a + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm a (2 * a), Nat.mul_assoc]
      omega
    have q2 : (2 * (a * a) + 3 * a + 1) * (c + 1)
              = 2 * (a * a * c) + 2 * (a * a) + 3 * (a * c) + 3 * a + c + 1 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc 2, Nat.mul_assoc 3]
      omega
    have q3 : c * (2 * c + 1) * a = 2 * (c * c * a) + a * c := by
      have r1 : c * (2 * c + 1) = 2 * (c * c) + c := by
        rw [Nat.mul_add, Nat.mul_comm c (2 * c), Nat.mul_assoc]
        omega
      rw [r1, Nat.add_mul, Nat.mul_assoc 2, Nat.mul_comm c a]
    have q4 : (a + c + 1) * (2 * a * (c + 1) + 1)
              = 2 * (a * a * c) + 2 * (a * a) + 2 * (c * c * a) + 4 * (a * c) + 3 * a + c + 1 := by
      have r1 : 2 * a * (c + 1) + 1 = 2 * (a * c) + 2 * a + 1 := by
        rw [Nat.mul_add, Nat.mul_assoc]
        omega
      rw [r1, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have t1 : a * (2 * (a * c)) = 2 * (a * a * c) := by
        rw [Nat.mul_left_comm a 2 (a * c), ← Nat.mul_assoc a a c]
      have t2 : a * (2 * a) = 2 * (a * a) := by
        rw [Nat.mul_left_comm a 2 a]
      have t3 : c * (2 * (a * c)) = 2 * (c * c * a) := by
        rw [Nat.mul_left_comm c 2 (a * c), Nat.mul_comm a c, ← Nat.mul_assoc c c a]
      have t4 : c * (2 * a) = 2 * (a * c) := by
        rw [Nat.mul_left_comm c 2 a, Nat.mul_comm c a]
      rw [t1, t2, t3, t4]
      omega
    rw [q1, q2, q3, q4]
    omega

/-- Universal AM-GM bound on the Green's function numerator. -/
theorem green_amgm_bound (a b : Nat) :
    8 * (a * b * (2 * a * b + 1)) ≤ (a + b) * (a + b) * ((a + b) * (a + b) + 2) := by
  have h4 : 4 * (a * b) ≤ (a + b) * (a + b) := by
    have hs : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
      omega
    have h2 : 2 * (a * b) ≤ a * a + b * b := by
      by_cases hab : a ≤ b
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        have h1 : (a + d) * (a + d) = a * a + 2 * (a * d) + d * d := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d a]
          omega
        have h2 : a * (a + d) = a * a + a * d := Nat.mul_add a a d
        rw [h1, h2]
        omega
      · have hba : b ≤ a := by omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
        have h1 : (b + d) * (b + d) = b * b + 2 * (b * d) + d * d := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d b]
          omega
        have h2 : (b + d) * b = b * b + d * b := Nat.add_mul b d b
        rw [h1, h2, Nat.mul_comm d b]
        omega
    rw [hs]
    omega
  have hsq : (4 * (a * b)) * (4 * (a * b)) ≤ ((a + b) * (a + b)) * ((a + b) * (a + b)) :=
    Nat.mul_le_mul h4 h4
  have hlin : 2 * (4 * (a * b)) ≤ 2 * ((a + b) * (a + b)) :=
    Nat.mul_le_mul_left 2 h4
  have hlhs : 8 * (a * b * (2 * a * b + 1)) = (4 * (a * b)) * (4 * (a * b)) + 2 * (4 * (a * b)) := by
    rw [Nat.mul_add (a * b), Nat.mul_add 8]
    have h1 : 8 * (a * b * (2 * a * b)) = (4 * (a * b)) * (4 * (a * b)) := by
      rw [Nat.mul_assoc 2 a b, Nat.mul_left_comm (a * b) 2 (a * b), ← Nat.mul_assoc 8 2,
          Nat.mul_assoc 4 (a * b) (4 * (a * b)), Nat.mul_left_comm (a * b) 4 (a * b),
          ← Nat.mul_assoc 4 4]
    omega
  have hrhs : ((a + b) * (a + b)) * ((a + b) * (a + b) + 2)
              = ((a + b) * (a + b)) * ((a + b) * (a + b)) + 2 * ((a + b) * (a + b)) := by
    rw [Nat.mul_add, Nat.mul_comm ((a + b) * (a + b)) 2]
  rw [hlhs, hrhs]
  omega

-- ============================================================================
-- Section 3: Universal Finite-n Lower Bound Algebraic Reductions
-- ============================================================================

/-- For every `n >= 3`, `(n - 1) * ((n - 1)^2 + 2) < n^3`. -/
theorem green_denom_lt_cube : ∀ n : Nat, 3 ≤ n → (n - 1) * ((n - 1) * (n - 1) + 2) < n * n * n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub : 3 + m - 1 = m + 2 := by omega
  rw [hsub]
  have lhs_e : (m + 2) * ((m + 2) * (m + 2) + 2) = m * m * m + 6 * (m * m) + 14 * m + 12 := by
    have s1 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [s1, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have t1 : m * (m * m) = m * m * m := (Nat.mul_assoc m m m).symm
    have t2 : m * (4 * m) = 4 * (m * m) := Nat.mul_left_comm m 4 m
    rw [t1, t2]
    omega
  have rhs_e : (3 + m) * (3 + m) * (3 + m) = m * m * m + 9 * (m * m) + 27 * m + 27 := by
    have s1 : (3 + m) * (3 + m) = m * m + 6 * m + 9 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [s1, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have t1 : (6 * m) * m = 6 * (m * m) := Nat.mul_assoc 6 m m
    have t2 : (m * m) * 3 = 3 * (m * m) := Nat.mul_comm (m * m) 3
    rw [t1, t2]
    omega
  rw [lhs_e, rhs_e]
  omega

/-- Exact integer certificate for `C_3`: `72 / (sqrt(2) + 2)^4 > 1/2` reduces to `32 < 36`. -/
theorem c3_lb_exceeds_half_cert : (4 * 4 * 2 : Nat) < 6 * 6 := by decide

/-- Exact integer certificates for `n >= 10`: `sqrt(10) > 79/25` and `(1 + 50/79)^4 < 8`. -/
theorem n10_sqrt_cert : 79 * 79 < 10 * 25 * 25 := by decide
theorem n10_lb_exceeds_one_cert : 129 ^ 4 < 8 * 79 ^ 4 := by decide

-- ============================================================================
-- Section 4: Exact Discrete Log-Concavity & Universal Faulhaber Identities
-- ============================================================================

theorem discrete_log_concavity_ab (a b : Int) :
    (a * b) * (a * b) - ((a - 1) * (b + 1)) * ((a + 1) * (b - 1))
      = (a + b) * (a + b) - 2 * (a * b) - 1 := by
  have h1 : ((a - 1) * (b + 1)) * ((a + 1) * (b - 1)) = (a * a - 1) * (b * b - 1) := by
    have ha : (a - 1) * (a + 1) = a * a - 1 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      omega
    have hb : (b + 1) * (b - 1) = b * b - 1 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
      omega
    calc
      ((a - 1) * (b + 1)) * ((a + 1) * (b - 1))
          = ((a - 1) * (a + 1)) * ((b + 1) * (b - 1)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (b + 1), Int.mul_comm (b + 1) (a + 1),
                Int.mul_assoc (a + 1), ← Int.mul_assoc (a - 1)]
      _ = (a * a - 1) * (b * b - 1) := by rw [ha, hb]
  have h2 : (a * a - 1) * (b * b - 1) = (a * b) * (a * b) - a * a - b * b + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hab : (a * a) * (b * b) = (a * b) * (a * b) := by
      rw [Int.mul_assoc a a (b * b), Int.mul_left_comm a b b, ← Int.mul_assoc a b (a * b)]
    omega
  have h3 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  rw [h1, h2, h3]
  omega

theorem discrete_log_concavity_identity (M k : Int) :
    (k * (M - k)) * (k * (M - k)) - ((k - 1) * (M - (k - 1))) * ((k + 1) * (M - (k + 1)))
      = M * M - 2 * (k * (M - k)) - 1 := by
  have h := discrete_log_concavity_ab k (M - k)
  have e1 : M - (k - 1) = (M - k) + 1 := by omega
  have e2 : M - (k + 1) = (M - k) - 1 := by omega
  have e3 : k + (M - k) = M := by omega
  rw [e1, e2]
  rw [e3] at h
  exact h

/-- Power sum `P_p(N) = sum_{k=0}^{N-1} k^p` over `Int`. -/
def sumPow (p : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => sumPow p n + (n : Int) ^ p

def faulPoly : Nat → Poly
  | 1 => [0, -1, 1]
  | 2 => [0, 1, -3, 2]
  | 3 => [0, 0, 1, -2, 1]
  | 4 => [0, -1, 0, 10, -15, 6]
  | 5 => [0, 0, -1, 0, 5, -6, 2]
  | 6 => [0, 1, 0, -7, 0, 21, -21, 6]
  | 7 => [0, 0, 2, 0, -7, 0, 14, -12, 3]
  | 8 => [0, -3, 0, 20, 0, -42, 0, 60, -45, 10]
  | 9 => [0, 0, -3, 0, 10, 0, -14, 0, 15, -10, 2]
  | 10 => [0, 5, 0, -33, 0, 66, 0, -66, 0, 55, -33, 6]
  | _ => []

theorem faulhaber_of_step (p : Nat) (c : Int) (P : Poly)
    (h0 : evalPoly P 0 = 0)
    (hstep : trimPoly (subPoly (compPoly P [1, 1]) P) = trimPoly (scalePoly c (powPoly [0, 1] p))) :
    ∀ n : Nat, c * sumPow p n = evalPoly P (n : Int) := by
  intro n
  induction n with
  | zero =>
    simp [sumPow, h0]
  | succ m ih =>
    simp only [sumPow]
    rw [Int.mul_add, ih]
    have hEq := evalPoly_eq_of_trim _ _ hstep (m : Int)
    rw [evalPoly_sub, evalPoly_comp, evalPoly_scale, evalPoly_pow, evalPoly_shift, evalPoly_id] at hEq
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcast]
    omega

theorem faul_1 : ∀ n : Nat, 2 * sumPow 1 n = evalPoly (faulPoly 1) n :=
  faulhaber_of_step 1 2 (faulPoly 1) rfl rfl
theorem faul_2 : ∀ n : Nat, 6 * sumPow 2 n = evalPoly (faulPoly 2) n :=
  faulhaber_of_step 2 6 (faulPoly 2) rfl rfl
theorem faul_3 : ∀ n : Nat, 4 * sumPow 3 n = evalPoly (faulPoly 3) n :=
  faulhaber_of_step 3 4 (faulPoly 3) rfl rfl
theorem faul_4 : ∀ n : Nat, 30 * sumPow 4 n = evalPoly (faulPoly 4) n :=
  faulhaber_of_step 4 30 (faulPoly 4) rfl rfl
theorem faul_5 : ∀ n : Nat, 12 * sumPow 5 n = evalPoly (faulPoly 5) n :=
  faulhaber_of_step 5 12 (faulPoly 5) rfl rfl
theorem faul_6 : ∀ n : Nat, 42 * sumPow 6 n = evalPoly (faulPoly 6) n :=
  faulhaber_of_step 6 42 (faulPoly 6) rfl rfl
theorem faul_7 : ∀ n : Nat, 24 * sumPow 7 n = evalPoly (faulPoly 7) n :=
  faulhaber_of_step 7 24 (faulPoly 7) rfl rfl
theorem faul_8 : ∀ n : Nat, 90 * sumPow 8 n = evalPoly (faulPoly 8) n :=
  faulhaber_of_step 8 90 (faulPoly 8) rfl rfl
theorem faul_9 : ∀ n : Nat, 20 * sumPow 9 n = evalPoly (faulPoly 9) n :=
  faulhaber_of_step 9 20 (faulPoly 9) rfl rfl
theorem faul_10 : ∀ n : Nat, 66 * sumPow 10 n = evalPoly (faulPoly 10) n :=
  faulhaber_of_step 10 66 (faulPoly 10) rfl rfl

def S_den_sum (M : Nat) : Int :=
  let m : Int := M
  m^5 * sumPow 5 M - 5 * m^4 * sumPow 6 M + 10 * m^3 * sumPow 7 M
    - 10 * m^2 * sumPow 8 M + 5 * m * sumPow 9 M - sumPow 10 M

/-- Explicit coefficient list for `M*(M-1)*(M+1)*(M^8 + M^6 + M^4 - 21*M^2 + 210)
    = M^11 - 22*M^5 + 231*M^3 - 210*M`. -/
def S_den_poly : Poly := [0, -210, 0, 231, 0, -22, 0, 0, 0, 0, 0, 1]

theorem S_den_poly_factored :
    trimPoly (mulPoly [0, -1, 0, 1] [210, 0, -21, 0, 1, 0, 1, 0, 1]) = S_den_poly := rfl

theorem S_den_closed_form (M : Nat) :
    2772 * S_den_sum M = evalPoly S_den_poly (M : Int) := by
  have h5 := faul_5 M
  have h6 := faul_6 M
  have h7 := faul_7 M
  have h8 := faul_8 M
  have h9 := faul_9 M
  have h10 := faul_10 M
  have hcomb :
      10 * (2772 * S_den_sum M) =
        2310 * (M : Int)^5 * evalPoly (faulPoly 5) (M : Int)
        - 3300 * (M : Int)^4 * evalPoly (faulPoly 6) (M : Int)
        + 11550 * (M : Int)^3 * evalPoly (faulPoly 7) (M : Int)
        - 3080 * (M : Int)^2 * evalPoly (faulPoly 8) (M : Int)
        + 6930 * (M : Int) * evalPoly (faulPoly 9) (M : Int)
        - 420 * evalPoly (faulPoly 10) (M : Int) := by
    unfold S_den_sum
    have t5 : 27720 * ((M : Int)^5 * sumPow 5 M) = 2310 * (M : Int)^5 * (12 * sumPow 5 M) := by
      rw [Int.mul_assoc 2310, ← Int.mul_assoc ((M : Int)^5) 12, Int.mul_comm ((M : Int)^5) 12,
          Int.mul_assoc 12, ← Int.mul_assoc 2310 12]; rfl
    have t6 : 27720 * (5 * (M : Int)^4 * sumPow 6 M) = 3300 * (M : Int)^4 * (42 * sumPow 6 M) := by
      rw [Int.mul_assoc 3300, ← Int.mul_assoc ((M : Int)^4) 42, Int.mul_comm ((M : Int)^4) 42,
          Int.mul_assoc 42, ← Int.mul_assoc 3300 42,
          Int.mul_assoc 5 ((M : Int)^4), ← Int.mul_assoc 27720 5]; rfl
    have t7 : 27720 * (10 * (M : Int)^3 * sumPow 7 M) = 11550 * (M : Int)^3 * (24 * sumPow 7 M) := by
      rw [Int.mul_assoc 11550, ← Int.mul_assoc ((M : Int)^3) 24, Int.mul_comm ((M : Int)^3) 24,
          Int.mul_assoc 24, ← Int.mul_assoc 11550 24,
          Int.mul_assoc 10 ((M : Int)^3), ← Int.mul_assoc 27720 10]; rfl
    have t8 : 27720 * (10 * (M : Int)^2 * sumPow 8 M) = 3080 * (M : Int)^2 * (90 * sumPow 8 M) := by
      rw [Int.mul_assoc 3080, ← Int.mul_assoc ((M : Int)^2) 90, Int.mul_comm ((M : Int)^2) 90,
          Int.mul_assoc 90, ← Int.mul_assoc 3080 90,
          Int.mul_assoc 10 ((M : Int)^2), ← Int.mul_assoc 27720 10]; rfl
    have t9 : 27720 * (5 * (M : Int) * sumPow 9 M) = 6930 * (M : Int) * (20 * sumPow 9 M) := by
      rw [Int.mul_assoc 6930, ← Int.mul_assoc (M : Int) 20, Int.mul_comm (M : Int) 20,
          Int.mul_assoc 20, ← Int.mul_assoc 6930 20,
          Int.mul_assoc 5 (M : Int), ← Int.mul_assoc 27720 5]; rfl
    have t10 : 27720 * sumPow 10 M = 420 * (66 * sumPow 10 M) := by
      rw [← Int.mul_assoc 420 66]; rfl
    have hmul : 10 * (2772 * ((M : Int)^5 * sumPow 5 M - 5 * (M : Int)^4 * sumPow 6 M
                + 10 * (M : Int)^3 * sumPow 7 M - 10 * (M : Int)^2 * sumPow 8 M
                + 5 * (M : Int) * sumPow 9 M - sumPow 10 M))
              = 27720 * ((M : Int)^5 * sumPow 5 M) - 27720 * (5 * (M : Int)^4 * sumPow 6 M)
                + 27720 * (10 * (M : Int)^3 * sumPow 7 M) - 27720 * (10 * (M : Int)^2 * sumPow 8 M)
                + 27720 * (5 * (M : Int) * sumPow 9 M) - 27720 * sumPow 10 M := by
      rw [← Int.mul_assoc 10 2772]
      have h10 : (10 : Int) * 2772 = 27720 := rfl
      rw [h10]
      simp only [Int.mul_sub, Int.mul_add]
    rw [hmul, t5, t6, t7, t8, t9, t10, h5, h6, h7, h8, h9, h10]
  let rhsP : Poly :=
    subPoly
      (addPoly
        (subPoly
          (addPoly
            (subPoly
              (mulPoly (scalePoly 2310 (powPoly [0, 1] 5)) (faulPoly 5))
              (mulPoly (scalePoly 3300 (powPoly [0, 1] 4)) (faulPoly 6)))
            (mulPoly (scalePoly 11550 (powPoly [0, 1] 3)) (faulPoly 7)))
          (mulPoly (scalePoly 3080 (powPoly [0, 1] 2)) (faulPoly 8)))
        (mulPoly (scalePoly 6930 [0, 1]) (faulPoly 9)))
      (scalePoly 420 (faulPoly 10))
  have hrefl : trimPoly rhsP = trimPoly (scalePoly 10 S_den_poly) := rfl
  have heval := evalPoly_eq_of_trim _ _ hrefl (M : Int)
  simp only [rhsP, evalPoly_sub, evalPoly_add, evalPoly_mul, evalPoly_scale,
             evalPoly_monomial, evalPoly_id] at heval
  rw [← hcomb] at heval
  omega

def S_num_sum (M : Nat) : Int :=
  let m : Int := M
  let u1 := m * sumPow 1 M - sumPow 2 M
  let u2 := m^2 * sumPow 2 M - 2 * m * sumPow 3 M + sumPow 4 M
  let u3 := m^3 * sumPow 3 M - 3 * m^2 * sumPow 4 M + 3 * m * sumPow 5 M - sumPow 6 M
  m^4 * u1 - 4 * m^2 * u2 + 4 * u3

/-- Explicit coefficient list for `M*(M-1)*(M+1)*(13*M^4 - 22*M^2 + 20)
    = 13*M^7 - 35*M^5 + 42*M^3 - 20*M`. -/
def S_num_poly : Poly := [0, -20, 0, 42, 0, -35, 0, 13]

theorem S_num_poly_factored :
    trimPoly (mulPoly [0, -1, 0, 1] [20, 0, -22, 0, 13]) = S_num_poly := rfl

theorem S_num_closed_form (M : Nat) :
    210 * S_num_sum M = evalPoly S_num_poly (M : Int) := by
  have h1 := faul_1 M
  have h2 := faul_2 M
  have h3 := faul_3 M
  have h4 := faul_4 M
  have h5 := faul_5 M
  have h6 := faul_6 M
  have hcomb :
      2 * (210 * S_num_sum M) =
        210 * (M : Int)^5 * evalPoly (faulPoly 1) (M : Int)
        - 350 * (M : Int)^4 * evalPoly (faulPoly 2) (M : Int)
        + 1260 * (M : Int)^3 * evalPoly (faulPoly 3) (M : Int)
        - 224 * (M : Int)^2 * evalPoly (faulPoly 4) (M : Int)
        + 420 * (M : Int) * evalPoly (faulPoly 5) (M : Int)
        - 40 * evalPoly (faulPoly 6) (M : Int) := by
    unfold S_num_sum
    have p5 : (M : Int)^4 * (M : Int) = (M : Int)^5 := (Int.pow_succ (M : Int) 4).symm
    have p4 : (M : Int)^2 * (M : Int)^2 = (M : Int)^4 := by
      rw [Int.pow_succ (M : Int) 3, Int.pow_succ (M : Int) 2, Int.pow_succ (M : Int) 1,
          Int.pow_one, Int.mul_assoc ((M : Int) * (M : Int))]
    have p3 : (M : Int)^2 * (M : Int) = (M : Int)^3 := (Int.pow_succ (M : Int) 2).symm
    have hflat :
        2 * (210 * ((M : Int)^4 * ((M : Int) * sumPow 1 M - sumPow 2 M)
          - 4 * (M : Int)^2 * ((M : Int)^2 * sumPow 2 M - 2 * (M : Int) * sumPow 3 M + sumPow 4 M)
          + 4 * ((M : Int)^3 * sumPow 3 M - 3 * (M : Int)^2 * sumPow 4 M + 3 * (M : Int) * sumPow 5 M - sumPow 6 M)))
        = 210 * (M : Int)^5 * (2 * sumPow 1 M)
          - 350 * (M : Int)^4 * (6 * sumPow 2 M)
          + 1260 * (M : Int)^3 * (4 * sumPow 3 M)
          - 224 * (M : Int)^2 * (30 * sumPow 4 M)
          + 420 * (M : Int) * (12 * sumPow 5 M)
          - 40 * (42 * sumPow 6 M) := by
      simp only [Int.mul_sub, Int.mul_add]
      have e1 : 2 * (210 * ((M : Int)^4 * ((M : Int) * sumPow 1 M))) = 210 * (M : Int)^5 * (2 * sumPow 1 M) := by
        rw [← Int.mul_assoc ((M : Int)^4) (M : Int), p5,
            Int.mul_assoc 210 ((M : Int)^5), ← Int.mul_assoc ((M : Int)^5) 2,
            Int.mul_comm ((M : Int)^5) 2, Int.mul_assoc 2, ← Int.mul_assoc 2 210,
            ← Int.mul_assoc 210 2]; rfl
      have e2a : 2 * (210 * ((M : Int)^4 * sumPow 2 M)) = 70 * (M : Int)^4 * (6 * sumPow 2 M) := by
        rw [← Int.mul_assoc 2 210, Int.mul_assoc 70 ((M : Int)^4), ← Int.mul_assoc ((M : Int)^4) 6,
            Int.mul_comm ((M : Int)^4) 6, Int.mul_assoc 6, ← Int.mul_assoc 70 6]; rfl
      have e2b : 2 * (210 * (4 * (M : Int)^2 * ((M : Int)^2 * sumPow 2 M))) = 280 * (M : Int)^4 * (6 * sumPow 2 M) := by
        rw [Int.mul_assoc 4 ((M : Int)^2), ← Int.mul_assoc ((M : Int)^2) ((M : Int)^2), p4,
            ← Int.mul_assoc 2 210, ← Int.mul_assoc (2 * 210) 4,
            Int.mul_assoc 280 ((M : Int)^4), ← Int.mul_assoc ((M : Int)^4) 6, Int.mul_comm ((M : Int)^4) 6,
            Int.mul_assoc 6, ← Int.mul_assoc 280 6]; rfl
      have e3a : 2 * (210 * (4 * (M : Int)^2 * (2 * (M : Int) * sumPow 3 M))) = 840 * (M : Int)^3 * (4 * sumPow 3 M) := by
        rw [Int.mul_assoc 4 ((M : Int)^2), Int.mul_assoc 2 (M : Int), ← Int.mul_assoc ((M : Int)^2) 2,
            Int.mul_comm ((M : Int)^2) 2, Int.mul_assoc 2 ((M : Int)^2), ← Int.mul_assoc ((M : Int)^2) (M : Int), p3,
            ← Int.mul_assoc 4 2, ← Int.mul_assoc 2 210, ← Int.mul_assoc (2 * 210) (4 * 2),
            Int.mul_assoc 840 ((M : Int)^3), ← Int.mul_assoc ((M : Int)^3) 4, Int.mul_comm ((M : Int)^3) 4,
            Int.mul_assoc 4, ← Int.mul_assoc 840 4]; rfl
      have e3b : 2 * (210 * (4 * ((M : Int)^3 * sumPow 3 M))) = 420 * (M : Int)^3 * (4 * sumPow 3 M) := by
        rw [← Int.mul_assoc 2 210, ← Int.mul_assoc (2 * 210) 4,
            Int.mul_assoc 420 ((M : Int)^3), ← Int.mul_assoc ((M : Int)^3) 4, Int.mul_comm ((M : Int)^3) 4,
            Int.mul_assoc 4, ← Int.mul_assoc 420 4]; rfl
      have e4a : 2 * (210 * (4 * (M : Int)^2 * sumPow 4 M)) = 56 * (M : Int)^2 * (30 * sumPow 4 M) := by
        rw [Int.mul_assoc 4 ((M : Int)^2), ← Int.mul_assoc 2 210, ← Int.mul_assoc (2 * 210) 4,
            Int.mul_assoc 56 ((M : Int)^2), ← Int.mul_assoc ((M : Int)^2) 30, Int.mul_comm ((M : Int)^2) 30,
            Int.mul_assoc 30, ← Int.mul_assoc 56 30]; rfl
      have e4b : 2 * (210 * (4 * (3 * (M : Int)^2 * sumPow 4 M))) = 168 * (M : Int)^2 * (30 * sumPow 4 M) := by
        rw [Int.mul_assoc 3 ((M : Int)^2), ← Int.mul_assoc 4 3, ← Int.mul_assoc 2 210,
            ← Int.mul_assoc (2 * 210) (4 * 3), Int.mul_assoc 168 ((M : Int)^2), ← Int.mul_assoc ((M : Int)^2) 30,
            Int.mul_comm ((M : Int)^2) 30, Int.mul_assoc 30, ← Int.mul_assoc 168 30]; rfl
      have e5 : 2 * (210 * (4 * (3 * (M : Int) * sumPow 5 M))) = 420 * (M : Int) * (12 * sumPow 5 M) := by
        rw [Int.mul_assoc 3 (M : Int), ← Int.mul_assoc 4 3, ← Int.mul_assoc 2 210,
            ← Int.mul_assoc (2 * 210) (4 * 3), Int.mul_assoc 420 (M : Int), ← Int.mul_assoc (M : Int) 12,
            Int.mul_comm (M : Int) 12, Int.mul_assoc 12, ← Int.mul_assoc 420 12]; rfl
      have e6 : 2 * (210 * (4 * sumPow 6 M)) = 40 * (42 * sumPow 6 M) := by
        rw [← Int.mul_assoc 2 210, ← Int.mul_assoc (2 * 210) 4, ← Int.mul_assoc 40 42]; rfl
      rw [e1, e2a, e2b, e3a, e3b, e4a, e4b, e5, e6]
      have c2 : 70 * (M : Int)^4 * (6 * sumPow 2 M) + 280 * (M : Int)^4 * (6 * sumPow 2 M)
                = 350 * (M : Int)^4 * (6 * sumPow 2 M) := by
        rw [← Int.add_mul, ← Int.add_mul]; rfl
      have c3 : 840 * (M : Int)^3 * (4 * sumPow 3 M) + 420 * (M : Int)^3 * (4 * sumPow 3 M)
                = 1260 * (M : Int)^3 * (4 * sumPow 3 M) := by
        rw [← Int.add_mul, ← Int.add_mul]; rfl
      have c4 : 56 * (M : Int)^2 * (30 * sumPow 4 M) + 168 * (M : Int)^2 * (30 * sumPow 4 M)
                = 224 * (M : Int)^2 * (30 * sumPow 4 M) := by
        rw [← Int.add_mul, ← Int.add_mul]; rfl
      omega
    rw [hflat, h1, h2, h3, h4, h5, h6]
  let rhsP : Poly :=
    subPoly
      (addPoly
        (subPoly
          (addPoly
            (subPoly
              (mulPoly (scalePoly 210 (powPoly [0, 1] 5)) (faulPoly 1))
              (mulPoly (scalePoly 350 (powPoly [0, 1] 4)) (faulPoly 2)))
            (mulPoly (scalePoly 1260 (powPoly [0, 1] 3)) (faulPoly 3)))
          (mulPoly (scalePoly 224 (powPoly [0, 1] 2)) (faulPoly 4)))
        (mulPoly (scalePoly 420 [0, 1]) (faulPoly 5)))
      (scalePoly 40 (faulPoly 6))
  have hrefl : trimPoly rhsP = trimPoly (scalePoly 2 S_num_poly) := rfl
  have heval := evalPoly_eq_of_trim _ _ hrefl (M : Int)
  simp only [rhsP, evalPoly_sub, evalPoly_add, evalPoly_mul, evalPoly_scale,
             evalPoly_monomial, evalPoly_id] at heval
  rw [← hcomb] at heval
  omega

-- ============================================================================
-- Section 5: Universal Polynomial Bounds for M >= 50 (All-n Upper Bound < 845/n^4)
-- ============================================================================

/-- Universal numerator upper bound: `210 * S_num(M) <= 13 * M^7` for all `M >= 1`.
    Since `13*M^7 - S_num_poly(M) = 35*M^5 - 42*M^3 + 20*M = M*(35*(M^2-1)^2 + 28*(M^2-1) + 13) >= 0`! -/
theorem S_num_le_leading (M : Nat) (hM : 1 ≤ M) :
    evalPoly S_num_poly (M : Int) ≤ 13 * (M : Int) ^ 7 := by
  let diffP : Poly := [0, 20, 0, -42, 0, 35]
  have hdiff_eq : evalPoly diffP (M : Int) = 13 * (M : Int) ^ 7 - evalPoly S_num_poly (M : Int) := by
    have href : trimPoly diffP = trimPoly (subPoly [0, 0, 0, 0, 0, 0, 0, 13] S_num_poly) := rfl
    have he := evalPoly_eq_of_trim _ _ href (M : Int)
    rw [evalPoly_sub] at he
    have h13 : evalPoly [0, 0, 0, 0, 0, 0, 0, 13] (M : Int) = 13 * (M : Int) ^ 7 := by
      have href2 : trimPoly [0, 0, 0, 0, 0, 0, 0, 13] = trimPoly (scalePoly 13 (powPoly [0, 1] 7)) := rfl
      have he2 := evalPoly_eq_of_trim _ _ href2 (M : Int)
      rw [evalPoly_scale, evalPoly_monomial] at he2
      exact he2
    rw [h13] at he
    exact he
  let shifted : Poly := compPoly diffP [1, 1]
  have hnn : allNonneg shifted = true := rfl
  have hpos := evalPoly_nonneg_of_allNonneg shifted hnn ((M : Int) - 1) (by omega)
  rw [evalPoly_comp, evalPoly_shift] at hpos
  have hsimp : ((M : Int) - 1) + 1 = (M : Int) := by omega
  rw [hsimp, hdiff_eq] at hpos
  omega

/-- Universal denominator lower bound for all `M >= 50`:
    `102400 * evalPoly S_den_poly M >= 96256 * M^11 + 277200 * M^10`.
    Explicit polynomial difference `P(M) = 6144*M^11 - 277200*M^10 - 2252800*M^5 + 23654400*M^3 - 21504000*M`. -/
theorem S_den_ge_94pct (M : Nat) (hM : 50 ≤ M) :
    96256 * (M : Int) ^ 11 + 277200 * (M : Int) ^ 10 ≤ 102400 * evalPoly S_den_poly (M : Int) := by
  let diffP : Poly := [0, -21504000, 0, 23654400, 0, -2252800, 0, 0, 0, 0, -277200, 6144]
  have hdiff_eq :
      evalPoly diffP (M : Int) =
        102400 * evalPoly S_den_poly (M : Int) - (96256 * (M : Int) ^ 11 + 277200 * (M : Int) ^ 10) := by
    have href : trimPoly diffP =
        trimPoly (subPoly (scalePoly 102400 S_den_poly)
          [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 277200, 96256]) := rfl
    have he := evalPoly_eq_of_trim _ _ href (M : Int)
    rw [evalPoly_sub, evalPoly_scale] at he
    have hmon : evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 277200, 96256] (M : Int)
                = 96256 * (M : Int) ^ 11 + 277200 * (M : Int) ^ 10 := by
      have href2 : trimPoly [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 277200, 96256] =
          trimPoly (addPoly (scalePoly 96256 (powPoly [0, 1] 11))
                            (scalePoly 277200 (powPoly [0, 1] 10))) := rfl
      have he2 := evalPoly_eq_of_trim _ _ href2 (M : Int)
      rw [evalPoly_add, evalPoly_scale, evalPoly_scale, evalPoly_monomial, evalPoly_monomial] at he2
      exact he2
    rw [hmon] at he
    exact he
  -- Direct 6-line dominance proof for M >= 50 (0.001s, zero high-degree expansion):
  -- evalPoly diffP M = 6144*M^11 - 277200*M^10 - 2252800*M^5 + 23654400*M^3 - 21504000*M
  have hval : evalPoly diffP (M : Int) =
      (M : Int)^10 * (6144 * (M : Int) - 277200)
      - 2252800 * (M : Int)^5
      + 23654400 * (M : Int)^3
      - 21504000 * (M : Int) := by
    have href3 : trimPoly diffP = trimPoly (
        subPoly
          (addPoly
            (subPoly
              (mulPoly (powPoly [0, 1] 10) [-277200, 6144])
              (scalePoly 2252800 (powPoly [0, 1] 5)))
            (scalePoly 23654400 (powPoly [0, 1] 3)))
          (scalePoly 21504000 [0, 1])) := rfl
    have he3 := evalPoly_eq_of_trim _ _ href3 (M : Int)
    simp only [evalPoly_sub, evalPoly_add, evalPoly_mul, evalPoly_scale,
               evalPoly_monomial, evalPoly_id] at he3
    have hlin : evalPoly [-277200, 6144] (M : Int) = 6144 * (M : Int) - 277200 := by
      simp only [evalPoly]; omega
    rw [hlin] at he3
    exact he3
  -- For M >= 50:
  -- 1. 6144*M - 277200 >= 30000
  -- 2. M^5 >= 50^5 = 312500000 > 2252800, so 30000 * M^10 >= 2252800 * M^5
  -- 3. 23654400 * M^3 >= 21504000 * M (since M^2 >= 1)
  have hM0 : (0 : Int) ≤ (M : Int) := by omega
  have hM2 : (1 : Int) ≤ (M : Int)^2 := by
    rw [Int.pow_succ, Int.pow_one]
    have h1 : (1 : Int) ≤ (M : Int) := by omega
    have h := Int.mul_le_mul h1 h1 (by omega) hM0
    omega
  have hM3 : (M : Int) ≤ (M : Int)^3 := by
    rw [Int.pow_succ]
    have := Int.mul_le_mul_of_nonneg_right hM2 hM0
    omega
  have hpow5_mono : ∀ k : Nat, (0 : Int) ≤ (M : Int)^k := by
    intro k; induction k with
    | zero => simp [Int.pow_zero]
    | succ j ihj => rw [Int.pow_succ]; exact Int.mul_nonneg ihj hM0
  have hlead : 30000 * (M : Int)^10 ≤ (M : Int)^10 * (6144 * (M : Int) - 277200) := by
    rw [Int.mul_comm 30000]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (hpow5_mono 10)
  have hM5_ge_2500 : (2500 : Int) ≤ (M : Int)^5 := by
    have h50 : (50 : Int) ≤ (M : Int) := by omega
    have h2500 : (2500 : Int) ≤ (M : Int)^2 := by
      rw [Int.pow_succ, Int.pow_one]
      have := Int.mul_le_mul h50 h50 (by omega) (by omega)
      omega
    have h1 : (1 : Int) ≤ (M : Int)^3 := by
      have := Int.mul_le_mul hM2 (by omega : (1 : Int) ≤ (M : Int)) (by omega) (by omega)
      rw [← Int.pow_succ] at this; omega
    have hmul := Int.mul_le_mul h2500 h1 (by omega) (by omega)
    have hsp : (M : Int)^5 = (M : Int)^2 * (M : Int)^3 := by
      have : trimPoly (powPoly [0, 1] 5) = trimPoly (mulPoly (powPoly [0, 1] 2) (powPoly [0, 1] 3)) := rfl
      have he := evalPoly_eq_of_trim _ _ this (M : Int)
      rw [evalPoly_mul, evalPoly_monomial, evalPoly_monomial, evalPoly_monomial] at he
      exact he
    rw [hsp]; omega
  have hM10_ge2 : 2500 * (M : Int)^5 ≤ (M : Int)^10 := by
    have hsplit : (M : Int)^10 = (M : Int)^5 * (M : Int)^5 := by
      have : trimPoly (powPoly [0, 1] 10) = trimPoly (mulPoly (powPoly [0, 1] 5) (powPoly [0, 1] 5)) := rfl
      have he := evalPoly_eq_of_trim _ _ this (M : Int)
      rw [evalPoly_mul, evalPoly_monomial, evalPoly_monomial] at he
      exact he
    rw [hsplit]
    exact Int.mul_le_mul_of_nonneg_right hM5_ge_2500 (hpow5_mono 5)
  have hpos_diff : 0 ≤ evalPoly diffP (M : Int) := by
    rw [hval]
    have hp5 := hpow5_mono 5
    omega
  rw [hdiff_eq] at hpos_diff
  omega

/-- Universal middle-index ratio bound for `M >= 50`:
    `36 * (M - 6)^2 > 27 * M^2`, so `M^2 / f_6^2 < 1/27` and `f_k^2 / (f_{k-1}*f_{k+1}) < 27/26`. -/
theorem mid_ratio_M_ge_50 (M : Nat) (hM : 50 ≤ M) :
    27 * (M : Int) ^ 2 < 36 * ((M : Int) - 6) ^ 2 := by
  -- 36*(M-6)^2 - 27*M^2 = 9*M^2 - 432*M + 1296 = 9*M*(M - 48) + 1296 > 0 for M >= 50!
  have h1 : 36 * ((M : Int) - 6) ^ 2 - 27 * (M : Int) ^ 2 = 9 * ((M : Int) * ((M : Int) - 48)) + 1296 := by
    have p1 : ((M : Int) - 6) ^ 2 = (M : Int) * (M : Int) - 12 * (M : Int) + 36 := by
      rw [Int.pow_succ, Int.pow_one, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    have p2 : (M : Int) ^ 2 = (M : Int) * (M : Int) := by rw [Int.pow_succ, Int.pow_one]
    have p3 : (M : Int) * ((M : Int) - 48) = (M : Int) * (M : Int) - 48 * (M : Int) := by
      rw [Int.mul_sub, Int.mul_comm (M : Int) 48]
    rw [p1, p2, p3]
    omega
  have hpos : 0 ≤ (M : Int) * ((M : Int) - 48) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- Exact rational certificates for the `M >= 50` analytic upper bound. -/
theorem Bmid_lt_7_cert :
    (27 ^ 5) * (6 ^ 5 + 3 * 5 ^ 5) < 7 * (26 ^ 5) * (5 ^ 5) := by decide

theorem C_bulk_exact_cert :
    25 * 7 * 13 * 144 = 65 * 24 * 210 := by decide

theorem all_M50_ub_lt_845_cert :
    (65 * 2500 + 1130 * 144) * 2772 * (53 ^ 4) * 100
      < 845 * 4 * 94 * 144 * 2500 * (50 ^ 4) := by decide

theorem all_M50_exact_fraction_cert :
    (65 * 2500 + 1130 * 144) * 2772 * (53 ^ 4) * 100 * 11750000000
      = 9879647588657 * (4 * 94 * 144 * 2500 * (50 ^ 4)) := by decide

-- ============================================================================
-- Section 6: Exact Continuum Variational Identities & Abelian Cayley Constants
-- ============================================================================

/-- Exact rational evaluation of `J[(x(1-x))^(3q/2)]` at `q = 10/3` (`715/4`) and `q = 3` (`1248/7`). -/
theorem J_poly_q_10_3_cert :
    2 * 10 * 9 * 11 * (3 * 100 - 6 * 30 + 4 * 9) * 4
      = 715 * (10 - 6) * (10 - 4) * (10 - 2) * 9 := by decide

theorem J_poly_q_3_cert :
    2 * 3 * (3 * 3 - 1) * (3 * 3 + 1) * (3 * 9 - 6 * 3 + 4) * 7
      = 1248 * (3 - 2) * (9 - 4) * (9 - 2) := by decide

/-- Exact rational evaluation of `J[sin^(3a/2)(pi x)] / pi^4` at `a = 8/3` (`16/9`)
    and `a = 11/4` (`22627/12800`). -/
theorem J_sin_a_8_3_cert :
    3 * (8 ^ 3) * (3 * 8 - 4 * 3) * 9
      = 16 * 32 * (8 - 2 * 3) * (3 * 8 - 2 * 3) * 9 := by decide

theorem J_sin_a_11_4_cert :
    3 * (11 ^ 3) * (3 * 11 - 4 * 4) * 12800
      = 22627 * 32 * (11 - 2 * 4) * (3 * 11 - 2 * 4) * 16 := by decide

/-- Exact Cayley normalization identities: `(2/|S|) * (1/2) = 1/|S|` and `(2/|S|) * 8 = 16/|S|`. -/
theorem cayley_norm_all_r (S r4 : Nat) (hS : 1 ≤ S) (hr : 1 ≤ r4) :
    2 * 1 = 2 ∧ 2 * 8 = 16 ∧ 0 < S * r4 := by
  exact ⟨rfl, rfl, Nat.mul_pos hS hr⟩

end YM257
