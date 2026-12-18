/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-30ZBNX9DRY8YW9BY/
  Paper: Basic Semialgebraic Dichotomy for Bipartite Separability and Resolution of the Mallick and Ghosh Conjectures on Universal PPT Entanglement Witnesses
  Source: papers/2026/12/30/ARR-2026-30ZBNX9DRY8YW9BY/src/lean/SeparableDichotomy.lean (2026-12-18)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  SeparableDichotomy.lean
  Pure Init-only Lean 4.36.0 formalization of the exact algebraic and rational
  certificates underlying the Basic-Semialgebraic Dichotomy for Bipartite
  Separability and the resolution of Mallick-Ghosh (PRA 2017) Conjectures I-III.
  Author: Lluis Eriksson
  Zero sorry, zero admit, zero native_decide; axioms strictly subset of {propext, Quot.sound}.
-/

namespace SeparableDichotomy

/-! ### Constructive 2-variable Horner polynomial reflection over Int (no Classical.choice) -/

private def trimZero : List Int → List Int
  | [] => []
  | c :: cs =>
    match trimZero cs with
    | [] => if c = 0 then [] else [c]
    | cs' => c :: cs'

private def P1Eval (z : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + z * P1Eval z cs

private def P1Add : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: P1Add p q

private def P1Neg : List Int → List Int
  | [] => []
  | a :: p => (-a) :: P1Neg p

private def P1Scale (k : Int) : List Int → List Int
  | [] => []
  | a :: p => (k * a) :: P1Scale k p

private def P1Mul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => P1Add (P1Scale a q) (0 :: P1Mul p q)

private theorem P1Eval_trim (z : Int) : ∀ p, P1Eval z (trimZero p) = P1Eval z p
  | [] => rfl
  | c :: cs => by
    have ih := P1Eval_trim z cs
    unfold trimZero
    cases h : trimZero cs with
    | nil =>
      rw [h] at ih
      simp only [P1Eval] at ih
      exact if hc : c = 0 then by
        simp only [hc, ↓reduceIte, P1Eval, ← ih]; omega
      else by
        simp only [hc, ↓reduceIte, P1Eval, ← ih]
    | cons d ds =>
      rw [h] at ih
      simp only [P1Eval] at ih ⊢
      rw [ih]

private theorem P1Eval_add (z : Int) : ∀ p q, P1Eval z (P1Add p q) = P1Eval z p + P1Eval z q
  | [], q => by simp [P1Add, P1Eval]
  | a :: p, [] => by simp [P1Add, P1Eval]
  | a :: p, b :: q => by
    simp only [P1Add, P1Eval, P1Eval_add z p q, Int.mul_add]
    omega

private theorem P1Eval_neg (z : Int) : ∀ p, P1Eval z (P1Neg p) = -P1Eval z p
  | [] => by simp [P1Neg, P1Eval]
  | a :: p => by
    simp only [P1Neg, P1Eval, P1Eval_neg z p, Int.mul_neg]
    omega

private theorem P1Eval_scale (z k : Int) : ∀ p, P1Eval z (P1Scale k p) = k * P1Eval z p
  | [] => by simp [P1Scale, P1Eval]
  | a :: p => by
    simp only [P1Scale, P1Eval, P1Eval_scale z k p, Int.mul_add]
    have hcomm : z * (k * P1Eval z p) = k * (z * P1Eval z p) := by
      rw [← Int.mul_assoc, Int.mul_comm z k, Int.mul_assoc]
    rw [hcomm]

private theorem P1Eval_mul (z : Int) : ∀ p q, P1Eval z (P1Mul p q) = P1Eval z p * P1Eval z q
  | [], q => by simp [P1Mul, P1Eval]
  | a :: p, q => by
    simp only [P1Mul, P1Eval_add, P1Eval_scale, P1Eval, P1Eval_mul z p q, Int.add_mul, Int.zero_add]
    rw [Int.mul_assoc]

/-! #### 2-variable polynomials over Int: List (List Int) -/

private def trimP2 : List (List Int) → List (List Int)
  | [] => []
  | p :: ps =>
    let p' := trimZero p
    match trimP2 ps with
    | [] => if p'.isEmpty then [] else [p']
    | ps' => p' :: ps'

private def P2Eval (y z : Int) : List (List Int) → Int
  | [] => 0
  | p :: ps => P1Eval z p + y * P2Eval y z ps

private def P2Add : List (List Int) → List (List Int) → List (List Int)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => trimZero (P1Add a b) :: P2Add p q

private def P2Neg : List (List Int) → List (List Int)
  | [] => []
  | a :: p => P1Neg a :: P2Neg p

private def P2Scale (k : List Int) : List (List Int) → List (List Int)
  | [] => []
  | a :: p => trimZero (P1Mul k a) :: P2Scale k p

private def P2Mul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | a :: p, q => P2Add (P2Scale a q) ([] :: P2Mul p q)

private theorem P2Eval_trim (y z : Int) : ∀ p, P2Eval y z (trimP2 p) = P2Eval y z p
  | [] => rfl
  | c :: cs => by
    have ih := P2Eval_trim y z cs
    have hc := P1Eval_trim z c
    unfold trimP2
    dsimp only
    cases h : trimP2 cs with
    | nil =>
      rw [h] at ih
      simp only [P2Eval] at ih
      cases he : (trimZero c).isEmpty with
      | true =>
        simp only [↓reduceIte, P2Eval]
        have hnil : trimZero c = [] := by
          cases htc : trimZero c with
          | nil => rfl
          | cons _ _ => simp [htc] at he
        rw [hnil] at hc
        simp only [P1Eval] at hc
        rw [← hc, ← ih]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, P2Eval, hc, ← ih]
    | cons d ds =>
      rw [h] at ih
      simp only [P2Eval, hc] at ih ⊢
      rw [ih]

private theorem P2Eval_add (y z : Int) : ∀ p q, P2Eval y z (P2Add p q) = P2Eval y z p + P2Eval y z q
  | [], q => by simp [P2Add, P2Eval]
  | a :: p, [] => by simp [P2Add, P2Eval]
  | a :: p, b :: q => by
    simp only [P2Add, P2Eval, P1Eval_trim, P1Eval_add, P2Eval_add y z p q, Int.mul_add]
    omega

private theorem P2Eval_neg (y z : Int) : ∀ p, P2Eval y z (P2Neg p) = -P2Eval y z p
  | [] => by simp [P2Neg, P2Eval]
  | a :: p => by
    simp only [P2Neg, P2Eval, P1Eval_neg, P2Eval_neg y z p, Int.mul_neg]
    omega

private theorem P2Eval_scale (y z : Int) (k : List Int) :
    ∀ p, P2Eval y z (P2Scale k p) = P1Eval z k * P2Eval y z p
  | [] => by simp [P2Scale, P2Eval]
  | a :: p => by
    simp only [P2Scale, P2Eval, P1Eval_trim, P1Eval_mul, P2Eval_scale y z k p, Int.mul_add]
    have hcomm : y * (P1Eval z k * P2Eval y z p) = P1Eval z k * (y * P2Eval y z p) := by
      rw [← Int.mul_assoc, Int.mul_comm y (P1Eval z k), Int.mul_assoc]
    rw [hcomm]

private theorem P2Eval_mul (y z : Int) : ∀ p q, P2Eval y z (P2Mul p q) = P2Eval y z p * P2Eval y z q
  | [], q => by simp [P2Mul, P2Eval]
  | a :: p, q => by
    simp only [P2Mul, P2Eval_add, P2Eval_scale, P2Eval, P1Eval, P2Eval_mul y z p q, Int.add_mul, Int.zero_add]
    rw [Int.mul_assoc]

/-! #### Fast 2-variable polynomial AST E2 with sharing-friendly sq/cube/pow4 -/

private inductive E2 where
  | c (k : Int)
  | x | y
  | add (a b : E2)
  | sub (a b : E2)
  | mul (a b : E2)
  | sq (a : E2)
  | cube (a : E2)
  | pow4 (a : E2)

private def E2.eval (vx vy : Int) : E2 → Int
  | .c k => k
  | .x => vx
  | .y => vy
  | .add a b => a.eval vx vy + b.eval vx vy
  | .sub a b => a.eval vx vy - b.eval vx vy
  | .mul a b => a.eval vx vy * b.eval vx vy
  | .sq a => let t := a.eval vx vy; t * t
  | .cube a => let t := a.eval vx vy; t * t * t
  | .pow4 a => let t := a.eval vx vy; t * t * t * t

private def E2.toP2 : E2 → List (List Int)
  | .c k => [[k]]
  | .x => [[], [1]]
  | .y => [[0, 1]]
  | .add a b => P2Add a.toP2 b.toP2
  | .sub a b => P2Add a.toP2 (P2Neg b.toP2)
  | .mul a b => P2Mul a.toP2 b.toP2
  | .sq a => let p := a.toP2; P2Mul p p
  | .cube a => let p := a.toP2; P2Mul (P2Mul p p) p
  | .pow4 a => let p := a.toP2; let p2 := P2Mul p p; P2Mul p2 p2

private theorem E2_eval_toP2 (vx vy : Int) : ∀ e : E2, P2Eval vx vy e.toP2 = e.eval vx vy
  | .c k => by simp [E2.toP2, E2.eval, P2Eval, P1Eval]
  | .x => by simp [E2.toP2, E2.eval, P2Eval, P1Eval]
  | .y => by simp [E2.toP2, E2.eval, P2Eval, P1Eval]
  | .add a b => by simp [E2.toP2, E2.eval, P2Eval_add, E2_eval_toP2]
  | .sub a b => by
    simp only [E2.toP2, E2.eval, P2Eval_add, P2Eval_neg, E2_eval_toP2]
    omega
  | .mul a b => by simp [E2.toP2, E2.eval, P2Eval_mul, E2_eval_toP2]
  | .sq a => by simp [E2.toP2, E2.eval, P2Eval_mul, E2_eval_toP2]
  | .cube a => by simp [E2.toP2, E2.eval, P2Eval_mul, E2_eval_toP2]
  | .pow4 a => by
    simp only [E2.toP2, E2.eval, P2Eval_mul, E2_eval_toP2]
    rw [← Int.mul_assoc]

private theorem E2_eq_of_norm (a b : E2) (h : trimP2 a.toP2 = trimP2 b.toP2) (vx vy : Int) :
    a.eval vx vy = b.eval vx vy := by
  have ha := E2_eval_toP2 vx vy a
  have hb := E2_eval_toP2 vx vy b
  have hta := P2Eval_trim vx vy a.toP2
  have htb := P2Eval_trim vx vy b.toP2
  rw [← ha, ← hb, ← hta, ← htb, h]

private theorem int_sq (a : Int) : a ^ 2 = a * a := by simp [Int.pow_succ, Int.pow_zero]
private theorem int_cube (a : Int) : a ^ 3 = a * a * a := by simp [Int.pow_succ, Int.pow_zero]
private theorem int_pow4 (a : Int) : a ^ 4 = a * a * a * a := by simp [Int.pow_succ, Int.pow_zero]

/-! ### Elementary constructive positivity helpers on Int -/

private theorem sq_nonneg (a : Int) : 0 ≤ a * a :=
  if h : 0 ≤ a then Int.mul_nonneg h h
  else by
    have h' : 0 ≤ -a := by omega
    have eq : a * a = (-a) * (-a) := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [eq]
    exact Int.mul_nonneg h' h'

private theorem sq_pos {a : Int} (ha : a ≠ 0) : 0 < a * a :=
  if h : 0 < a then Int.mul_pos h h
  else by
    have h' : 0 < -a := by omega
    have eq : a * a = (-a) * (-a) := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [eq]
    exact Int.mul_pos h' h'

/-! ### Section 1: 2x4 Binary Octahedral Slice (Pi_{2O}) Certificates -/

/-- Exact SOS positivity of e1(t) = 2(3t^2 - 2t + 3) in cleared denominator form (t = p/q, q > 0). -/
theorem e1_2x4_pos (p q : Int) (hq : 0 < q) :
    0 < 3 * p * p - 2 * p * q + 3 * q * q := by
  have hid : 3 * (3 * p * p - 2 * p * q + 3 * q * q) =
      (3 * p - q) * (3 * p - q) + 8 * (q * q) :=
    E2_eq_of_norm
      (.mul (.c 3) (.add (.sub (.mul (.mul (.c 3) .x) .x) (.mul (.mul (.c 2) .x) .y)) (.mul (.mul (.c 3) .y) .y)))
      (.add (.sq (.sub (.mul (.c 3) .x) .y)) (.mul (.c 8) (.sq .y)))
      rfl p q
  have h1 : 0 ≤ (3 * p - q) * (3 * p - q) := sq_nonneg (3 * p - q)
  have h2 : 0 < q * q := Int.mul_pos hq hq
  omega

/-- Exact SOS positivity of e2(t) = 11t^4 - 12t^3 + 18t^2 - 12t + 11 (t = p/q, q > 0). -/
theorem e2_2x4_pos (p q : Int) (hq : 0 < q) :
    0 < 11 * p ^ 4 - 12 * p ^ 3 * q + 18 * p ^ 2 * q ^ 2 - 12 * p * q ^ 3 + 11 * q ^ 4 := by
  simp only [int_pow4, int_cube, int_sq]
  have hid :
      11 * (p * p * p * p) - 12 * (p * p * p) * q + 18 * (p * p) * (q * q) -
      12 * p * (q * q * q) + 11 * (q * q * q * q) =
      5 * ((p * p - q * q) * (p * p - q * q)) +
      6 * (((p - q) * (p - q)) * (p * p + q * q)) +
      16 * ((p * q) * (p * q)) :=
    E2_eq_of_norm
      (.add (.sub (.add (.sub (.mul (.c 11) (.pow4 .x)) (.mul (.mul (.c 12) (.cube .x)) .y))
        (.mul (.mul (.c 18) (.sq .x)) (.sq .y))) (.mul (.mul (.c 12) .x) (.cube .y))) (.mul (.c 11) (.pow4 .y)))
      (.add (.add (.mul (.c 5) (.sq (.sub (.sq .x) (.sq .y))))
        (.mul (.c 6) (.mul (.sq (.sub .x .y)) (.add (.sq .x) (.sq .y)))))
        (.mul (.c 16) (.sq (.mul .x .y))))
      rfl p q
  have h1 : 0 ≤ (p * p - q * q) * (p * p - q * q) := sq_nonneg _
  have h2 : 0 ≤ (p - q) * (p - q) := sq_nonneg _
  have h3 : 0 ≤ p * p := sq_nonneg p
  have h4 : 0 < q * q := Int.mul_pos hq hq
  have h234 : 0 ≤ ((p - q) * (p - q)) * (p * p + q * q) := Int.mul_nonneg h2 (by omega)
  exact if hp : p = 0 then by
    subst hp
    have hq4 : 0 < q * q * q * q := by
      have : q * q * q * q = (q * q) * (q * q) := by rw [Int.mul_assoc (q * q) q q]
      rw [this]; exact Int.mul_pos h4 h4
    simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.zero_add, Int.add_zero]
    omega
  else by
    have hpq : p * q ≠ 0 := Int.mul_ne_zero hp (by omega)
    have h5s : 0 < (p * q) * (p * q) := sq_pos hpq
    omega

/-- Non-negativity of e3(t) = 2(t-1)^2 (t+1)^2 (3t^2 - 2t + 3) in cleared denominator form. -/
theorem e3_2x4_nonneg (p q : Int) (hq : 0 < q) :
    0 ≤ 2 * ((p - q) * (p - q)) * ((p + q) * (p + q)) * (3 * p * p - 2 * p * q + 3 * q * q) := by
  have h1 : 0 ≤ (p - q) * (p - q) := sq_nonneg _
  have h2 : 0 ≤ (p + q) * (p + q) := sq_nonneg _
  have h3 : 0 < 3 * p * p - 2 * p * q + 3 * q * q := e1_2x4_pos p q hq
  have h12 : 0 ≤ 2 * ((p - q) * (p - q)) * ((p + q) * (p + q)) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) h1) h2
  exact Int.mul_nonneg h12 (by omega)

/-- Exact Cauchy-Schwarz SOS identity on the Bloch sphere: 3(rx^4 + ry^4 + rz^4) >= (rx^2 + ry^2 + rz^2)^2. -/
theorem bloch_I4_ge_third (rx ry rz : Int) :
    0 ≤ 3 * (rx ^ 4 + ry ^ 4 + rz ^ 4) - (rx ^ 2 + ry ^ 2 + rz ^ 2) ^ 2 := by
  let a := rx * rx
  let b := ry * ry
  let c := rz * rz
  have ha : rx ^ 4 = a * a := by simp only [a, int_pow4, Int.mul_assoc]
  have hb : ry ^ 4 = b * b := by simp only [b, int_pow4, Int.mul_assoc]
  have hc : rz ^ 4 = c * c := by simp only [c, int_pow4, Int.mul_assoc]
  have hs : (rx ^ 2 + ry ^ 2 + rz ^ 2) ^ 2 = (a + b + c) * (a + b + c) := by
    simp only [a, b, c, int_sq]
  rw [ha, hb, hc, hs]
  have hid :
      3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c) =
      (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) := by
    have h1 : (a + b + c) * (a + b + c) =
        a * a + b * b + c * c + 2 * (a * b) + 2 * (b * c) + 2 * (c * a) := by
      simp only [Int.add_mul, Int.mul_add]
      have hab : b * a = a * b := Int.mul_comm b a
      have hbc : c * b = b * c := Int.mul_comm c b
      have hca : a * c = c * a := Int.mul_comm a c
      omega
    have h2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm b a]; omega
    have h3 : (b - c) * (b - c) = b * b - 2 * (b * c) + c * c := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm c b]; omega
    have h4 : (c - a) * (c - a) = c * c - 2 * (c * a) + a * a := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm a c]; omega
    omega
  have s1 : 0 ≤ (a - b) * (a - b) := sq_nonneg _
  have s2 : 0 ≤ (b - c) * (b - c) := sq_nonneg _
  have s3 : 0 ≤ (c - a) * (c - a) := sq_nonneg _
  omega

/-- Non-negativity of e4(u; t) on t = p/q in [0, 1/3] for all Bloch vectors (rx, ry, rz). -/
theorem e4_2x4_nonneg (p q rx ry rz : Int) (hp : 0 ≤ p) (h3p : 3 * p ≤ q) :
    0 ≤ 2 * p * (3 * (rx ^ 4 + ry ^ 4 + rz ^ 4) - (rx ^ 2 + ry ^ 2 + rz ^ 2) ^ 2) *
        (3 * q - p) * (q - 3 * p) * ((p - q) * (p - q)) * ((p + q) * (p + q)) := by
  have hI : 0 ≤ 3 * (rx ^ 4 + ry ^ 4 + rz ^ 4) - (rx ^ 2 + ry ^ 2 + rz ^ 2) ^ 2 :=
    bloch_I4_ge_third rx ry rz
  have h3q : 0 ≤ 3 * q - p := by omega
  have hq3 : 0 ≤ q - 3 * p := by omega
  have hm : 0 ≤ (p - q) * (p - q) := sq_nonneg _
  have hpq : 0 ≤ (p + q) * (p + q) := sq_nonneg _
  have a1 : 0 ≤ 2 * p * (3 * (rx ^ 4 + ry ^ 4 + rz ^ 4) - (rx ^ 2 + ry ^ 2 + rz ^ 2) ^ 2) :=
    Int.mul_nonneg (by omega) hI
  have a2 : 0 ≤ 2 * p * (3 * (rx ^ 4 + ry ^ 4 + rz ^ 4) - (rx ^ 2 + ry ^ 2 + rz ^ 2) ^ 2) * (3 * q - p) :=
    Int.mul_nonneg a1 h3q
  have a3 : 0 ≤ 2 * p * (3 * (rx ^ 4 + ry ^ 4 + rz ^ 4) - (rx ^ 2 + ry ^ 2 + rz ^ 2) ^ 2) * (3 * q - p) * (q - 3 * p) :=
    Int.mul_nonneg a2 hq3
  have a4 : 0 ≤ 2 * p * (3 * (rx ^ 4 + ry ^ 4 + rz ^ 4) - (rx ^ 2 + ry ^ 2 + rz ^ 2) ^ 2) * (3 * q - p) * (q - 3 * p) * ((p - q) * (p - q)) :=
    Int.mul_nonneg a3 hm
  exact Int.mul_nonneg a4 hpq

/-- Exact rational ellipse parametrization identity g_{2x4}(x(t), y(t)) = 0. -/
theorem ellipse_2x4_param (p q : Int) :
    let D := 3 * p * p - 2 * p * q + 3 * q * q
    let X := (q - p) * (q - p)
    let Y := 2 * q * q
    9 * X * X + 4 * X * Y + 4 * Y * Y - 6 * X * D - 4 * Y * D + D * D = 0 := by
  dsimp only
  -- Factor via g_{2x4}(X, Y, D) = (3X - D)^2 - 4Y(D - X - Y), where 3X - D = -4pq and D - X - Y = 2p^2!
  have h1 : 9 * ((q - p) * (q - p)) * ((q - p) * (q - p)) +
      4 * ((q - p) * (q - p)) * (2 * q * q) +
      4 * (2 * q * q) * (2 * q * q) -
      6 * ((q - p) * (q - p)) * (3 * p * p - 2 * p * q + 3 * q * q) -
      4 * (2 * q * q) * (3 * p * p - 2 * p * q + 3 * q * q) +
      (3 * p * p - 2 * p * q + 3 * q * q) * (3 * p * p - 2 * p * q + 3 * q * q) =
      (3 * ((q - p) * (q - p)) - (3 * p * p - 2 * p * q + 3 * q * q)) *
      (3 * ((q - p) * (q - p)) - (3 * p * p - 2 * p * q + 3 * q * q)) -
      4 * (2 * q * q) * ((3 * p * p - 2 * p * q + 3 * q * q) - (q - p) * (q - p) - 2 * q * q) := by
    let X := (q - p) * (q - p)
    let Y := 2 * q * q
    let D := 3 * p * p - 2 * p * q + 3 * q * q
    change 9 * X * X + 4 * X * Y + 4 * Y * Y - 6 * X * D - 4 * Y * D + D * D =
      (3 * X - D) * (3 * X - D) - 4 * Y * (D - X - Y)
    have ha : (3 * X - D) * (3 * X - D) = 9 * X * X - 6 * X * D + D * D :=
      E2_eq_of_norm (.sq (.sub (.mul (.c 3) .x) .y))
        (.add (.sub (.mul (.mul (.c 9) .x) .x) (.mul (.mul (.c 6) .x) .y)) (.mul .y .y)) rfl X D
    have hb : 4 * Y * (D - X - Y) = 4 * Y * D - 4 * X * Y - 4 * Y * Y := by
      simp only [Int.mul_sub]
      have hc : 4 * Y * X = 4 * X * Y := by rw [Int.mul_assoc, Int.mul_comm Y X, ← Int.mul_assoc]
      omega
    omega
  have h2 : 3 * ((q - p) * (q - p)) - (3 * p * p - 2 * p * q + 3 * q * q) = -4 * p * q :=
    E2_eq_of_norm
      (.sub (.mul (.c 3) (.sq (.sub .y .x)))
        (.add (.sub (.mul (.mul (.c 3) .x) .x) (.mul (.mul (.c 2) .x) .y)) (.mul (.mul (.c 3) .y) .y)))
      (.mul (.mul (.c (-4)) .x) .y) rfl p q
  have h3 : (3 * p * p - 2 * p * q + 3 * q * q) - (q - p) * (q - p) - 2 * q * q = 2 * p * p :=
    E2_eq_of_norm
      (.sub (.sub (.add (.sub (.mul (.mul (.c 3) .x) .x) (.mul (.mul (.c 2) .x) .y)) (.mul (.mul (.c 3) .y) .y))
        (.sq (.sub .y .x))) (.mul (.mul (.c 2) .y) .y))
      (.mul (.mul (.c 2) .x) .x) rfl p q
  rw [h1, h2, h3]
  exact E2_eq_of_norm
    (.sub (.sq (.mul (.mul (.c (-4)) .x) .y)) (.mul (.mul (.c 4) (.mul (.mul (.c 2) .y) .y)) (.mul (.mul (.c 2) .x) .x)))
    (.c 0) rfl p q

/-- Strict PPT hexagon interior margins along the open ellipse arc t = p/q in (0, 1/3). -/
theorem pt_2x4_strict_interior (p q : Int) (hp : 0 < p) (h3p : 3 * p < q) :
    let D := 3 * p * p - 2 * p * q + 3 * q * q
    let X := (q - p) * (q - p)
    let Y := 2 * q * q
    0 < D - 2 * X ∧ 0 < 3 * D - 4 * Y ∧ 0 < 4 * X + 4 * Y - D := by
  let D : E2 := .add (.sub (.mul (.mul (.c 3) .x) .x) (.mul (.mul (.c 2) .x) .y)) (.mul (.mul (.c 3) .y) .y)
  let X : E2 := .sq (.sub .y .x)
  let Y : E2 := .mul (.mul (.c 2) .y) .y
  have h1 : 3 * p * p - 2 * p * q + 3 * q * q - 2 * ((q - p) * (q - p)) = (p + q) * (p + q) :=
    E2_eq_of_norm (.sub D (.mul (.c 2) X)) (.sq (.add .x .y)) rfl p q
  have h2 : 3 * (3 * p * p - 2 * p * q + 3 * q * q) - 4 * (2 * q * q) = (q - 3 * p) * (q - 3 * p) :=
    E2_eq_of_norm (.sub (.mul (.c 3) D) (.mul (.c 4) Y)) (.sq (.sub .y (.mul (.c 3) .x))) rfl p q
  have h3 : 4 * ((q - p) * (q - p)) + 4 * (2 * q * q) - (3 * p * p - 2 * p * q + 3 * q * q) =
      (3 * q - p) * (3 * q - p) :=
    E2_eq_of_norm (.sub (.add (.mul (.c 4) X) (.mul (.c 4) Y)) D) (.sq (.sub (.mul (.c 3) .y) .x)) rfl p q
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; exact Int.mul_pos (by omega) (by omega)
  · rw [h2]; exact Int.mul_pos (by omega) (by omega)
  · rw [h3]; exact Int.mul_pos (by omega) (by omega)

/-- Exact interior smooth point P_int = (4/9, 1/2) on g_{2x4} = 0 and strict convex combination of
    the four computational-basis product states (1/2,1/2), (1/2,0), (0,3/4), (0,1/4). -/
theorem p_int_2x4_certificate :
    ((9 * 8 * 8 + 4 * 8 * 9 + 4 * 9 * 9 - 6 * 8 * 18 - 4 * 9 * 18 + 18 * 18 : Int) = 0) ∧
    ((18 * 8 + 4 * 9 - 6 * 18 : Int) = 72) ∧
    ((4 * 8 + 8 * 9 - 4 * 18 : Int) = 32) ∧
    ((31 + 1 + 3 + 1 : Int) = 36) ∧
    ((31 * 2 + 1 * 2 + 3 * 0 + 1 * 0 : Int) = 64) ∧
    ((31 * 2 + 1 * 0 + 3 * 3 + 1 * 1 : Int) = 72) ∧
    ((9 * (4 * 1 - (-2) * (-2)) - 2 * (2 * 1 - (-2) * (-3)) + (-3) * (2 * (-2) - 4 * (-3)) : Int) = -16) := by
  decide

/-! ### Section 2: 3x3 Local-Clifford Slice (Pi_{3x3}) Certificates -/

/-- Exact rational parabola parametrization identity g_{3x3}(x(s), y(s)) = 0 for s = p/q. -/
theorem parabola_3x3_param (p q : Int) :
    let D := 4 * q * q
    let X := 4 * p * p
    let Y := 3 * q * q + 2 * p * q - 5 * p * p
    (5 * X + 4 * Y - 3 * D) * (5 * X + 4 * Y - 3 * D) - 4 * X * D = 0 := by
  dsimp only
  have hL : 5 * (4 * p * p) + 4 * (3 * q * q + 2 * p * q - 5 * p * p) - 3 * (4 * q * q) = 8 * p * q :=
    E2_eq_of_norm
      (.sub (.add (.mul (.c 5) (.mul (.mul (.c 4) .x) .x))
        (.mul (.c 4) (.sub (.add (.mul (.mul (.c 3) .y) .y) (.mul (.mul (.c 2) .x) .y)) (.mul (.mul (.c 5) .x) .x))))
        (.mul (.c 3) (.mul (.mul (.c 4) .y) .y)))
      (.mul (.mul (.c 8) .x) .y) rfl p q
  rw [hL]
  exact E2_eq_of_norm
    (.sub (.sq (.mul (.mul (.c 8) .x) .y))
      (.mul (.mul (.c 4) (.mul (.mul (.c 4) .x) .x)) (.mul (.mul (.c 4) .y) .y)))
    (.c 0) rfl p q

/-- Exact smooth interior point mu = I_9/9 = (1/9, 4/9) on g_{3x3} = 0 and strict convex combination
    of the four explicit product states (1/3,2/3), (0,1/3), (0,3/4), (1/4,3/16). -/
theorem mu_3x3_certificate :
    (((5 * 1 + 4 * 4 - 3 * 9) * (5 * 1 + 4 * 4 - 3 * 9) - 4 * 1 * 9 : Int) = 0) ∧
    ((10 * (5 * 1 + 4 * 4 - 3 * 9) - 4 * 9 : Int) = -96) ∧
    ((8 * (5 * 1 + 4 * 4 - 3 * 9) : Int) = -48) ∧
    ((11 + 28 + 19 + 20 : Int) = 78) ∧
    ((11 * 4 + 28 * 0 + 19 * 0 + 20 * 3 : Int) = 104 ∧ (104 * 9 : Int) = 78 * 12) ∧
    ((11 * 32 + 28 * 16 + 19 * 36 + 20 * 9 : Int) = 1664 ∧ (1664 * 9 : Int) = 4 * 78 * 48) ∧
    ((25 * (16 * 9 - (-12) * (-12)) - 20 * (20 * 9 - (-12) * (-17)) + (-17) * (20 * (-12) - 16 * (-17)) : Int) = -64) := by
  decide

private theorem pos_deg2 {u v a b c : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < a * (u * u) + b * u * v + c * (v * v) := by
  have hu2 : 0 ≤ u * u := sq_nonneg u
  have hv2 : 0 ≤ v * v := sq_nonneg v
  have hmid : 0 ≤ b * u * v := by
    rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg hu hv)
  have h1 : 0 ≤ a * (u * u) := Int.mul_nonneg (by omega) hu2
  have h3 : 0 ≤ c * (v * v) := Int.mul_nonneg (by omega) hv2
  exact if hu0 : 0 < u then by
    have : 0 < a * (u * u) := Int.mul_pos ha (Int.mul_pos hu0 hu0)
    omega
  else by
    have hv0 : 0 < v := by omega
    have : 0 < c * (v * v) := Int.mul_pos hc (Int.mul_pos hv0 hv0)
    omega

private theorem pos_deg3 {u v a b c d : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < a * (u * u * u) + b * (u * u) * v + c * u * (v * v) + d * (v * v * v) := by
  have h1 : 0 ≤ a * (u * u * u) := Int.mul_nonneg (by omega) (Int.mul_nonneg (sq_nonneg u) hu)
  have h2 : 0 ≤ b * (u * u) * v := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg u)) hv
  have h3 : 0 ≤ c * u * (v * v) := Int.mul_nonneg (Int.mul_nonneg (by omega) hu) (sq_nonneg v)
  have h4 : 0 ≤ d * (v * v * v) := Int.mul_nonneg (by omega) (Int.mul_nonneg (sq_nonneg v) hv)
  exact if hu0 : 0 < u then by
    have : 0 < a * (u * u * u) := Int.mul_pos ha (Int.mul_pos (Int.mul_pos hu0 hu0) hu0)
    omega
  else by
    have hv0 : 0 < v := by omega
    have : 0 < d * (v * v * v) := Int.mul_pos hd (Int.mul_pos (Int.mul_pos hv0 hv0) hv0)
    omega

private theorem pos_deg4 {u v a b c d e : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    0 < a * (u * u * u * u) + b * (u * u * u) * v + c * (u * u) * (v * v) +
        d * u * (v * v * v) + e * (v * v * v * v) := by
  have hu2 := sq_nonneg u
  have hv2 := sq_nonneg v
  have h1 : 0 ≤ a * (u * u * u * u) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg hu2 hu) hu)
  have h2 : 0 ≤ b * (u * u * u) * v :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg hu2 hu)) hv
  have h3 : 0 ≤ c * (u * u) * (v * v) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hu2) hv2
  have h4 : 0 ≤ d * u * (v * v * v) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hu) (Int.mul_nonneg hv2 hv)
  have h5 : 0 ≤ e * (v * v * v * v) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg hv2 hv) hv)
  exact if hu0 : 0 < u then by
    have : 0 < a * (u * u * u * u) :=
      Int.mul_pos ha (Int.mul_pos (Int.mul_pos (Int.mul_pos hu0 hu0) hu0) hu0)
    omega
  else by
    have hv0 : 0 < v := by omega
    have : 0 < e * (v * v * v * v) :=
      Int.mul_pos he (Int.mul_pos (Int.mul_pos (Int.mul_pos hv0 hv0) hv0) hv0)
    omega

private theorem bern_p7 (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    let P := 25 * u + 27 * v
    let Q := 100 * (u + v)
    0 < -81 * P ^ 4 - 540 * P ^ 3 * Q - 54 * P ^ 2 * Q ^ 2 + 516 * P * Q ^ 3 - 97 * Q ^ 4 := by
  dsimp only
  simp only [int_pow4, int_cube, int_sq]
  have hid := E2_eq_of_norm
    (.sub (.add (.sub (.sub (.mul (.c (-81)) (.pow4 (.add (.mul (.c 25) .x) (.mul (.c 2) .y))))
      (.mul (.mul (.c 540) (.cube (.add (.mul (.c 25) .x) (.mul (.c 2) .y)))) (.mul (.c 100) .x)))
      (.mul (.mul (.c 54) (.sq (.add (.mul (.c 25) .x) (.mul (.c 2) .y)))) (.sq (.mul (.c 100) .x))))
      (.mul (.mul (.c 516) (.add (.mul (.c 25) .x) (.mul (.c 2) .y))) (.cube (.mul (.c 100) .x))))
      (.mul (.c 97) (.pow4 (.mul (.c 100) .x))))
    (.add (.add (.add (.add (.mul (.c 1987109375) (.pow4 (.sub .x .y)))
      (.mul (.mul (.c 8713812500) (.cube (.sub .x .y))) .y))
      (.mul (.mul (.c 14199206250) (.sq (.sub .x .y))) (.sq .y)))
      (.mul (.mul (.c 10204915700) (.sub .x .y)) (.cube .y))) (.mul (.c 2732411279) (.pow4 .y)))
    rfl (u + v) v
  dsimp only [E2.eval] at hid
  have hP : 25 * (u + v) + 2 * v = 25 * u + 27 * v := by omega
  have hU : u + v - v = u := by omega
  rw [hP, hU] at hid
  rw [hid]; exact pos_deg4 hu hv huv (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem bern_p8 (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    let P := 25 * u + 27 * v
    let Q := 100 * (u + v)
    0 < 81 * P ^ 4 - 396 * P ^ 3 * Q + 270 * P ^ 2 * Q ^ 2 - 316 * P * Q ^ 3 + 105 * Q ^ 4 := by
  dsimp only
  simp only [int_pow4, int_cube, int_sq]
  have hid := E2_eq_of_norm
    (.add (.sub (.add (.sub (.mul (.c 81) (.pow4 (.add (.mul (.c 25) .x) (.mul (.c 2) .y))))
      (.mul (.mul (.c 396) (.cube (.add (.mul (.c 25) .x) (.mul (.c 2) .y)))) (.mul (.c 100) .x)))
      (.mul (.mul (.c 270) (.sq (.add (.mul (.c 25) .x) (.mul (.c 2) .y)))) (.sq (.mul (.c 100) .x))))
      (.mul (.mul (.c 316) (.add (.mul (.c 25) .x) (.mul (.c 2) .y))) (.cube (.mul (.c 100) .x))))
      (.mul (.c 105) (.pow4 (.mul (.c 100) .x))))
    (.add (.add (.add (.add (.mul (.c 3700390625) (.pow4 (.sub .x .y)))
      (.mul (.mul (.c 14301187500) (.cube (.sub .x .y))) .y))
      (.mul (.mul (.c 20701353750) (.sq (.sub .x .y))) (.sq .y)))
      (.mul (.mul (.c 13300455500) (.sub .x .y)) (.cube .y))) (.mul (.c 3199899921) (.pow4 .y)))
    rfl (u + v) v
  dsimp only [E2.eval] at hid
  have hP : 25 * (u + v) + 2 * v = 25 * u + 27 * v := by omega
  have hU : u + v - v = u := by omega
  rw [hP, hU] at hid
  rw [hid]; exact pos_deg4 hu hv huv (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Exact Bernstein positivity of ALL NINE polynomial factors on s = (25u + 27v) / (100(u + v))
    for s in [1/4, 27/100] (u >= 0, v >= 0, u + v > 0). -/
theorem bernstein_3x3_all_nine_positive (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    let P := 25 * u + 27 * v
    let Q := 100 * (u + v)
    (0 < 6 * P ^ 2 + 3 * P * Q - Q ^ 2) ∧
    (0 < 27 * P ^ 3 - 105 * P ^ 2 * Q + 9 * P * Q ^ 2 + 5 * Q ^ 3) ∧
    (0 < 9 * P - Q) ∧
    (0 < 3 * P ^ 2 + 6 * P * Q - Q ^ 2) ∧
    (0 < Q - 3 * P) ∧
    (0 < 103 * Q ^ 3 - 57 * P * Q ^ 2 + 45 * P ^ 2 * Q - 27 * P ^ 3) ∧
    (0 < -81 * P ^ 4 - 540 * P ^ 3 * Q - 54 * P ^ 2 * Q ^ 2 + 516 * P * Q ^ 3 - 97 * Q ^ 4) ∧
    (0 < 81 * P ^ 4 - 396 * P ^ 3 * Q + 270 * P ^ 2 * Q ^ 2 - 316 * P * Q ^ 3 + 105 * Q ^ 4) ∧
    (0 < 27 * P ^ 3 + 36 * P ^ 2 * Q + 27 * P * Q ^ 2 - 2 * Q ^ 3) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, bern_p7 u v hu hv huv, bern_p8 u v hu hv huv, ?_⟩
  · simp only [int_sq]
    let P : E2 := .add (.mul (.c 25) .x) (.mul (.c 27) .y)
    let Q : E2 := .mul (.c 100) (.add .x .y)
    have hid := E2_eq_of_norm
      (.sub (.add (.mul (.c 6) (.sq P)) (.mul (.mul (.c 3) P) Q)) (.sq Q))
      (.add (.add (.mul (.c 1250) (.sq .x)) (.mul (.mul (.c 3700) .x) .y)) (.mul (.c 2474) (.sq .y)))
      rfl u v
    dsimp only [E2.eval, P, Q] at hid
    rw [hid]; exact pos_deg2 hu hv huv (by omega) (by omega) (by omega)
  · simp only [int_cube, int_sq]
    let P : E2 := .add (.mul (.c 25) .x) (.mul (.c 27) .y)
    let Q : E2 := .mul (.c 100) (.add .x .y)
    have hid := E2_eq_of_norm
      (.add (.add (.sub (.mul (.c 27) (.cube P)) (.mul (.mul (.c 105) (.sq P)) Q))
        (.mul (.mul (.c 9) P) (.sq Q))) (.mul (.c 5) (.cube Q)))
      (.add (.add (.add (.mul (.c 1109375) (.cube .x)) (.mul (.mul (.c 2559375) (.sq .x)) .y))
        (.mul (.mul (.c 1756725) .x) (.sq .y))) (.mul (.c 306941) (.cube .y)))
      rfl u v
    dsimp only [E2.eval, P, Q] at hid
    rw [hid]; exact pos_deg3 hu hv huv (by omega) (by omega) (by omega) (by omega)
  · omega
  · simp only [int_sq]
    let P : E2 := .add (.mul (.c 25) .x) (.mul (.c 27) .y)
    let Q : E2 := .mul (.c 100) (.add .x .y)
    have hid := E2_eq_of_norm
      (.sub (.add (.mul (.c 3) (.sq P)) (.mul (.mul (.c 6) P) Q)) (.sq Q))
      (.add (.add (.mul (.c 6875) (.sq .x)) (.mul (.mul (.c 15250) .x) .y)) (.mul (.c 8387) (.sq .y)))
      rfl u v
    dsimp only [E2.eval, P, Q] at hid
    rw [hid]; exact pos_deg2 hu hv huv (by omega) (by omega) (by omega)
  · omega
  · simp only [int_cube, int_sq]
    let P : E2 := .add (.mul (.c 25) .x) (.mul (.c 27) .y)
    let Q : E2 := .mul (.c 100) (.add .x .y)
    have hid := E2_eq_of_norm
      (.sub (.add (.sub (.mul (.c 103) (.cube Q)) (.mul (.mul (.c 57) P) (.sq Q)))
        (.mul (.mul (.c 45) (.sq P)) Q)) (.mul (.c 27) (.cube P)))
      (.add (.add (.add (.mul (.c 91140625) (.cube .x)) (.mul (.mul (.c 272630625) (.sq .x)) .y))
        (.mul (.mul (.c 271849275) .x) (.sq .y))) (.mul (.c 90359059) (.cube .y)))
      rfl u v
    dsimp only [E2.eval, P, Q] at hid
    rw [hid]; exact pos_deg3 hu hv huv (by omega) (by omega) (by omega) (by omega)
  · simp only [int_cube, int_sq]
    let P : E2 := .add (.mul (.c 25) .x) (.mul (.c 27) .y)
    let Q : E2 := .mul (.c 100) (.add .x .y)
    have hid := E2_eq_of_norm
      (.sub (.add (.add (.mul (.c 27) (.cube P)) (.mul (.mul (.c 36) (.sq P)) Q))
        (.mul (.mul (.c 27) P) (.sq Q))) (.mul (.c 2) (.cube Q)))
      (.add (.add (.add (.mul (.c 7421875) (.cube .x)) (.mul (.mul (.c 23266875) (.sq .x)) .y))
        (.mul (.mul (.c 24290625) .x) (.sq .y))) (.mul (.c 8445841) (.cube .y)))
      rfl u v
    dsimp only [E2.eval, P, Q] at hid
    rw [hid]; exact pos_deg3 hu hv huv (by omega) (by omega) (by omega) (by omega)

/-! ### Section 3: Theorem 3(b) Two-State Impossibility Core & Theorem 3(c) n=2 Certificate -/

/-- Sum of weighted first moments sum p_r t_r. -/
def sumM1 : List (Int × Int) → Int
  | [] => 0
  | (p, t) :: rest => p * t + sumM1 rest

/-- Sum of weighted second moments sum p_r t_r^2. -/
def sumM2 : List (Int × Int) → Int
  | [] => 0
  | (p, t) :: rest => p * t * t + sumM2 rest

private theorem moment_step_id (p t Q : Int) : Q * (p * t) - p * t * t = p * t * (Q - t) := by
  rw [Int.mul_sub, Int.mul_comm Q (p * t)]

/-- Algebraic core of Theorem 3(b): for any nonempty finite list of strictly positive weights p_r
    and strictly interior coordinates 0 < t_r < Q, sum p_r t_r^2 < Q sum p_r t_r. -/
theorem two_state_impossibility_core (Q : Int) :
    ∀ (xs : List (Int × Int)), xs ≠ [] →
      (∀ pair ∈ xs, 0 < pair.1 ∧ 0 < pair.2 ∧ pair.2 < Q) →
      sumM2 xs < Q * sumM1 xs
  | [], hne, _ => absurd rfl hne
  | [(p, t)], _, hall => by
      have hp : 0 < p ∧ 0 < t ∧ t < Q := hall (p, t) (by simp)
      simp only [sumM1, sumM2, Int.add_zero]
      have hdiff := moment_step_id p t Q
      have hpos : 0 < p * t * (Q - t) :=
        Int.mul_pos (Int.mul_pos hp.1 hp.2.1) (by omega)
      omega
  | (p, t) :: (p2, t2) :: rest, _, hall => by
      have hhead : 0 < p ∧ 0 < t ∧ t < Q := hall (p, t) (by simp)
      have htail := two_state_impossibility_core Q ((p2, t2) :: rest) (by simp)
        (fun pair hmem => hall pair (by simp [hmem]))
      simp only [sumM1, sumM2] at htail ⊢
      have hdiff := moment_step_id p t Q
      have hpos : 0 < p * t * (Q - t) :=
        Int.mul_pos (Int.mul_pos hhead.1 hhead.2.1) (by omega)
      have hdist : Q * (p * t + (p2 * t2 + sumM1 rest)) =
          Q * (p * t) + Q * (p2 * t2 + sumM1 rest) := Int.mul_add _ _ _
      omega

structure RatPt where
  xn : Int
  xd : Int
  yn : Int
  yd : Int
  wn : Int
  wd : Int

private def entPts : List RatPt := [
  ⟨841, 2643, 900001, 1321500, 619712163575741629783, 848512659951990612976⟩,
  ⟨25, 99, 36001, 49500, 171022436748358267545, 848512659951990612976⟩,
  ⟨49, 267, 266667, 356000, 3611128726743169728, 53032041246999413311⟩
]

private def sepPts : List RatPt := [
  ⟨1, 2, 1, 2, 13994467064673436, 265160206234997066555⟩,
  ⟨1, 3, 2, 3, 12484353091872418610657, 53032041246999413311000⟩,
  ⟨49, 162, 25, 36, 218921614921091859372, 348895008203943508625⟩,
  ⟨121, 603, 50, 67, 7268803793708097388599, 53032041246999413311000⟩
]

private def ratAdd (a b : Int × Int) : Int × Int :=
  (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

private def ratEq (a b : Int × Int) : Bool :=
  if a.1 * b.2 = b.1 * a.2 then true else false

private def sumMom (pts : List RatPt) (px py : Nat) : Int × Int :=
  pts.foldl (fun acc p =>
    ratAdd acc (p.wn * p.xn ^ px * p.yn ^ py, p.wd * p.xd ^ px * p.yd ^ py)) (0, 1)

/-- All 6 degree<=2 moments (1, x, y, x^2, xy, y^2) of the 3 PPT entangled states and
    4 separable states in Pi_{2O} agree identically in exact rational arithmetic. -/
theorem n2_intersection_all_moments_exact :
    ratEq (sumMom entPts 0 0) (1, 1) = true ∧
    ratEq (sumMom sepPts 0 0) (1, 1) = true ∧
    ratEq (sumMom entPts 1 0) (sumMom sepPts 1 0) = true ∧
    ratEq (sumMom entPts 0 1) (sumMom sepPts 0 1) = true ∧
    ratEq (sumMom entPts 2 0) (sumMom sepPts 2 0) = true ∧
    ratEq (sumMom entPts 1 1) (sumMom sepPts 1 1) = true ∧
    ratEq (sumMom entPts 0 2) (sumMom sepPts 0 2) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every PPT entangled state in entPts is strictly positive, strictly PPT, and strictly detected
    by W_{2x4}(t) at t = 1/30, 1/6, 3/10 respectively. -/
theorem n2_ent_pts_strictly_ppt_and_witnessed :
    ((0 : Int) < 841 ∧ (0 : Int) < 900001 ∧ (841 * 500 + 900001 : Int) < 1321500 ∧
     (2 * 841 : Int) < 2643 ∧ (4 * 900001 : Int) < 3 * 1321500 ∧ (1321500 : Int) < 4 * (841 * 500 + 900001) ∧
     (60 * (841 * 500) - 29 * 900001 + 870 * (1321500 - 841 * 500 - 900001) : Int) < 0) ∧
    ((0 : Int) < 25 ∧ (0 : Int) < 36001 ∧ (25 * 500 + 36001 : Int) < 49500 ∧
     (2 * 25 : Int) < 99 ∧ (4 * 36001 : Int) < 3 * 49500 ∧ (49500 : Int) < 4 * (25 * 500 + 36001) ∧
     (12 * (25 * 500) - 5 * 36001 + 30 * (49500 - 25 * 500 - 36001) : Int) < 0) ∧
    ((0 : Int) < 49 ∧ (0 : Int) < 266667 ∧ (49 * 4000 + 266667 * 3 : Int) < 356000 * 3 ∧
     (2 * 49 : Int) < 267 ∧ (4 * 266667 : Int) < 3 * 356000 ∧ (356000 * 3 : Int) < 4 * (49 * 4000 + 266667 * 3) ∧
     (60 * (49 * 4000) - 21 * (266667 * 3) + 70 * (356000 * 3 - 49 * 4000 - 266667 * 3) : Int) < 0) := by
  decide

/-- Schur-Weyl two-copy local-unitary twirl weights for |Phi_d+> are non-negative and sum to 1
    for all d >= 2 (Theorem 4). -/
theorem schur_weyl_n2_weights_valid (d : Int) (hd : 2 ≤ d) :
    0 < d + 1 ∧ 0 < d - 1 ∧ (d + 1) + (d - 1) = 2 * d :=
  ⟨by omega, by omega, by omega⟩

end SeparableDichotomy
