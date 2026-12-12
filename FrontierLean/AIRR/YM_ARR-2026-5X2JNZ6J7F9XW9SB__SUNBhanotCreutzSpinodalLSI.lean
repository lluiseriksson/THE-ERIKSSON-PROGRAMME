/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5X2JNZ6J7F9XW9SB/
  Paper: Spinodal Universality Dichotomy and Sharp 8-Dimensional Spectral-Gap vs. Log-Sobolev Separation for Higher-Rank SU(N) Bhanot-Creutz Lattice Yang-Mills Plaquette Measures
  Source: papers/2026/12/5X/ARR-2026-5X2JNZ6J7F9XW9SB/src/lean/SUNBhanotCreutzSpinodalLSI.lean (2026-12-12)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  SUNBhanotCreutzSpinodalLSI.lean
  Standalone constructive pure-Init Lean 4.36.0 formalization of all universal
  algebraic, Cayley-Hamilton, Casimir-Laplacian, Arrhenius-barrier, and
  zero-cross-term Lyapunov polynomial identities underpinning:

    "Spinodal Universality Dichotomy and Sharp 8-Dimensional Spectral-Gap vs.
     Log-Sobolev Separation for Higher-Rank SU(N) Bhanot-Creutz Lattice
     Yang-Mills Plaquette Measures"

  Author: Lluis Eriksson
  License: MIT
  Dependencies: Lean 4.36.0 Init ONLY (zero Mathlib, zero sorryAx,
                zero Classical.choice, zero Lean.ofReduceBool).

  Scope note:
  - All 15 public theorems are proved constructively over `Int`:
    Theorems 1-13 and 15 are cleared-denominator multivariate polynomial
    identities (algebraic regroupings, factorizations, and substitutions of
    hand-derived coefficients from the manuscript's Lie-theoretic, Taylor, and
    Casimir derivations) proved by a self-contained constructive nested-Horner
    polynomial ring normalizer (`P1`/`P2`/`P3`, `E1`/`E3`) checked by kernel
    `rfl` (with `omega` / integer ring steps where needed), and Theorem 14
    verifies the five cleared-denominator integer inequalities for the 8D SU(3)
    Hessian convexity ball `B_K(I, 3/5)` by `omega`.
  - The Lie-theoretic completeness identities, Taylor expansions, Riemannian
    Hessian block-diagonalizations, integration-by-parts steps, and global
    analytic bounds are proved analytically in Sections 2-5 of the manuscript
    and are not formalized in Lean.
  - Because a multivariate polynomial in `Z[x_1, ..., x_n]` vanishing on all
    of `Z^n` is the zero polynomial in `Z[x_1, ..., x_n]` and hence vanishes
    identically on `R^n`, Theorems 1-13 and 15 hold identically over `R`;
    and because `Z -> Q -> R` is an order-preserving embedding, the concrete
    constant inequalities of Theorem 14 hold directly over `Q` and `R`.
-/

namespace SUNBhanotCreutzSpinodalLSI

-- ============================================================================
-- 0. Constructive Nested-Horner Polynomial Normalizer (Zero Classical.choice)
--    Variable layers: P1 = Z[x0], P2 = Z[x0][x1], P3 = Z[x0][x1][x2]
-- ============================================================================

private abbrev P1 := List Int

private def eval1 (x : Int) : P1 → Int
  | [] => 0
  | c :: cs => c + x * eval1 x cs

private def add1 : P1 → P1 → P1
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys => (a + b) :: add1 xs ys

private def neg1 : P1 → P1
  | [] => []
  | a :: xs => (-a) :: neg1 xs

private def scale1 (k : Int) : P1 → P1
  | [] => []
  | a :: xs => (k * a) :: scale1 k xs

private def mul1 : P1 → P1 → P1
  | [], _ => []
  | [a], ys => scale1 a ys
  | a :: xs, ys => add1 (scale1 a ys) (0 :: mul1 xs ys)

private def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

private theorem isZeroInt_true {a : Int} (h : isZeroInt a = true) : a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ => cases h

private def trim1 : P1 → P1
  | [] => []
  | a :: xs =>
    match trim1 xs with
    | [] => if isZeroInt a then [] else [a]
    | ys => a :: ys

private theorem eval1_add (x : Int) (xs ys : P1) :
    eval1 x (add1 xs ys) = eval1 x xs + eval1 x ys := by
  induction xs generalizing ys with
  | nil => simp [add1, eval1]
  | cons a xs ih =>
    cases ys with
    | nil => simp [add1, eval1]
    | cons b ys =>
      simp only [add1, eval1, ih, Int.mul_add]
      omega

private theorem eval1_neg (x : Int) (xs : P1) :
    eval1 x (neg1 xs) = -eval1 x xs := by
  induction xs with
  | nil => simp [neg1, eval1]
  | cons a xs ih =>
    simp only [neg1, eval1, ih, Int.mul_neg]
    omega

private theorem eval1_scale (x k : Int) (xs : P1) :
    eval1 x (scale1 k xs) = k * eval1 x xs := by
  induction xs with
  | nil => simp [scale1, eval1]
  | cons a xs ih =>
    simp only [scale1, eval1, ih, Int.mul_add]
    have h : x * (k * eval1 x xs) = k * (x * eval1 x xs) := by ac_rfl
    rw [h]

private theorem eval1_mul (x : Int) (xs ys : P1) :
    eval1 x (mul1 xs ys) = eval1 x xs * eval1 x ys := by
  induction xs with
  | nil => simp [mul1, eval1]
  | cons a xs ih =>
    cases xs with
    | nil => simp [mul1, eval1_scale, eval1]
    | cons b bs =>
      simp only [mul1, eval1_add, eval1_scale, eval1, ih, Int.add_mul, Int.zero_add, Int.mul_assoc]

private theorem eval1_trim (x : Int) (xs : P1) :
    eval1 x (trim1 xs) = eval1 x xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold trim1
    cases h : trim1 xs with
    | nil =>
      rw [h] at ih
      simp only [eval1] at ih
      cases ha : isZeroInt a
      · simp [eval1, ← ih]
      · have ha0 : a = 0 := isZeroInt_true ha
        subst ha0; simp [eval1, ← ih]
    | cons y ys =>
      rw [h] at ih
      simp only [eval1] at ih ⊢
      rw [← ih]

private abbrev P2 := List P1

private def eval2 (x0 x1 : Int) : P2 → Int
  | [] => 0
  | c :: cs => eval1 x0 c + x1 * eval2 x0 x1 cs

private def add2 : P2 → P2 → P2
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys => add1 a b :: add2 xs ys

private def neg2 : P2 → P2
  | [] => []
  | a :: xs => neg1 a :: neg2 xs

private def scale2 (k : P1) (ys : P2) : P2 :=
  match k with
  | [] => []
  | _ => ys.map (mul1 k)

private def mul2 : P2 → P2 → P2
  | [], _ => []
  | a :: xs, ys => add2 (scale2 a ys) ([] :: mul2 xs ys)

private def trim2 : P2 → P2
  | [] => []
  | a :: xs =>
    let a' := trim1 a
    match trim2 xs with
    | [] => if a'.isEmpty then [] else [a']
    | ys => a' :: ys

private theorem eval2_add (x0 x1 : Int) (xs ys : P2) :
    eval2 x0 x1 (add2 xs ys) = eval2 x0 x1 xs + eval2 x0 x1 ys := by
  induction xs generalizing ys with
  | nil => simp [add2, eval2]
  | cons a xs ih =>
    cases ys with
    | nil => simp [add2, eval2]
    | cons b ys =>
      simp only [add2, eval2, eval1_add, ih, Int.mul_add]
      omega

private theorem eval2_neg (x0 x1 : Int) (xs : P2) :
    eval2 x0 x1 (neg2 xs) = -eval2 x0 x1 xs := by
  induction xs with
  | nil => simp [neg2, eval2]
  | cons a xs ih =>
    simp only [neg2, eval2, eval1_neg, ih, Int.mul_neg]
    omega

private theorem eval2_scale (x0 x1 : Int) (k : P1) (xs : P2) :
    eval2 x0 x1 (scale2 k xs) = eval1 x0 k * eval2 x0 x1 xs := by
  cases k with
  | nil => simp [scale2, eval1, eval2]
  | cons k0 ks =>
    induction xs with
    | nil => simp [scale2, eval2]
    | cons a xs ih =>
      simp only [scale2, List.map_cons, eval2, eval1_mul, Int.mul_add] at ih ⊢
      rw [ih]
      have h : x1 * (eval1 x0 (k0 :: ks) * eval2 x0 x1 xs) = eval1 x0 (k0 :: ks) * (x1 * eval2 x0 x1 xs) := by ac_rfl
      rw [h]

private theorem eval2_mul (x0 x1 : Int) (xs ys : P2) :
    eval2 x0 x1 (mul2 xs ys) = eval2 x0 x1 xs * eval2 x0 x1 ys := by
  induction xs with
  | nil => simp [mul2, eval2]
  | cons a xs ih =>
    simp only [mul2, eval2_add, eval2_scale, eval2, eval1, ih, Int.add_mul, Int.zero_add, Int.mul_assoc]

private theorem eval2_trim (x0 x1 : Int) (xs : P2) :
    eval2 x0 x1 (trim2 xs) = eval2 x0 x1 xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold trim2
    dsimp only
    cases h : trim2 xs with
    | nil =>
      rw [h] at ih
      simp only [eval2] at ih
      cases ha : trim1 a with
      | nil =>
        have ha0 : eval1 x0 a = 0 := by rw [← eval1_trim, ha]; rfl
        simp [List.isEmpty, eval2, ha0, ← ih]
      | cons h1 t1 =>
        have ha1 : eval1 x0 (h1 :: t1) = eval1 x0 a := by rw [← ha, eval1_trim]
        simp [List.isEmpty, eval2, ha1, ← ih]
    | cons y ys =>
      rw [h] at ih
      simp only [eval2, eval1_trim] at ih ⊢
      rw [← ih]

private abbrev P3 := List P2

private def eval3 (x0 x1 x2 : Int) : P3 → Int
  | [] => 0
  | c :: cs => eval2 x0 x1 c + x2 * eval3 x0 x1 x2 cs

private def add3 : P3 → P3 → P3
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys => add2 a b :: add3 xs ys

private def neg3 : P3 → P3
  | [] => []
  | a :: xs => neg2 a :: neg3 xs

private def scale3 (k : P2) (ys : P3) : P3 :=
  match k with
  | [] => []
  | _ => ys.map (mul2 k)

private def mul3 : P3 → P3 → P3
  | [], _ => []
  | a :: xs, ys => add3 (scale3 a ys) ([] :: mul3 xs ys)

private def trim3 : P3 → P3
  | [] => []
  | a :: xs =>
    let a' := trim2 a
    match trim3 xs with
    | [] => if a'.isEmpty then [] else [a']
    | ys => a' :: ys

private theorem eval3_add (x0 x1 x2 : Int) (xs ys : P3) :
    eval3 x0 x1 x2 (add3 xs ys) = eval3 x0 x1 x2 xs + eval3 x0 x1 x2 ys := by
  induction xs generalizing ys with
  | nil => simp [add3, eval3]
  | cons a xs ih =>
    cases ys with
    | nil => simp [add3, eval3]
    | cons b ys =>
      simp only [add3, eval3, eval2_add, ih, Int.mul_add]
      omega

private theorem eval3_neg (x0 x1 x2 : Int) (xs : P3) :
    eval3 x0 x1 x2 (neg3 xs) = -eval3 x0 x1 x2 xs := by
  induction xs with
  | nil => simp [neg3, eval3]
  | cons a xs ih =>
    simp only [neg3, eval3, eval2_neg, ih, Int.mul_neg]
    omega

private theorem eval3_scale (x0 x1 x2 : Int) (k : P2) (xs : P3) :
    eval3 x0 x1 x2 (scale3 k xs) = eval2 x0 x1 k * eval3 x0 x1 x2 xs := by
  cases k with
  | nil => simp [scale3, eval2, eval3]
  | cons k0 ks =>
    induction xs with
    | nil => simp [scale3, eval3]
    | cons a xs ih =>
      simp only [scale3, List.map_cons, eval3, eval2_mul, Int.mul_add] at ih ⊢
      rw [ih]
      have h : x2 * (eval2 x0 x1 (k0 :: ks) * eval3 x0 x1 x2 xs) = eval2 x0 x1 (k0 :: ks) * (x2 * eval3 x0 x1 x2 xs) := by ac_rfl
      rw [h]

private theorem eval3_mul (x0 x1 x2 : Int) (xs ys : P3) :
    eval3 x0 x1 x2 (mul3 xs ys) = eval3 x0 x1 x2 xs * eval3 x0 x1 x2 ys := by
  induction xs with
  | nil => simp [mul3, eval3]
  | cons a xs ih =>
    simp only [mul3, eval3_add, eval3_scale, eval3, eval2, ih, Int.add_mul, Int.zero_add, Int.mul_assoc]

private theorem eval3_trim (x0 x1 x2 : Int) (xs : P3) :
    eval3 x0 x1 x2 (trim3 xs) = eval3 x0 x1 x2 xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold trim3
    dsimp only
    cases h : trim3 xs with
    | nil =>
      rw [h] at ih
      simp only [eval3] at ih
      cases ha : trim2 a with
      | nil =>
        have ha0 : eval2 x0 x1 a = 0 := by rw [← eval2_trim, ha]; rfl
        simp [List.isEmpty, eval3, ha0, ← ih]
      | cons h1 t1 =>
        have ha1 : eval2 x0 x1 (h1 :: t1) = eval2 x0 x1 a := by rw [← ha, eval2_trim]
        simp [List.isEmpty, eval3, ha1, ← ih]
    | cons y ys =>
      rw [h] at ih
      simp only [eval3, eval2_trim] at ih ⊢
      rw [← ih]

private inductive E1 where
  | c (k : Int)
  | x
  | add (a b : E1)
  | sub (a b : E1)
  | neg (a : E1)
  | mul (a b : E1)

private instance : Add E1 := ⟨E1.add⟩
private instance : Sub E1 := ⟨E1.sub⟩
private instance : Neg E1 := ⟨E1.neg⟩
private instance : Mul E1 := ⟨E1.mul⟩

private def evalE1 (x : Int) : E1 → Int
  | .c k => k
  | .x => x
  | .add a b => evalE1 x a + evalE1 x b
  | .sub a b => evalE1 x a - evalE1 x b
  | .neg a => -evalE1 x a
  | .mul a b => evalE1 x a * evalE1 x b

@[simp] private theorem evalE1_add_op (x : Int) (a b : E1) : evalE1 x (a + b) = evalE1 x a + evalE1 x b := rfl
@[simp] private theorem evalE1_sub_op (x : Int) (a b : E1) : evalE1 x (a - b) = evalE1 x a - evalE1 x b := rfl
@[simp] private theorem evalE1_neg_op (x : Int) (a : E1) : evalE1 x (-a) = -evalE1 x a := rfl
@[simp] private theorem evalE1_mul_op (x : Int) (a b : E1) : evalE1 x (a * b) = evalE1 x a * evalE1 x b := rfl

private def toP1 : E1 → P1
  | .c k => [k]
  | .x => [0, 1]
  | .add a b => add1 (toP1 a) (toP1 b)
  | .sub a b => add1 (toP1 a) (neg1 (toP1 b))
  | .neg a => neg1 (toP1 a)
  | .mul a b => mul1 (toP1 a) (toP1 b)

private theorem eval1_toP1 (x : Int) (e : E1) :
    eval1 x (toP1 e) = evalE1 x e := by
  induction e with
  | c k => simp [toP1, eval1, evalE1]
  | x => simp [toP1, eval1, evalE1]
  | add a b iha ihb => simp [toP1, eval1_add, evalE1, iha, ihb]
  | sub a b iha ihb =>
    simp only [toP1, eval1_add, eval1_neg, evalE1, iha, ihb]
    omega
  | neg a iha => simp [toP1, eval1_neg, evalE1, iha]
  | mul a b iha ihb => simp [toP1, eval1_mul, evalE1, iha, ihb]

private theorem poly1_eq (x : Int) (e1 e2 : E1) (h : trim1 (toP1 e1) = trim1 (toP1 e2)) :
    evalE1 x e1 = evalE1 x e2 := by
  rw [← eval1_toP1 x e1, ← eval1_toP1 x e2, ← eval1_trim x (toP1 e1), ← eval1_trim x (toP1 e2), h]

private inductive E3 where
  | c (k : Int)
  | x0 | x1 | x2
  | add (a b : E3)
  | sub (a b : E3)
  | neg (a : E3)
  | mul (a b : E3)

private instance : Add E3 := ⟨E3.add⟩
private instance : Sub E3 := ⟨E3.sub⟩
private instance : Neg E3 := ⟨E3.neg⟩
private instance : Mul E3 := ⟨E3.mul⟩

private def evalE3 (x0 x1 x2 : Int) : E3 → Int
  | .c k => k
  | .x0 => x0
  | .x1 => x1
  | .x2 => x2
  | .add a b => evalE3 x0 x1 x2 a + evalE3 x0 x1 x2 b
  | .sub a b => evalE3 x0 x1 x2 a - evalE3 x0 x1 x2 b
  | .neg a => -evalE3 x0 x1 x2 a
  | .mul a b => evalE3 x0 x1 x2 a * evalE3 x0 x1 x2 b

@[simp] private theorem evalE3_add_op (x0 x1 x2 : Int) (a b : E3) : evalE3 x0 x1 x2 (a + b) = evalE3 x0 x1 x2 a + evalE3 x0 x1 x2 b := rfl
@[simp] private theorem evalE3_sub_op (x0 x1 x2 : Int) (a b : E3) : evalE3 x0 x1 x2 (a - b) = evalE3 x0 x1 x2 a - evalE3 x0 x1 x2 b := rfl
@[simp] private theorem evalE3_neg_op (x0 x1 x2 : Int) (a : E3) : evalE3 x0 x1 x2 (-a) = -evalE3 x0 x1 x2 a := rfl
@[simp] private theorem evalE3_mul_op (x0 x1 x2 : Int) (a b : E3) : evalE3 x0 x1 x2 (a * b) = evalE3 x0 x1 x2 a * evalE3 x0 x1 x2 b := rfl

private def toP3 : E3 → P3
  | .c k => [[[k]]]
  | .x0 => [[[0, 1]]]
  | .x1 => [[[], [1]]]
  | .x2 => [[], [[1]]]
  | .add a b => add3 (toP3 a) (toP3 b)
  | .sub a b => add3 (toP3 a) (neg3 (toP3 b))
  | .neg a => neg3 (toP3 a)
  | .mul a b => mul3 (toP3 a) (toP3 b)

private theorem eval3_toP3 (x0 x1 x2 : Int) (e : E3) :
    eval3 x0 x1 x2 (toP3 e) = evalE3 x0 x1 x2 e := by
  induction e with
  | c k => simp [toP3, eval3, eval2, eval1, evalE3]
  | x0 => simp [toP3, eval3, eval2, eval1, evalE3]
  | x1 => simp [toP3, eval3, eval2, eval1, evalE3]
  | x2 => simp [toP3, eval3, eval2, eval1, evalE3]
  | add a b iha ihb => simp [toP3, eval3_add, evalE3, iha, ihb]
  | sub a b iha ihb =>
    simp only [toP3, eval3_add, eval3_neg, evalE3, iha, ihb]
    omega
  | neg a iha => simp [toP3, eval3_neg, evalE3, iha]
  | mul a b iha ihb => simp [toP3, eval3_mul, evalE3, iha, ihb]

private theorem poly3_eq (x0 x1 x2 : Int) (e1 e2 : E3) (h : trim3 (toP3 e1) = trim3 (toP3 e2)) :
    evalE3 x0 x1 x2 e1 = evalE3 x0 x1 x2 e2 := by
  rw [← eval3_toP3 x0 x1 x2 e1, ← eval3_toP3 x0 x1 x2 e2,
      ← eval3_trim x0 x1 x2 (toP3 e1), ← eval3_trim x0 x1 x2 (toP3 e2), h]

-- ============================================================================
-- 1. Universal All-N Identities (Theorems 1-2)
-- ============================================================================

/-- Theorem 1: Universal all-N completion of the square for Bhanot-Creutz:
    for Tr(g) = r + i*im, 4*bA*(-bF*r - bA*(r^2 + im^2)) = -((2*bA*r + bF)^2 + (2*bA*im)^2) + bF^2. -/
theorem all_n_square_completion_exact (r im bF bA : Int) :
    4 * bA * (-bF * r - bA * (r * r + im * im))
      = -((2 * bA * r + bF) * (2 * bA * r + bF) + (2 * bA * im) * (2 * bA * im)) + bF * bF := by
  have h1 : 4 * bA * (-bF * r - bA * (r * r))
      = -((2 * bA * r + bF) * (2 * bA * r + bF)) + bF * bF := by
    have hp := poly3_eq r bF bA
      ((E3.c 4 * E3.x2) * ((-E3.x1) * E3.x0 - E3.x2 * (E3.x0 * E3.x0)))
      (-((E3.c 2 * E3.x2 * E3.x0 + E3.x1) * (E3.c 2 * E3.x2 * E3.x0 + E3.x1)) + E3.x1 * E3.x1)
      rfl
    simpa [evalE3] using hp
  have h2 : 4 * bA * (bA * (im * im)) = (2 * bA * im) * (2 * bA * im) := by
    have hp := poly3_eq im bA 0
      ((E3.c 4 * E3.x1) * (E3.x1 * (E3.x0 * E3.x0)))
      ((E3.c 2 * E3.x1 * E3.x0) * (E3.c 2 * E3.x1 * E3.x0))
      rfl
    simpa [evalE3] using hp
  have hsplit : 4 * bA * (-bF * r - bA * (r * r + im * im))
      = 4 * bA * (-bF * r - bA * (r * r)) - 4 * bA * (bA * (im * im)) := by
    have hp := poly3_eq (4 * bA) (-bF * r - bA * (r * r)) (bA * (im * im))
      (E3.x0 * (E3.x1 - E3.x2))
      (E3.x0 * E3.x1 - E3.x0 * E3.x2)
      rfl
    simp only [evalE3, evalE3_sub_op] at hp
    have hsub : -bF * r - bA * (r * r + im * im) = (-bF * r - bA * (r * r)) - bA * (im * im) := by
      rw [Int.mul_add]; omega
    rw [hsub, hp]
  rw [hsplit, h1, h2]
  omega

/-- Theorem 2: Universal all-N, all-center-sector quartic Tr(H^4) cancellation identity.
    For any N, beta_F, beta_A, c = cos(2*pi*k/N), s2 = Tr(H^2), s4 = Tr(H^4),
    the cleared-denominator even Taylor terms satisfy:
      (12*(bF*c)*s2 - (bF*c)*s4) + (24*(N*bA)*s2 - 6*bA*s2^2 - 2*(N*bA)*s4)
        = (2*(N*bA) + bF*c)*(12*s2 - s4) - 6*bA*s2^2.
    Along every center-spinodal line 2*N*bA + bF*cos(theta_k) = 0, BOTH the quadratic
    s2 term and the quartic s4 term vanish identically across all N >= 2 and every k,
    leaving the universal isotropic quartic -(beta_A / 4) * (Tr H^2)^2. -/
theorem all_n_center_quartic_cancellation_exact (N bF bA c s2 s4 : Int) :
    (12 * (bF * c) * s2 - (bF * c) * s4)
      + (24 * (N * bA) * s2 - 6 * bA * (s2 * s2) - 2 * (N * bA) * s4)
      = (2 * (N * bA) + bF * c) * (12 * s2 - s4) - 6 * bA * (s2 * s2) := by
  have h1 : 12 * (bF * c) * s2 + 24 * (N * bA) * s2 = (2 * (N * bA) + bF * c) * (12 * s2) := by
    have hp := poly3_eq (bF * c) (N * bA) s2
      (E3.c 12 * E3.x0 * E3.x2 + E3.c 24 * E3.x1 * E3.x2)
      ((E3.c 2 * E3.x1 + E3.x0) * (E3.c 12 * E3.x2))
      rfl
    simpa [evalE3] using hp
  have h2 : (bF * c) * s4 + 2 * (N * bA) * s4 = (2 * (N * bA) + bF * c) * s4 := by
    have hp := poly3_eq (bF * c) (N * bA) s4
      (E3.x0 * E3.x2 + E3.c 2 * E3.x1 * E3.x2)
      ((E3.c 2 * E3.x1 + E3.x0) * E3.x2)
      rfl
    simpa [evalE3] using hp
  rw [Int.mul_sub]
  omega

-- ============================================================================
-- 2. SU(3) Cayley-Hamilton & Isotropic Cubic-Gradient Identities (Theorems 3-4)
-- ============================================================================

/-- Theorem 3: For every traceless 3x3 Hermitian matrix with eigenvalues x1 + x2 + x3 = 0,
    2 * (x1^4 + x2^4 + x3^4) = (x1^2 + x2^2 + x3^2)^2. -/
theorem su3_cayley_hamilton_quartic_identity (x1 x2 x3 : Int) (htr : x1 + x2 + x3 = 0) :
    2 * (x1 * x1 * x1 * x1 + x2 * x2 * x2 * x2 + x3 * x3 * x3 * x3)
      = (x1 * x1 + x2 * x2 + x3 * x3) * (x1 * x1 + x2 * x2 + x3 * x3) := by
  have hx3 : x3 = -(x1 + x2) := by omega
  rw [hx3]
  have hp := poly3_eq x1 x2 0
    (E3.c 2 * (E3.x0 * E3.x0 * E3.x0 * E3.x0
      + E3.x1 * E3.x1 * E3.x1 * E3.x1
      + (-(E3.x0 + E3.x1)) * (-(E3.x0 + E3.x1)) * (-(E3.x0 + E3.x1)) * (-(E3.x0 + E3.x1))))
    ((E3.x0 * E3.x0 + E3.x1 * E3.x1 + (-(E3.x0 + E3.x1)) * (-(E3.x0 + E3.x1)))
      * (E3.x0 * E3.x0 + E3.x1 * E3.x1 + (-(E3.x0 + E3.x1)) * (-(E3.x0 + E3.x1))))
    rfl
  simpa [evalE3] using hp

/-- Theorem 4: For every traceless 3x3 matrix with x1 + x2 + x3 = 0, letting s2 = sum x_j^2
    and g_j = 3*x_j^2 - s2 (the traceless projection of grad(Tr H^3)), we have
    2 * (g1^2 + g2^2 + g3^2) = 3 * s2^2, i.e., |grad(Tr H^3)|^2 = (3/2)*(Tr H^2)^2 on su(3). -/
theorem su3_isotropic_cubic_gradient_identity (x1 x2 x3 : Int) (htr : x1 + x2 + x3 = 0) :
    let s2 := x1 * x1 + x2 * x2 + x3 * x3
    let g1 := 3 * (x1 * x1) - s2
    let g2 := 3 * (x2 * x2) - s2
    let g3 := 3 * (x3 * x3) - s2
    2 * (g1 * g1 + g2 * g2 + g3 * g3) = 3 * (s2 * s2) := by
  have hch := su3_cayley_hamilton_quartic_identity x1 x2 x3 htr
  dsimp only
  have hsum :
      let a := x1 * x1
      let b := x2 * x2
      let c := x3 * x3
      let s2 := a + b + c
      (3 * a - s2) * (3 * a - s2) + (3 * b - s2) * (3 * b - s2) + (3 * c - s2) * (3 * c - s2)
        = 9 * (a * a + b * b + c * c) - 3 * (s2 * s2) := by
    have hp := poly3_eq (x1 * x1) (x2 * x2) (x3 * x3)
      ((E3.c 3 * E3.x0 - (E3.x0 + E3.x1 + E3.x2)) * (E3.c 3 * E3.x0 - (E3.x0 + E3.x1 + E3.x2))
        + (E3.c 3 * E3.x1 - (E3.x0 + E3.x1 + E3.x2)) * (E3.c 3 * E3.x1 - (E3.x0 + E3.x1 + E3.x2))
        + (E3.c 3 * E3.x2 - (E3.x0 + E3.x1 + E3.x2)) * (E3.c 3 * E3.x2 - (E3.x0 + E3.x1 + E3.x2)))
      (E3.c 9 * (E3.x0 * E3.x0 + E3.x1 * E3.x1 + E3.x2 * E3.x2)
        - E3.c 3 * ((E3.x0 + E3.x1 + E3.x2) * (E3.x0 + E3.x1 + E3.x2)))
      rfl
    simpa [evalE3] using hp
  dsimp only at hsum
  have ha : x1 * x1 * (x1 * x1) = x1 * x1 * x1 * x1 := by ac_rfl
  have hb : x2 * x2 * (x2 * x2) = x2 * x2 * x2 * x2 := by ac_rfl
  have hc : x3 * x3 * (x3 * x3) = x3 * x3 * x3 * x3 := by ac_rfl
  rw [ha, hb, hc] at hsum
  omega

-- ============================================================================
-- 3. SU(3) Two-Eigenvalue Slice Factorization & Saddle Hessian (Theorems 5-7)
-- ============================================================================

/-- Theorem 5: Exact factorization of dV/dc along the SU(3) two-eigenvalue slice (phi, phi, -2phi),
    where c = cos(phi): -4*alpha*c - 2*alpha - 48*c^2 + 12 = -2*(2*c + 1)*(alpha + 12*c - 6). -/
theorem su3_slice_derivative_factorization (c alpha : Int) :
    -4 * alpha * c - 2 * alpha - 48 * (c * c) + 12 = -2 * (2 * c + 1) * (alpha + 12 * c - 6) := by
  have hp := poly3_eq c alpha 0
    (E3.c (-4) * E3.x1 * E3.x0 - E3.c 2 * E3.x1 - E3.c 48 * (E3.x0 * E3.x0) + E3.c 12)
    (E3.c (-2) * (E3.c 2 * E3.x0 + E3.c 1) * (E3.x1 + E3.c 12 * E3.x0 - E3.c 6))
    rfl
  simpa [evalE3] using hp

/-- Theorem 6: Exact parallel Hessian eigenvalue 3*lambda_para along the saddle curve alpha = 6 - 12*c:
    4*alpha*c^2 + alpha*c - 2*alpha + 72*c^3 - 54*c = 12*(2*c + 1)*(c^2 - 1). -/
theorem su3_hessian_para_at_saddle (c : Int) :
    let alpha := 6 - 12 * c
    4 * alpha * (c * c) + alpha * c - 2 * alpha + 72 * (c * c * c) - 54 * c
      = 12 * (2 * c + 1) * (c * c - 1) := by
  let aE : E1 := E1.c 6 - E1.c 12 * E1.x
  have hp := poly1_eq c
    (E1.c 4 * aE * (E1.x * E1.x) + aE * E1.x - E1.c 2 * aE
      + E1.c 72 * (E1.x * E1.x * E1.x) - E1.c 54 * E1.x)
    (E1.c 12 * (E1.c 2 * E1.x + E1.c 1) * (E1.x * E1.x - E1.c 1))
    rfl
  simpa [evalE1, aE] using hp

/-- Theorem 7: Exact transverse Hessian eigenvalue lambda_perp along the saddle curve alpha = 6 - 12*c:
    alpha*c + 8*c^3 - 6*c + 4 = 4*(c - 1)^2*(2*c + 1). -/
theorem su3_hessian_perp_at_saddle (c : Int) :
    let alpha := 6 - 12 * c
    alpha * c + 8 * (c * c * c) - 6 * c + 4 = 4 * ((c - 1) * (c - 1)) * (2 * c + 1) := by
  let aE : E1 := E1.c 6 - E1.c 12 * E1.x
  have hp := poly1_eq c
    (aE * E1.x + E1.c 8 * (E1.x * E1.x * E1.x) - E1.c 6 * E1.x + E1.c 4)
    (E1.c 4 * ((E1.x - E1.c 1) * (E1.x - E1.c 1)) * (E1.c 2 * E1.x + E1.c 1))
    rfl
  simpa [evalE1, aE] using hp

-- ============================================================================
-- 4. SU(3) Casimir Laplacian, Cubic Arrhenius Barrier & Saddle Switch (Theorems 8-11)
-- ============================================================================

/-- Cleared-denominator slice potential: 1728 * V(u/12, alpha) / beta_A (u = 12*c). -/
def su3SliceV1728 (u alpha : Int) : Int :=
  -alpha * (24 * u * u + 288 * u - 1728) - (16 * u * u * u - 1728 * u + 8640)

/-- Cleared-denominator Casimir Laplacian: 1728 * Delta_K V(u/12, alpha) / beta_A. -/
def su3SliceLap1728 (u alpha : Int) : Int :=
  8 * (8 * alpha * u * u + 96 * alpha * u - 576 * alpha + 12 * u * u * u - 1296 * u + 5184)

/-- Theorem 8: Exact Casimir Laplacian at the saddle c_star = (6 - alpha)/12:
    1728 * Delta_K V(c_star) / beta_A = -32 * alpha * (alpha - 12) * (alpha + 6),
    strictly negative for all alpha > 12. -/
theorem su3_laplacian_at_saddle_identity (alpha : Int) :
    su3SliceLap1728 (6 - alpha) alpha = -32 * alpha * (alpha - 12) * (alpha + 6) := by
  unfold su3SliceLap1728
  let uE : E1 := E1.c 6 - E1.x
  have hp := poly1_eq alpha
    (E1.c 8 * (E1.c 8 * E1.x * uE * uE + E1.c 96 * E1.x * uE - E1.c 576 * E1.x
      + E1.c 12 * uE * uE * uE - E1.c 1296 * uE + E1.c 5184))
    (E1.c (-32) * E1.x * (E1.x - E1.c 12) * (E1.x + E1.c 6))
    rfl
  simpa [evalE1, uE] using hp

/-- Theorem 9: Exact SU(3) cubic Arrhenius barrier out of the center wells omega I, omega^2 I (u = -6):
    1728 * (V(c_star) - V(omega I)) / beta_A = 8 * (12 - alpha)^3,
    i.e., Delta V = (12*beta_A - beta_F)^3 / (216 * beta_A^2). -/
theorem su3_cubic_arrhenius_barrier_identity (alpha : Int) :
    su3SliceV1728 (6 - alpha) alpha - su3SliceV1728 (-6) alpha
      = 8 * ((12 - alpha) * (12 - alpha) * (12 - alpha)) := by
  unfold su3SliceV1728
  let uE : E1 := E1.c 6 - E1.x
  let vStar : E1 := (-E1.x) * (E1.c 24 * uE * uE + E1.c 288 * uE - E1.c 1728)
    - (E1.c 16 * uE * uE * uE - E1.c 1728 * uE + E1.c 8640)
  let vOmega : E1 := (-E1.x) * (E1.c 24 * E1.c (-6) * E1.c (-6) + E1.c 288 * E1.c (-6) - E1.c 1728)
    - (E1.c 16 * E1.c (-6) * E1.c (-6) * E1.c (-6) - E1.c 1728 * E1.c (-6) + E1.c 8640)
  have hp := poly1_eq alpha
    (vStar - vOmega)
    (E1.c 8 * ((E1.c 12 - E1.x) * (E1.c 12 - E1.x) * (E1.c 12 - E1.x)))
    rfl
  simpa [evalE1, uE, vStar, vOmega] using hp

/-- Theorem 10: Exact first-order saddle switch between c_star and CP^2 (u = -12, c = -1):
    1728 * (V(c_star) - V(CP^2)) / beta_A = -8 * alpha * (alpha - 18)^2. -/
theorem su3_saddle_switch_identity (alpha : Int) :
    su3SliceV1728 (6 - alpha) alpha - su3SliceV1728 (-12) alpha
      = -8 * alpha * ((alpha - 18) * (alpha - 18)) := by
  unfold su3SliceV1728
  let uE : E1 := E1.c 6 - E1.x
  let vStar : E1 := (-E1.x) * (E1.c 24 * uE * uE + E1.c 288 * uE - E1.c 1728)
    - (E1.c 16 * uE * uE * uE - E1.c 1728 * uE + E1.c 8640)
  let vCP2 : E1 := (-E1.x) * (E1.c 24 * E1.c (-12) * E1.c (-12) + E1.c 288 * E1.c (-12) - E1.c 1728)
    - (E1.c 16 * E1.c (-12) * E1.c (-12) * E1.c (-12) - E1.c 1728 * E1.c (-12) + E1.c 8640)
  have hp := poly1_eq alpha
    (vStar - vCP2)
    (E1.c (-8) * E1.x * ((E1.x - E1.c 18) * (E1.x - E1.c 18)))
    rfl
  simpa [evalE1, uE, vStar, vCP2] using hp

/-- Theorem 11: Exact subdominance of the identity well I (u = 12) for -6 <= alpha < 0:
    1728 * ((V(CP^2) - V(omega I)) - (V(c_star) - V(I))) / beta_A
      = 8 * (-alpha) * ((6 + alpha) * (42 - alpha) + 396) > 0 for all -6 <= alpha < 0. -/
theorem su3_identity_well_subdominance_identity (alpha : Int) :
    (su3SliceV1728 (-12) alpha - su3SliceV1728 (-6) alpha)
      - (su3SliceV1728 (6 - alpha) alpha - su3SliceV1728 12 alpha)
      = 8 * (-alpha) * ((6 + alpha) * (42 - alpha) + 396) := by
  unfold su3SliceV1728
  let uE : E1 := E1.c 6 - E1.x
  let vStar : E1 := (-E1.x) * (E1.c 24 * uE * uE + E1.c 288 * uE - E1.c 1728)
    - (E1.c 16 * uE * uE * uE - E1.c 1728 * uE + E1.c 8640)
  let vCP2 : E1 := (-E1.x) * (E1.c 24 * E1.c (-12) * E1.c (-12) + E1.c 288 * E1.c (-12) - E1.c 1728)
    - (E1.c 16 * E1.c (-12) * E1.c (-12) * E1.c (-12) - E1.c 1728 * E1.c (-12) + E1.c 8640)
  let vOmega : E1 := (-E1.x) * (E1.c 24 * E1.c (-6) * E1.c (-6) + E1.c 288 * E1.c (-6) - E1.c 1728)
    - (E1.c 16 * E1.c (-6) * E1.c (-6) * E1.c (-6) - E1.c 1728 * E1.c (-6) + E1.c 8640)
  let vId : E1 := (-E1.x) * (E1.c 24 * E1.c 12 * E1.c 12 + E1.c 288 * E1.c 12 - E1.c 1728)
    - (E1.c 16 * E1.c 12 * E1.c 12 * E1.c 12 - E1.c 1728 * E1.c 12 + E1.c 8640)
  have hp := poly1_eq alpha
    ((vCP2 - vOmega) - (vStar - vId))
    (E1.c 8 * (-E1.x) * ((E1.c 6 + E1.x) * (E1.c 42 - E1.x) + E1.c 396))
    rfl
  simpa [evalE1, uE, vStar, vCP2, vOmega, vId] using hp

-- ============================================================================
-- 5. Zero-Cross-Term Lyapunov, Bump Positivity & 8D Hessian Bound (Theorems 12-14)
-- ============================================================================

/-- Theorem 12: Exact inner-product zero-cross-term Lyapunov identity for Phi = (1/2)*V - psi
    in any inner-product space (gVsq = |grad V|^2, gPsq = |grad psi|^2, ip = <grad V, grad psi>):
    4*(<grad V, grad Phi> - |grad Phi|^2) = 2*(gVsq - 2*ip) - (gVsq - 4*ip + 4*gPsq) = gVsq - 4*gPsq. -/
theorem zero_cross_term_lyapunov_identity (gVsq gPsq ip : Int) :
    2 * (gVsq - 2 * ip) - (gVsq - 4 * ip + 4 * gPsq) = gVsq - 4 * gPsq := by
  have hp := poly3_eq gVsq gPsq ip
    (E3.c 2 * (E3.x0 - E3.c 2 * E3.x2) - (E3.x0 - E3.c 4 * E3.x2 + E3.c 4 * E3.x1))
    (E3.x0 - E3.c 4 * E3.x1)
    rfl
  simpa [evalE3] using hp

/-- Theorem 13: Universal polynomial decomposition of the rational Lyapunov bump numerator
    for Delta(psi_1) - |grad psi_1|^2 (with u = M*s_1 and e = 10*eps0):
      10*(7*(1 + u)^2 - 6*u*(1 + u)) - 3*e*u = 70 + 71*u + 10*u^2 + 3*(3 - e)*u.
    As a polynomial identity in Z[u, e], it holds identically over R[u, e], directly yielding
    >= 70 (i.e. 7*(1 + u)^2 - 6*u*(1 + u) - 3*eps0*u >= 7) for all real u >= 0 and eps0 <= 3/10. -/
theorem lyapunov_bump_numerator_identity (u e : Int) :
    10 * (7 * ((1 + u) * (1 + u)) - 6 * u * (1 + u)) - 3 * e * u
      = 70 + 71 * u + 10 * (u * u) + 3 * ((3 - e) * u) := by
  have hp := poly3_eq u e 0
    (E3.c 10 * (E3.c 7 * ((E3.c 1 + E3.x0) * (E3.c 1 + E3.x0)) - E3.c 6 * E3.x0 * (E3.c 1 + E3.x0))
      - E3.c 3 * E3.x1 * E3.x0)
    (E3.c 70 + E3.c 71 * E3.x0 + E3.c 10 * (E3.x0 * E3.x0) + E3.c 3 * ((E3.c 3 - E3.x1) * E3.x0))
    rfl
  simpa [evalE3] using hp

/-- Theorem 14: Exact cleared-denominator arithmetic certification of all five rational
    inequalities in Lemma 4.2 on the 8D SU(3) geodesic convexity ball U = B_K(I, 3/5):
      (1) {s_0 <= 1/8} subset U: 100/361 < 9/25  (2500 < 3249);
      (2) |Im Tr(g)| <= 3*sqrt(3)/5 < 11/10      (108 < 121);
      (3) Root-block adjoint coeff: (123*41 - 11*6*25)/1250 = 3393/1250 >= 5/2 > 3/2;
      (4) Cartan-block adjoint coeff: 2*(123*41 - 33*50 - 9*100 - 81)/2500 = 4824/2500 >= 3/2;
      (5) Fundamental coeff: 41/50 >= 1/4        (164 >= 50). -/
theorem su3_hessian_ball_3_5_exact :
    100 * 25 < 9 * 361
      ∧ 27 * 4 < 11 * 11
      ∧ 123 * 41 - 11 * 6 * 25 ≥ 5 * 625
      ∧ 2 * (123 * 41 - 33 * 50 - 9 * 100 - 81) ≥ 3 * 1250
      ∧ 41 * 4 ≥ 50 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Theorem 15: Exact zero-cancellation SU(3) chord-length potential identity around omega I
    and around I (for r = 3 - s):
    (a) Around omega I: 2*(-bF*(-r/2 - y_sq3/2) - bA*(r^2 + y^2) - (3*bF/2 - 9*bA))
          = (12*bA - bF)*s + bF*y_sq3 - 2*bA*(s^2 + y^2)  (setting r = 3 - s).
    (b) Around I: (-bF*r - bA*(r^2 + y^2)) - (-3*bF - 9*bA) = (bF + 6*bA)*s - bA*(s^2 + y^2). -/
theorem su3_chord_potential_identities (s y ySq3 bF bA : Int) :
    let r := 3 - s
    (bF * (r + ySq3) - 2 * bA * (r * r + y * y) - (3 * bF - 18 * bA)
      = (12 * bA - bF) * s + bF * ySq3 - 2 * bA * (s * s + y * y))
    ∧ ((-bF * r - bA * (r * r + y * y)) - (-3 * bF - 9 * bA)
      = (bF + 6 * bA) * s - bA * (s * s + y * y)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hp := poly3_eq s bF bA
      (E3.x1 * (E3.c 3 - E3.x0) - E3.c 2 * E3.x2 * ((E3.c 3 - E3.x0) * (E3.c 3 - E3.x0)) - (E3.c 3 * E3.x1 - E3.c 18 * E3.x2))
      ((E3.c 12 * E3.x2 - E3.x1) * E3.x0 - E3.c 2 * E3.x2 * (E3.x0 * E3.x0))
      rfl
    simp only [evalE3, evalE3_sub_op] at hp
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  · have hp := poly3_eq s bF bA
      ((-E3.x1) * (E3.c 3 - E3.x0) - E3.x2 * ((E3.c 3 - E3.x0) * (E3.c 3 - E3.x0)) - (E3.c (-3) * E3.x1 - E3.c 9 * E3.x2))
      ((E3.x1 + E3.c 6 * E3.x2) * E3.x0 - E3.x2 * (E3.x0 * E3.x0))
      rfl
    simp only [evalE3, evalE3_sub_op] at hp
    rw [Int.mul_add, Int.mul_add]
    omega

end SUNBhanotCreutzSpinodalLSI
