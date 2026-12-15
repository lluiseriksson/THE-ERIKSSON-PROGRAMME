/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6XT365ZNEX9E9SZ1/
  Paper: Variational Optimal Finite-Size Spectral Gap Criteria, a Saint-Venant Torsional Rigidity Barrier, and Sharp Thresholds on Euclidean, Honeycomb, Triangular, and Kagome Lattices
  Source: papers/2026/12/6X/ARR-2026-6XT365ZNEX9E9SZ1/src/lean/VariationalSpectralGaps/PolyRing.lean (2026-12-15)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Constructive pure-Init Int polynomial reflection engine (univariate & bivariate).
  Zero Mathlib, zero Classical.choice, zero native_decide: all polynomial identities
  and shifted-positivity certificates reduce purely in the Lean 4 kernel via `rfl`.
-/

namespace VariationalSpectralGaps

/-- Exact recursive finite sum `∑_{j=0}^{n-1} f(j)` over `Int`. -/
def sumNat (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumNat f n + f n

/-- Fast O(1) kernel sign checks on `Int` constructors. -/
def intNonneg : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intPos : Int → Bool
  | Int.ofNat (Nat.succ _) => true
  | _ => false

theorem le_of_intNonneg : ∀ a : Int, intNonneg a = true → 0 ≤ a
  | Int.ofNat n, _ => Int.ofNat_le.mpr (Nat.zero_le n)
  | Int.negSucc _, h => by simp [intNonneg] at h

theorem lt_of_intPos : ∀ a : Int, intPos a = true → 0 < a
  | Int.ofNat (Nat.succ n), _ => Int.ofNat_lt.mpr (Nat.succ_pos n)
  | Int.ofNat 0, h => by simp [intPos] at h
  | Int.negSucc _, h => by simp [intPos] at h

/-- Constructive AC coefficient-combining helpers (pure `Init`, zero `Classical.choice`). -/
theorem mul_c2 (c1 c2 c3 a b : Int) (h : c1 * c2 = c3) : (c1 * a) * (c2 * b) = c3 * (a * b) := by
  rw [← h]; ac_rfl

theorem mul_c3 (k c1 c2 c3 a b : Int) (h : c1 * c2 = c3) :
    k * ((c1 * a) * (c2 * b)) = c3 * (k * a * b) := by
  rw [← h]; ac_rfl

theorem mul_k2 (c1 c2 c3 a : Int) (h : c1 * c2 = c3) : c1 * (c2 * a) = c3 * a := by
  rw [← Int.mul_assoc, h]

/-- Univariate polynomial over `Int` in ascending degree order `[a₀, a₁, ..., a_d]`. -/
abbrev Poly := List Int

namespace Poly

def eval (p : Poly) (x : Int) : Int :=
  match p with
  | [] => 0
  | a :: rest => a + x * eval rest x

def const (c : Int) : Poly := [c]
def varX : Poly := [0, 1]

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def neg : Poly → Poly
  | [] => []
  | a :: p => (-a) :: neg p

def sub (p q : Poly) : Poly := add p (neg q)

def scale (c : Int) : Poly → Poly
  | [] => []
  | a :: p => (c * a) :: scale c p

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

def pow (p : Poly) : Nat → Poly
  | 0 => [1]
  | n + 1 => mul p (pow p n)

/-- Strip trailing zeros for canonical equality testing (pure constructor match, zero `Classical.choice`). -/
def trim : Poly → Poly
  | [] => []
  | a :: p =>
    match trim p with
    | [] => match a with
      | Int.ofNat 0 => []
      | _ => [a]
    | t => a :: t

/-- Single-pass `(c + m) * q(m)` with NO duplication of `q` under call-by-name kernel reduction. -/
def mulLinAux (c prev : Int) : Poly → Poly
  | [] => [prev]
  | a :: rest => (c * a + prev) :: mulLinAux c a rest

def mulLin (c : Int) (q : Poly) : Poly :=
  mulLinAux c 0 q

/-- Compute `q(m) = p(m + c)` via Horner substitution (O(d^2), zero exponential blowup). -/
def shift (p : Poly) (c : Int) : Poly :=
  match p with
  | [] => []
  | a :: rest => add [a] (mulLin c (shift rest c))

def allNonneg : Poly → Bool
  | [] => true
  | a :: rest => intNonneg a && allNonneg rest

def isPosHeadNonneg : Poly → Bool
  | [] => false
  | a :: rest => intPos a && allNonneg rest

theorem eval_add : ∀ (p q : Poly) (x : Int), eval (add p q) x = eval p x + eval q x
  | [], q, x => by simp [add, eval]
  | a :: p, [], x => by simp [add, eval]
  | a :: p, b :: q, x => by
    simp only [add, eval, eval_add p q x]
    rw [Int.mul_add]
    omega

theorem eval_neg : ∀ (p : Poly) (x : Int), eval (neg p) x = - eval p x
  | [], x => by simp [neg, eval]
  | a :: p, x => by
    simp only [neg, eval, eval_neg p x]
    rw [Int.mul_neg]
    omega

theorem eval_sub (p q : Poly) (x : Int) : eval (sub p q) x = eval p x - eval q x := by
  rw [sub, eval_add, eval_neg]
  omega

theorem eval_scale : ∀ (c : Int) (p : Poly) (x : Int), eval (scale c p) x = c * eval p x
  | c, [], x => by simp [scale, eval]
  | c, a :: p, x => by
    simp only [scale, eval, eval_scale c p x]
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]

theorem eval_mul : ∀ (p q : Poly) (x : Int), eval (mul p q) x = eval p x * eval q x
  | [], q, x => by simp [mul, eval]
  | a :: p, q, x => by
    simp only [mul, eval_add, eval_scale, eval, eval_mul p q x]
    rw [Int.zero_add, Int.add_mul, Int.mul_assoc]

theorem eval_pow (p : Poly) : ∀ (n : Nat) (x : Int), eval (pow p n) x = (eval p x) ^ n
  | 0, x => by simp [pow, eval]
  | n + 1, x => by
    simp only [pow, eval_mul, eval_pow p n x]
    rw [Int.pow_succ, Int.mul_comm]

theorem eval_trim : ∀ (p : Poly) (x : Int), eval (trim p) x = eval p x
  | [], _ => rfl
  | a :: p, x => by
    simp only [trim]
    have ih := eval_trim p x
    cases h : trim p with
    | nil =>
      rw [h] at ih
      simp only [eval] at ih
      cases a with
      | ofNat n =>
        cases n with
        | zero =>
          simp only [eval, ← ih, Int.mul_zero, Int.add_zero]
          rfl
        | succ k =>
          simp only [eval, ← ih, Int.mul_zero, Int.add_zero]
      | negSucc k =>
        simp only [eval, ← ih, Int.mul_zero, Int.add_zero]
    | cons b bs =>
      rw [h] at ih
      simp only [eval] at ih ⊢
      rw [ih]

theorem eval_eq_of_trim_eq {p q : Poly} (h : trim p = trim q) (x : Int) :
    eval p x = eval q x := by
  rw [← eval_trim p x, ← eval_trim q x, h]

theorem eval_mulLinAux (c : Int) : ∀ (prev : Int) (q : Poly) (m : Int),
    eval (mulLinAux c prev q) m = prev + (m + c) * eval q m
  | prev, [], m => by simp [mulLinAux, eval]
  | prev, a :: rest, m => by
    simp only [mulLinAux, eval, eval_mulLinAux c a rest m]
    have hL : m * (a + (m + c) * eval rest m)
        = m * a + m * (m * eval rest m) + m * (c * eval rest m) := by
      rw [Int.mul_add, Int.add_mul, Int.mul_add, Int.add_assoc]
    have hR : (m + c) * (a + m * eval rest m)
        = m * a + m * (m * eval rest m) + (c * a + c * (m * eval rest m)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hcm : c * (m * eval rest m) = m * (c * eval rest m) := by ac_rfl
    rw [hL, hR, hcm]
    omega

theorem eval_mulLin (c : Int) (q : Poly) (m : Int) :
    eval (mulLin c q) m = (m + c) * eval q m := by
  rw [mulLin, eval_mulLinAux, Int.zero_add]

theorem eval_shift : ∀ (p : Poly) (c m : Int), eval (shift p c) m = eval p (m + c)
  | [], c, m => by simp [shift, eval]
  | a :: rest, c, m => by
    simp only [shift, eval_add, eval_mulLin, eval, eval_shift rest c m]
    omega

theorem eval_nonneg_of_allNonneg : ∀ (p : Poly) (m : Int), 0 ≤ m → allNonneg p = true → 0 ≤ eval p m
  | [], _, _, _ => Int.le_refl 0
  | a :: rest, m, hm, h => by
    simp only [allNonneg] at h
    cases h1 : intNonneg a with
    | false => rw [h1, Bool.false_and] at h; exact Bool.noConfusion h
    | true =>
      rw [h1, Bool.true_and] at h
      have ha : 0 ≤ a := le_of_intNonneg a h1
      have ih := eval_nonneg_of_allNonneg rest m hm h
      have hmul : 0 ≤ m * eval rest m := Int.mul_nonneg hm ih
      exact Int.add_nonneg ha hmul

theorem eval_pos_of_isPosHeadNonneg :
    ∀ (p : Poly) (m : Int), 0 ≤ m → isPosHeadNonneg p = true → 0 < eval p m
  | [], _, _, h => Bool.noConfusion h
  | a :: rest, m, hm, h => by
    simp only [isPosHeadNonneg] at h
    cases h1 : intPos a with
    | false => rw [h1, Bool.false_and] at h; exact Bool.noConfusion h
    | true =>
      rw [h1, Bool.true_and] at h
      have ha : 0 < a := lt_of_intPos a h1
      have ih := eval_nonneg_of_allNonneg rest m hm h
      have hmul : 0 ≤ m * eval rest m := Int.mul_nonneg hm ih
      exact Int.add_pos_of_pos_of_nonneg ha hmul

def mulX2 (p : Poly) : Poly := 0 :: 0 :: p
def mulX4 (p : Poly) : Poly := 0 :: 0 :: 0 :: 0 :: p

theorem eval_mulX2 (p : Poly) (x : Int) : eval (mulX2 p) x = x ^ 2 * eval p x := by
  simp only [mulX2, eval, Int.zero_add]
  have h : x ^ 2 = x * x := by rw [Int.pow_succ, Int.pow_one]
  rw [h, Int.mul_assoc]

theorem eval_mulX4 (p : Poly) (x : Int) : eval (mulX4 p) x = x ^ 4 * eval p x := by
  simp only [mulX4, eval, Int.zero_add]
  have h : x ^ 4 = x * (x * (x * x)) := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one]; ac_rfl
  rw [h]; ac_rfl

/-- Universal positivity certificate for ALL integers `x ≥ c`. -/
theorem eval_pos_ge (p : Poly) (c : Int)
    (hcert : isPosHeadNonneg (shift p c) = true)
    (x : Int) (hx : c ≤ x) : 0 < eval p x := by
  have hm : 0 ≤ x - c := Int.sub_nonneg.mpr hx
  have hpos := eval_pos_of_isPosHeadNonneg (shift p c) (x - c) hm hcert
  rw [eval_shift] at hpos
  have heq : x - c + c = x := Int.sub_add_cancel x c
  rw [heq] at hpos
  exact hpos

end Poly

/-- Bivariate polynomial `∑_k P_k(x) * y^k` over `Int`, for inductive sum identities in `(l, n)`. -/
abbrev Poly2 := List Poly

namespace Poly2

def eval (P : Poly2) (x y : Int) : Int :=
  match P with
  | [] => 0
  | p :: rest => Poly.eval p x + y * eval rest x y

theorem eval_zero_nil (rest : Poly2) (x : Int) : eval ([] :: rest) x 0 = 0 := by
  simp [eval, Poly.eval]

def add : Poly2 → Poly2 → Poly2
  | [], Q => Q
  | P, [] => P
  | p :: P, q :: Q => Poly.add p q :: add P Q

def neg : Poly2 → Poly2
  | [] => []
  | p :: P => Poly.neg p :: neg P

def sub (P Q : Poly2) : Poly2 := add P (neg Q)

def scale (c : Poly) : Poly2 → Poly2
  | [] => []
  | p :: P => Poly.mul c p :: scale c P

def mul : Poly2 → Poly2 → Poly2
  | [], _ => []
  | p :: P, Q => add (scale p Q) ([] :: mul P Q)

def trim : Poly2 → Poly2
  | [] => []
  | p :: P =>
    match trim P with
    | [] => match Poly.trim p with
      | [] => []
      | a :: as => [a :: as]
    | T => Poly.trim p :: T

/-- Single-pass `(1 + y) * Q(x, y)` with NO duplication of `Q` under call-by-name kernel reduction. -/
def mulLinYAux (prev : Poly) : Poly2 → Poly2
  | [] => [prev]
  | p :: rest => Poly.add p prev :: mulLinYAux p rest

/-- Substitute `y ↦ y + 1` in `P(x, y)` (O(d^2), zero exponential blowup). -/
def shiftY : Poly2 → Poly2
  | [] => []
  | p :: P => add [p] (mulLinYAux [] (shiftY P))

theorem eval_add : ∀ (P Q : Poly2) (x y : Int), eval (add P Q) x y = eval P x y + eval Q x y
  | [], Q, x, y => by simp [add, eval]
  | p :: P, [], x, y => by simp [add, eval]
  | p :: P, q :: Q, x, y => by
    simp only [add, eval, Poly.eval_add, eval_add P Q x y]
    rw [Int.mul_add]
    omega

theorem eval_neg : ∀ (P : Poly2) (x y : Int), eval (neg P) x y = - eval P x y
  | [], x, y => by simp [neg, eval]
  | p :: P, x, y => by
    simp only [neg, eval, Poly.eval_neg, eval_neg P x y]
    rw [Int.mul_neg]
    omega

theorem eval_sub (P Q : Poly2) (x y : Int) : eval (sub P Q) x y = eval P x y - eval Q x y := by
  rw [sub, eval_add, eval_neg]
  omega

theorem eval_scale : ∀ (c : Poly) (P : Poly2) (x y : Int), eval (scale c P) x y = Poly.eval c x * eval P x y
  | c, [], x, y => by simp [scale, eval]
  | c, p :: P, x, y => by
    simp only [scale, eval, Poly.eval_mul, eval_scale c P x y]
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm y (Poly.eval c x), Int.mul_assoc]

theorem eval_mul : ∀ (P Q : Poly2) (x y : Int), eval (mul P Q) x y = eval P x y * eval Q x y
  | [], Q, x, y => by simp [mul, eval]
  | p :: P, Q, x, y => by
    simp only [mul, eval_add, eval_scale, eval, Poly.eval, eval_mul P Q x y]
    rw [Int.zero_add, Int.add_mul, Int.mul_assoc]

theorem eval_trim : ∀ (P : Poly2) (x y : Int), eval (trim P) x y = eval P x y
  | [], _, _ => rfl
  | p :: P, x, y => by
    simp only [trim]
    have ih := eval_trim P x y
    have hp := Poly.eval_trim p x
    cases h : trim P with
    | nil =>
      rw [h] at ih
      simp only [eval] at ih
      cases hpt : Poly.trim p with
      | nil =>
        rw [hpt] at hp
        simp only [Poly.eval] at hp
        simp only [eval, ← hp, ← ih, Int.mul_zero, Int.add_zero]
      | cons a as =>
        rw [hpt] at hp
        simp only [eval, hp, ← ih, Int.mul_zero, Int.add_zero]
    | cons q qs =>
      rw [h] at ih
      simp only [eval] at ih ⊢
      rw [hp, ih]

theorem eval_eq_of_trim_eq {P Q : Poly2} (h : trim P = trim Q) (x y : Int) :
    eval P x y = eval Q x y := by
  rw [← eval_trim P x y, ← eval_trim Q x y, h]

theorem eval_mulLinYAux : ∀ (prev : Poly) (Q : Poly2) (x y : Int),
    eval (mulLinYAux prev Q) x y = Poly.eval prev x + (y + 1) * eval Q x y
  | prev, [], x, y => by simp [mulLinYAux, eval]
  | prev, p :: rest, x, y => by
    simp only [mulLinYAux, eval, Poly.eval_add, eval_mulLinYAux p rest x y]
    have hL : y * (Poly.eval p x + (y + 1) * eval rest x y)
        = y * Poly.eval p x + y * (y * eval rest x y) + y * eval rest x y := by
      rw [Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_add, Int.add_assoc]
    have hR : (y + 1) * (Poly.eval p x + y * eval rest x y)
        = y * Poly.eval p x + y * (y * eval rest x y) + (Poly.eval p x + y * eval rest x y) := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add]
    rw [hL, hR]
    omega

theorem eval_shiftY : ∀ (P : Poly2) (x y : Int), eval (shiftY P) x y = eval P x (y + 1)
  | [], x, y => by simp [shiftY, eval]
  | p :: P, x, y => by
    simp only [shiftY, eval_add, eval_mulLinYAux, eval, Poly.eval, eval_shiftY P x y]
    omega

/-- Substitute `y ↦ x + c` into `P(x, y)` in a single pass via `Poly.mulLin` (zero duplication). -/
def evalAtLin (P : Poly2) (c : Int) : Poly :=
  match P with
  | [] => []
  | p :: rest => Poly.add p (Poly.mulLin c (evalAtLin rest c))

theorem eval_evalAtLin : ∀ (P : Poly2) (c x : Int),
    Poly.eval (evalAtLin P c) x = eval P x (x + c)
  | [], _, _ => by simp [evalAtLin, Poly.eval, eval]
  | p :: rest, c, x => by
    simp only [evalAtLin, Poly.eval_add, Poly.eval_mulLin, eval, eval_evalAtLin rest c x]

/-- Substitute `y ↦ yPoly(x)` into `P(x, y)`, yielding a univariate `Poly` in `x`. -/
def evalAt (P : Poly2) (yPoly : Poly) : Poly :=
  match P with
  | [] => []
  | p :: rest => Poly.add p (Poly.mul yPoly (evalAt rest yPoly))

theorem eval_evalAt : ∀ (P : Poly2) (yPoly : Poly) (x : Int),
    Poly.eval (evalAt P yPoly) x = eval P x (Poly.eval yPoly x)
  | [], _, _ => by simp [evalAt, Poly.eval, eval]
  | p :: rest, yPoly, x => by
    simp only [evalAt, Poly.eval_add, Poly.eval_mul, eval, eval_evalAt rest yPoly x]

/-- Constructive inductive schema: if `f(l, n)` matches `P(l, n+1) - P(l, n)` and `P(l, 0) = 0`,
    then `scale * sumNat (f l) n = P(l, n)` for ALL `l : Int` and ALL `n : Nat`. -/
theorem sumNat_eq_poly2 (scaleC : Int) (f : Int → Int → Int) (P : Poly2)
    (h0 : ∀ l : Int, eval P l 0 = 0)
    (hstep : ∀ (l n : Int), eval P l (n + 1) - eval P l n = scaleC * f l n) :
    ∀ (l : Int) (n : Nat), scaleC * sumNat (fun j => f l j) n = eval P l n
  | l, 0 => by simp [sumNat, h0 l]
  | l, n + 1 => by
    have ih := sumNat_eq_poly2 scaleC f P h0 hstep l n
    have hs := hstep l (n : Int)
    simp only [sumNat, Int.mul_add, ih]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast]
    omega

end Poly2

end VariationalSpectralGaps
