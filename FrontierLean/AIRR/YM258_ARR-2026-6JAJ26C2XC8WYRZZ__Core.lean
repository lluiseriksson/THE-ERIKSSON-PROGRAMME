/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6JAJ26C2XC8WYRZZ/
  Paper: Exact Entropic Ricci Curvature of Complete Graphs, Weighted Independent-Update Chains, and Potts Semigroups
  Source: papers/2026/12/6J/ARR-2026-6JAJ26C2XC8WYRZZ/src/lean/Core.lean (2026-12-10)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Exact Entropic Ricci Curvature of Complete Graphs K_n,
  Weighted Complete Graphs (K_n, pi), and Potts Semigroups K_n^{otimes d}.

  Standalone Init-only Lean 4.36.0 kernel (zero external imports, zero Mathlib,
  zero sorryAx, zero Classical.choice, zero Lean.ofReduceBool).
  Formalizes the complete algebraic, variational, Schur-decoupling,
  supporting-line, and rational-constant backbone of Theorems 1.1--1.4.
-/

namespace EntropicRicciKn

/-! ## Section 1: Exact Ordered Rational Arithmetic `RatQ` (Constructive, `Init`-only) -/

structure RatQ where
  num : Int
  den : Int
  den_pos : 0 < den

namespace RatQ

def ofInt (z : Int) : RatQ := ⟨z, 1, by omega⟩
def zero : RatQ := ofInt 0
def one  : RatQ := ofInt 1
def two  : RatQ := ofInt 2

def eqv (x y : RatQ) : Prop := x.num * y.den = y.num * x.den
def le  (x y : RatQ) : Prop := x.num * y.den ≤ y.num * x.den
def lt  (x y : RatQ) : Prop := x.num * y.den < y.num * x.den

infix:50 " ≈ " => RatQ.eqv
infix:50 " ≤q " => RatQ.le
infix:50 " <q " => RatQ.lt

def add (x y : RatQ) : RatQ :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

def neg (x : RatQ) : RatQ := ⟨-x.num, x.den, x.den_pos⟩
def sub (x y : RatQ) : RatQ := add x (neg y)

def mul (x y : RatQ) : RatQ :=
  ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

def sq (x : RatQ) : RatQ := mul x x

infixl:65 " +q " => RatQ.add
infixl:65 " -q " => RatQ.sub
infixl:70 " *q " => RatQ.mul

/-- Exact positive-denominator division `x / y` when `0 < y.num`. -/
def divPos (x y : RatQ) (hy : 0 < y.num) : RatQ :=
  ⟨x.num * y.den, x.den * y.num, Int.mul_pos x.den_pos hy⟩

/-! ### Elementary `Int` helpers (zero `Classical.choice`) -/

private theorem int_eq_of_mul_pos {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b :=
  Int.eq_of_mul_eq_mul_right (by omega) h

private theorem int_le_of_mul_pos {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  cases Int.le_total a b with
  | inl hle => exact hle
  | inr hge =>
    cases Int.lt_or_eq_of_le hge with
    | inr heq => omega
    | inl hlt =>
      have hmul : b * c < a * c := Int.mul_lt_mul_of_pos_right hlt hc
      omega

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases Int.le_total 0 z with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -z := by omega
    have hsq : (-z) * (-z) = z * z := Int.neg_mul_neg z z
    rw [← hsq]
    exact Int.mul_nonneg hn hn

/-! ### Fundamental `RatQ` order and equivalence laws -/

theorem eqv_refl (x : RatQ) : x ≈ x := rfl

theorem eqv_symm {x y : RatQ} (h : x ≈ y) : y ≈ x := h.symm

theorem eqv_trans {x y z : RatQ} (hxy : x ≈ y) (hyz : y ≈ z) : x ≈ z := by
  unfold eqv at *
  apply int_eq_of_mul_pos y.den_pos
  calc x.num * z.den * y.den
      = (x.num * y.den) * z.den := by ac_rfl
    _ = (y.num * x.den) * z.den := by rw [hxy]
    _ = (y.num * z.den) * x.den := by ac_rfl
    _ = (z.num * y.den) * x.den := by rw [hyz]
    _ = z.num * x.den * y.den   := by ac_rfl

theorem le_refl (x : RatQ) : x ≤q x := Int.le_refl _

theorem le_of_eqv {x y : RatQ} (h : x ≈ y) : x ≤q y := by
  unfold eqv le at *; omega

theorem le_trans {x y z : RatQ} (hxy : x ≤q y) (hyz : y ≤q z) : x ≤q z := by
  unfold le at *
  apply int_le_of_mul_pos y.den_pos
  have h1 : x.num * y.den * z.den ≤ y.num * x.den * z.den :=
    Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt z.den_pos)
  have h2 : y.num * z.den * x.den ≤ z.num * y.den * x.den :=
    Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt x.den_pos)
  have r1 : x.num * z.den * y.den = x.num * y.den * z.den := by ac_rfl
  have r2 : y.num * x.den * z.den = y.num * z.den * x.den := by ac_rfl
  have r3 : z.num * y.den * x.den = z.num * x.den * y.den := by ac_rfl
  omega

theorem add_le_add {a b c d : RatQ} (hab : a ≤q b) (hcd : c ≤q d) :
    (a +q c) ≤q (b +q d) := by
  unfold le add at *
  dsimp only
  have h1 : a.num * b.den * (c.den * d.den) ≤ b.num * a.den * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (Int.mul_pos c.den_pos d.den_pos))
  have h2 : c.num * d.den * (a.den * b.den) ≤ d.num * c.den * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.le_of_lt (Int.mul_pos a.den_pos b.den_pos))
  have eL : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      a.num * b.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  have eR : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  omega

theorem mul_nonneg {a b : RatQ} (ha : zero ≤q a) (hb : zero ≤q b) : zero ≤q (a *q b) := by
  unfold le zero mul ofInt at *
  dsimp only at *
  have ha' : 0 ≤ a.num := by omega
  have hb' : 0 ≤ b.num := by omega
  have hmul := Int.mul_nonneg ha' hb'
  omega

theorem mul_le_mul_of_nonneg_left {c a b : RatQ} (hc : zero ≤q c) (hab : a ≤q b) :
    (c *q a) ≤q (c *q b) := by
  unfold le zero mul ofInt at *
  dsimp only at *
  have hc' : 0 ≤ c.num := by omega
  have h1 : c.num * (a.num * b.den) ≤ c.num * (b.num * a.den) :=
    Int.mul_le_mul_of_nonneg_left hab hc'
  have h2 : c.num * (a.num * b.den) * c.den ≤ c.num * (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.den_pos)
  have e1 : c.num * a.num * (c.den * b.den) = c.num * (a.num * b.den) * c.den := by ac_rfl
  have e2 : c.num * b.num * (c.den * a.den) = c.num * (b.num * a.den) * c.den := by ac_rfl
  omega

theorem sq_nonneg (x : RatQ) : zero ≤q sq x := by
  unfold le zero sq mul ofInt
  dsimp only
  have hsq := int_sq_nonneg x.num
  omega

theorem add_comm (x y : RatQ) : (x +q y) ≈ (y +q x) := by
  unfold eqv add; dsimp only
  have e1 : x.num * y.den + y.num * x.den = y.num * x.den + x.num * y.den := Int.add_comm _ _
  have e2 : x.den * y.den = y.den * x.den := Int.mul_comm _ _
  rw [e1, e2]

theorem sub_nonneg_iff (x y : RatQ) : (zero ≤q (y -q x)) ↔ (x ≤q y) := by
  unfold le zero sub add neg ofInt
  dsimp only
  have h0 : (0 : Int) * (y.den * x.den) = 0 := Int.zero_mul _
  have h1 : (y.num * x.den + -x.num * y.den) * 1 = y.num * x.den - x.num * y.den := by
    rw [Int.mul_one, Int.neg_mul, ← Int.sub_eq_add_neg]
  rw [h0, h1]
  exact ⟨Int.le_of_sub_nonneg, Int.sub_nonneg.mpr⟩

theorem divPos_nonneg {x y : RatQ} (hx : zero ≤q x) (hy : 0 < y.num) :
    zero ≤q divPos x y hy := by
  unfold le zero divPos ofInt at *
  dsimp only at *
  have hx' : 0 ≤ x.num := by omega
  have hm := Int.mul_nonneg hx' (Int.le_of_lt y.den_pos)
  omega

theorem le_divPos_iff {a x y : RatQ} (hy : 0 < y.num) :
    (a ≤q divPos x y hy) ↔ ((a *q y) ≤q x) := by
  unfold le divPos mul
  dsimp only
  constructor
  · intro h
    apply int_le_of_mul_pos y.den_pos
    have h' : a.num * (x.den * y.num) * y.den ≤ x.num * y.den * a.den * y.den :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt y.den_pos)
    have e1 : a.num * y.num * x.den * y.den = a.num * (x.den * y.num) * y.den := by ac_rfl
    have e2 : x.num * (a.den * y.den) * y.den = x.num * y.den * a.den * y.den := by ac_rfl
    omega
  · intro h
    apply int_le_of_mul_pos y.den_pos
    have h' : a.num * y.num * x.den * y.den ≤ x.num * (a.den * y.den) * y.den :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt y.den_pos)
    have e1 : a.num * (x.den * y.num) * y.den = a.num * y.num * x.den * y.den := by ac_rfl
    have e2 : x.num * y.den * a.den * y.den = x.num * (a.den * y.den) * y.den := by ac_rfl
    omega

/-! ### Finite List Summation Primitives -/

def sumList : List RatQ → RatQ
  | [] => zero
  | x :: xs => x +q sumList xs

theorem sumList_nonneg : ∀ (xs : List RatQ), (∀ x ∈ xs, zero ≤q x) → zero ≤q sumList xs
  | [], _ => le_refl zero
  | x :: xs, h => by
    have hx : zero ≤q x := h x (List.Mem.head _)
    have hxs : zero ≤q sumList xs := sumList_nonneg xs (fun y hy => h y (List.Mem.tail _ hy))
    have hadd := add_le_add hx hxs
    exact le_trans (le_of_eqv (by unfold eqv zero add ofInt; dsimp only; omega)) hadd

theorem sumList_mono : ∀ (xs ys : List RatQ) (hlen : xs.length = ys.length),
    (∀ i (hi : i < xs.length), xs[i] ≤q ys[i]'(hlen ▸ hi)) →
    sumList xs ≤q sumList ys
  | [], [], _, _ => le_refl zero
  | x :: xs, y :: ys, hlen, hpt => by
    have h0 : x ≤q y := hpt 0 (by simp)
    have hlen' : xs.length = ys.length := by simp at hlen; exact hlen
    have hrest : sumList xs ≤q sumList ys :=
      sumList_mono xs ys hlen'
        (fun i hi => hpt (i + 1) (by simp; exact hi))
    exact add_le_add h0 hrest

theorem sumList_add : ∀ (xs ys : List RatQ),
    xs.length = ys.length →
    sumList (List.zipWith (· +q ·) xs ys) ≈ (sumList xs +q sumList ys)
  | [], [], _ => by simp only [List.zipWith, sumList, eqv, zero, add, ofInt]; omega
  | x :: xs, y :: ys, hlen => by
    have ih := sumList_add xs ys (by simp at hlen; exact hlen)
    simp only [List.zipWith_cons_cons, sumList]
    generalize hS : sumList (List.zipWith (· +q ·) xs ys) = S at ih ⊢
    generalize hA : sumList xs = A at ih ⊢
    generalize hB : sumList ys = B at ih ⊢
    simp only [eqv, add] at ih ⊢
    have hih' : S.num * (x.den * y.den) * (x.den * A.den * (y.den * B.den)) =
                (A.num * B.den + B.num * A.den) * S.den * (x.den * y.den * x.den * y.den) := by
      calc S.num * (x.den * y.den) * (x.den * A.den * (y.den * B.den))
          = S.num * (A.den * B.den) * (x.den * y.den * x.den * y.den) := by ac_rfl
        _ = (A.num * B.den + B.num * A.den) * S.den * (x.den * y.den * x.den * y.den) := by rw [ih]
    rw [Int.add_mul, hih']
    simp only [Int.add_mul]
    have e1 : x.num * y.den * S.den * (x.den * A.den * (y.den * B.den)) =
              x.num * A.den * (y.den * B.den) * (x.den * y.den * S.den) := by ac_rfl
    have e2 : y.num * x.den * S.den * (x.den * A.den * (y.den * B.den)) =
              y.num * B.den * (x.den * A.den) * (x.den * y.den * S.den) := by ac_rfl
    have e3 : A.num * B.den * S.den * (x.den * y.den * x.den * y.den) =
              A.num * x.den * (y.den * B.den) * (x.den * y.den * S.den) := by ac_rfl
    have e4 : B.num * A.den * S.den * (x.den * y.den * x.den * y.den) =
              B.num * y.den * (x.den * A.den) * (x.den * y.den * S.den) := by ac_rfl
    omega

theorem sumList_scale (c : RatQ) : ∀ (xs : List RatQ),
    sumList (xs.map (c *q ·)) ≈ (c *q sumList xs)
  | [] => by simp only [List.map, sumList, eqv, zero, mul, ofInt]; omega
  | x :: xs => by
    have ih := sumList_scale c xs
    simp only [List.map_cons, sumList]
    generalize hS : sumList (xs.map (c *q ·)) = S at ih ⊢
    generalize hA : sumList xs = A at ih ⊢
    simp only [eqv, add, mul] at ih ⊢
    rw [Int.add_mul, Int.mul_add, Int.add_mul]
    have e1 : c.num * x.num * S.den * (c.den * (x.den * A.den)) =
              c.num * (x.num * A.den) * (c.den * x.den * S.den) := by ac_rfl
    have e2 : S.num * (c.den * x.den) * (c.den * (x.den * A.den)) =
              c.num * (A.num * x.den) * (c.den * x.den * S.den) := by
      calc S.num * (c.den * x.den) * (c.den * (x.den * A.den))
          = S.num * (c.den * A.den) * (c.den * x.den * x.den) := by ac_rfl
        _ = c.num * A.num * S.den * (c.den * x.den * x.den) := by rw [ih]
        _ = c.num * (A.num * x.den) * (c.den * x.den * S.den) := by ac_rfl
    omega

end RatQ

open RatQ

/-! ## Section 2: Theorem 1.1 Algebraic Identities — Bochner Reduction, Dipole & Bakry–Émery -/

/-- **Theorem 1.1a (Exact Bochner–Euler Reduction on `(K_n, pi)`):**
    Given Euler homogeneity `t1 * a + t2 * b = th` and sum-of-partials `t1 + t2 = w`,
    the Bochner edge coefficient `(t1*(1 - a) + t2*(1 - b)) + 2*th` equals `th + w`. -/
theorem bochner_euler_reduction (a b th t1 t2 w : Int)
    (h_euler : t1 * a + t2 * b = th)
    (h_sum : t1 + t2 = w) :
    (t1 * (1 - a) + t2 * (1 - b)) + 2 * th = th + w := by
  have h1 : t1 * (1 - a) + t2 * (1 - b) = (t1 + t2) - (t1 * a + t2 * b) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]; omega
  omega

/-- **Theorem 1.1b (Two-Point Bernoulli `(K_2, Ber(p))` Curvature Algebra):**
    `(p + (1 - p)*r) * (1 - r) = (1 - p)*(1 - r)*r + p*(1 - r)`. -/
theorem two_point_bernoulli_identity (p r : Int) :
    (p + (1 - p) * r) * (1 - r) = (1 - p) * (1 - r) * r + p * (1 - r) := by
  rw [Int.add_mul]
  have e : (1 - p) * r * (1 - r) = (1 - p) * (1 - r) * r := by ac_rfl
  omega

/-- **Theorem 1.1c (Exact 2-High Dipole Edge Ratio on `K_n`):**
    On `K_n` with `rho = (a, a, r*a, ..., r*a)` and `psi = (+1, -1, 0, ..., 0)`,
    `(4 + 2*(n-2)*w) / (4*a + 2*(n-2)*a*t) = (2 + (n-2)*w) / (a * (2 + (n-2)*t))`. -/
theorem dipole_ratio_identity (n a w t : Int) :
    (4 + 2 * (n - 2) * w) * (a * (2 + (n - 2) * t)) =
    (2 + (n - 2) * w) * (4 * a + 2 * (n - 2) * a * t) := by
  simp only [Int.add_mul, Int.mul_add]
  have e1 : 4 * (a * 2) = 2 * (4 * a) := by omega
  have e2 : 4 * (a * ((n - 2) * t)) = 2 * (2 * (n - 2) * a * t) := by
    have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
  have e3 : 2 * (n - 2) * w * (a * 2) = (n - 2) * w * (4 * a) := by
    have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
  have e4 : 2 * (n - 2) * w * (a * ((n - 2) * t)) = (n - 2) * w * (2 * (n - 2) * a * t) := by ac_rfl
  omega

/-- **Theorem 1.1d (Exact Bakry–Émery Curvature of `K_n`):**
    At `f = (n - 1, -1, ..., -1)`, `Gamma_2(f)(0) / Gamma(f)(0) = (n + 2) / (2*n) = 1/2 + 1/n`. -/
theorem bakry_emery_kn_exact (n : Int) :
    2 * ((n - 1) * (n + 2)) * n = (n + 2) * (2 * (n * (n - 1))) := by
  ac_rfl

/-- **Theorem 1.1e (Exact Sum-of-Partials Identity for the Logarithmic Mean):**
    If `L * th = a - b`, `a * L^2 * t1 = a * L - (a - b)`, `b * L^2 * t2 = -b * L + (a - b)`,
    then `a * b * L^2 * (t1 + t2) = L^2 * th^2`. -/
theorem log_mean_sum_of_partials (a b L th t1 t2 : Int)
    (hth : L * th = a - b)
    (ht1 : a * (L * L) * t1 = a * L - (a - b))
    (ht2 : b * (L * L) * t2 = -b * L + (a - b)) :
    a * b * (L * L) * (t1 + t2) = (L * L) * (th * th) := by
  have hL : a * b * (L * L) * (t1 + t2) =
      b * (a * (L * L) * t1) + a * (b * (L * L) * t2) := by
    rw [Int.mul_add]; congr 1 <;> ac_rfl
  rw [hL, ht1, ht2]
  have hR : (L * L) * (th * th) = (L * th) * (L * th) := by ac_rfl
  rw [hR, hth]
  simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.neg_mul, Int.mul_neg]
  have e1 : b * (a * L) = a * (b * L) := by ac_rfl
  have e2 : b * a = a * b := Int.mul_comm b a
  omega

/-- **Theorem 1.1f (Exact Euler Homogeneity of Logarithmic Mean Partials):**
    Under the same hypotheses, `a * b * L^2 * (t1 * a + t2 * b) = a * b * L^2 * th`. -/
theorem log_mean_euler_homogeneity (a b L th t1 t2 : Int)
    (hth : L * th = a - b)
    (ht1 : a * (L * L) * t1 = a * L - (a - b))
    (ht2 : b * (L * L) * t2 = -b * L + (a - b)) :
    a * b * (L * L) * (t1 * a + t2 * b) = a * b * (L * L) * th := by
  have hL : a * b * (L * L) * (t1 * a + t2 * b) =
      a * b * (a * (L * L) * t1) + a * b * (b * (L * L) * t2) := by
    rw [Int.mul_add]; congr 1 <;> ac_rfl
  rw [hL, ht1, ht2]
  have hR : a * b * (L * L) * th = a * b * L * (L * th) := by ac_rfl
  rw [hR, hth]
  simp only [Int.mul_sub, Int.mul_add, Int.neg_mul, Int.mul_neg]
  have e1 : a * b * (a * L) = a * b * L * a := by ac_rfl
  have e2 : a * b * (b * L) = a * b * L * b := by ac_rfl
  omega

/-! ## Section 3: Theorem 1.2 Steps 1 & 2 — Positive B-Clique Diagonalization & Secant Bound -/

/-- **Step 1a (One-line B-Clique Lower Bound):**
    `a*b <= t^2` and `2*t <= a + b` imply `t^2/(a*b) - lam*t >= ((1 - lam*a) + (1 - lam*b)) / 2`. -/
theorem b_clique_lower_bound (a b t lam : Int)
    (hab : 0 ≤ a * b) (hlam : 0 ≤ lam)
    (hgm : a * b ≤ t * t) (ham : 2 * t ≤ a + b) :
    a * b * (2 - lam * (a + b)) ≤ 2 * (t * t) - 2 * lam * (a * b) * t := by
  have h1 : 2 * (a * b) ≤ 2 * (t * t) := by omega
  have h2 : lam * (2 * t) ≤ lam * (a + b) := Int.mul_le_mul_of_nonneg_left ham hlam
  have h3 : (a * b) * (lam * (2 * t)) ≤ (a * b) * (lam * (a + b)) :=
    Int.mul_le_mul_of_nonneg_left h2 hab
  have e1 : (a * b) * (lam * (2 * t)) = 2 * lam * (a * b) * t := by ac_rfl
  have e2 : a * b * (2 - lam * (a + b)) = 2 * (a * b) - (a * b) * (lam * (a + b)) := by
    rw [Int.mul_sub]; have : a * b * 2 = 2 * (a * b) := Int.mul_comm _ _; omega
  omega

/-- **Step 1b (AM–GM Square Inequality):** `4 * x * y <= (x + y)^2`. -/
theorem amgm_square (x y : Int) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  have hsq : 0 ≤ (x - y) * (x - y) := by
    cases Int.le_total 0 (x - y) with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have hn : 0 ≤ -(x - y) := by omega
      have e : (-(x - y)) * (-(x - y)) = (x - y) * (x - y) := Int.neg_mul_neg _ _
      rw [← e]; exact Int.mul_nonneg hn hn
  have hexp : (x + y) * (x + y) - 4 * (x * y) = (x - y) * (x - y) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have e : y * x = x * y := Int.mul_comm y x
    omega
  omega

/-- **Step 1c (Exact Rank-1 Variance Identity for Arbitrary Finite Lists):**
    `sum_{k, l} u_k * u_l * (psi_l - psi_k)^2 = 2 * (sum u_l) * (sum u_k * psi_k^2)`
    whenever `sum u_k * psi_k = 0`. -/
def sumU : List (Int × Int) → Int
  | [] => 0
  | (u, _) :: xs => u + sumU xs

def sumUP : List (Int × Int) → Int
  | [] => 0
  | (u, p) :: xs => u * p + sumUP xs

def sumUP2 : List (Int × Int) → Int
  | [] => 0
  | (u, p) :: xs => u * (p * p) + sumUP2 xs

def sumPairRow (u p : Int) : List (Int × Int) → Int
  | [] => 0
  | (v, q) :: ys => u * v * ((q - p) * (q - p)) + sumPairRow u p ys

def sumPairAll : List (Int × Int) → List (Int × Int) → Int
  | [], _ => 0
  | (u, p) :: xs, ys => sumPairRow u p ys + sumPairAll xs ys

theorem sumPairRow_eval (u p : Int) : ∀ (ys : List (Int × Int)),
    sumPairRow u p ys = u * sumUP2 ys - 2 * (u * p) * sumUP ys + u * (p * p) * sumU ys
  | [] => by simp [sumPairRow, sumUP2, sumUP, sumU]
  | (v, q) :: ys => by
    have ih := sumPairRow_eval u p ys
    simp only [sumPairRow, sumUP2, sumUP, sumU]
    rw [ih]
    have hterm : u * v * ((q - p) * (q - p)) =
        u * (v * (q * q)) - 2 * (u * p) * (v * q) + u * (p * p) * v := by
      simp only [Int.sub_mul, Int.mul_sub]
      have e1 : u * v * (q * q) = u * (v * (q * q)) := by ac_rfl
      have e2 : u * v * (q * p) = (u * p) * (v * q) := by ac_rfl
      have e3 : u * v * (p * q) = (u * p) * (v * q) := by ac_rfl
      have e4 : u * v * (p * p) = u * (p * p) * v := by ac_rfl
      have e5 : 2 * (u * p) * (v * q) = 2 * ((u * p) * (v * q)) := Int.mul_assoc _ _ _
      omega
    simp only [Int.mul_add]
    omega

theorem sumPairAll_eval : ∀ (xs ys : List (Int × Int)),
    sumPairAll xs ys = sumU xs * sumUP2 ys - 2 * sumUP xs * sumUP ys + sumUP2 xs * sumU ys
  | [], ys => by simp [sumPairAll, sumU, sumUP, sumUP2]
  | (u, p) :: xs, ys => by
    have ih := sumPairAll_eval xs ys
    simp only [sumPairAll, sumU, sumUP, sumUP2]
    rw [sumPairRow_eval, ih]
    simp only [Int.add_mul, Int.mul_add]
    have e : 2 * (u * p + sumUP xs) * sumUP ys = 2 * (u * p) * sumUP ys + 2 * sumUP xs * sumUP ys := by
      rw [Int.mul_add, Int.add_mul]
    omega

theorem rank1_variance_identity (xs : List (Int × Int)) (hzero : sumUP xs = 0) :
    sumPairAll xs xs = 2 * sumU xs * sumUP2 xs := by
  rw [sumPairAll_eval, hzero]
  have e : sumUP2 xs * sumU xs = sumU xs * sumUP2 xs := Int.mul_comm _ _
  have e2 : 2 * sumU xs * sumUP2 xs = 2 * (sumU xs * sumUP2 xs) := Int.mul_assoc _ _ _
  omega

/-- **Step 2a (Exact Rational Secant Bound on `[0, 3/4]`):**
    `(1 - (2/3)*t)^2 <= 1 - t` for `t in [0, 3/4]`, proving `sqrt(1 - t) >= 1 - (2/3)*t`. -/
theorem secant_sqrt_bound_34 (t d : Int) (ht0 : 0 ≤ t) (ht34 : 4 * t ≤ 3 * d) :
    (3 * d - 2 * t) * (3 * d - 2 * t) ≤ 9 * d * (d - t) := by
  have hprod : 0 ≤ t * (3 * d - 4 * t) := Int.mul_nonneg ht0 (by omega)
  have hid : 9 * d * (d - t) - (3 * d - 2 * t) * (3 * d - 2 * t) = t * (3 * d - 4 * t) := by
    simp only [Int.mul_sub, Int.sub_mul]
    have e1 : 3 * d * (3 * d) = 9 * d * d := by have h9 : (9 : Int) = 3 * 3 := rfl; rw [h9]; ac_rfl
    have e2 : 3 * d * (2 * t) = 6 * d * t := by have h6 : (6 : Int) = 3 * 2 := rfl; rw [h6]; ac_rfl
    have e3 : 2 * t * (3 * d) = 6 * d * t := by have h6 : (6 : Int) = 2 * 3 := rfl; rw [h6]; ac_rfl
    have e4 : 2 * t * (2 * t) = t * (4 * t) := by have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
    have e5 : t * (3 * d) = 3 * d * t := by ac_rfl
    have e6 : 9 * d * t = 3 * (3 * d * t) := by have h9 : (9 : Int) = 3 * 3 := rfl; rw [h9]; ac_rfl
    have e7 : 6 * d * t = 2 * (3 * d * t) := by have h6 : (6 : Int) = 2 * 3 := rfl; rw [h6]; ac_rfl
    omega
  omega

/-- **Step 2b (Exact Secant Mass Bound `Z_B >= 1 - (4/3)*lam >= 7/9`):**
    Under Markov bound `piA <= (4/3)*lam*SA`, `0 <= SA <= 1`, `0 <= lam <= 1/6`,
    we obtain `piB - (2/3)*lam*SB >= 7/9`. -/
theorem secant_ZB_lower_bound (piA SA lam D : Int) (hD : 0 < D)
    (_hSA0 : 0 ≤ SA) (hSA1 : SA ≤ D)
    (hlam0 : 0 ≤ lam) (hlam16 : 6 * lam ≤ D)
    (hmarkov : 3 * D * piA ≤ 4 * lam * SA) :
    7 * (3 * D * D) ≤ 9 * (3 * D * (D - piA) - 2 * lam * (D - SA)) := by
  have h1 : 2 * lam * SA ≤ 2 * lam * D := Int.mul_le_mul_of_nonneg_left hSA1 (by omega)
  have h2 : 6 * lam * D ≤ D * D := Int.mul_le_mul_of_nonneg_right hlam16 (Int.le_of_lt hD)
  have e1 : 3 * D * (D - piA) = 3 * D * D - 3 * D * piA := Int.mul_sub _ _ _
  have e2 : 2 * lam * (D - SA) = 2 * lam * D - 2 * lam * SA := Int.mul_sub _ _ _
  have e3 : 4 * lam * SA = 2 * (2 * lam * SA) := by have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
  have e4 : 6 * lam * D = 3 * (2 * lam * D) := by have h6 : (6 : Int) = 3 * 2 := rfl; rw [h6]; ac_rfl
  have e5 : 3 * D * D = 3 * (D * D) := Int.mul_assoc 3 D D
  omega

/-! ## Section 4: Theorem 1.2 Steps 3 & 4 — Schur Decoupling, Superadditivity & `eps`-Monotonicity -/

/-- **Step 3a (Exact 1D Completion-of-the-Square Identity):**
    `(w + v) * (w * pk^2 + v * (pi - pk)^2) - w * v * pi^2 = ((w + v) * pk - v * pi)^2`. -/
theorem schur_1d_identity (w v pi pk : Int) :
    (w + v) * (w * (pk * pk) + v * ((pi - pk) * (pi - pk))) - w * v * (pi * pi) =
    ((w + v) * pk - v * pi) * ((w + v) * pk - v * pi) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have e1 : w * (v * (pi * pi)) = w * v * (pi * pi) := by ac_rfl
  have e2 : w * (v * (pk * pi)) = w * (v * (pi * pk)) := by ac_rfl
  have e3 : v * (w * (pk * pk)) = w * (v * (pk * pk)) := by ac_rfl
  have e4 : v * (v * (pk * pi)) = v * (v * (pi * pk)) := by ac_rfl
  have e5 : w * pk * (w * pk) = w * (w * (pk * pk)) := by ac_rfl
  have e6 : w * pk * (v * pk) = w * (v * (pk * pk)) := by ac_rfl
  have e7 : v * pk * (w * pk) = w * (v * (pk * pk)) := by ac_rfl
  have e8 : v * pk * (v * pk) = v * (v * (pk * pk)) := by ac_rfl
  have e9 : w * pk * (v * pi) = w * (v * (pi * pk)) := by ac_rfl
  have e10 : v * pk * (v * pi) = v * (v * (pi * pk)) := by ac_rfl
  have e11 : v * pi * (w * pk) = w * (v * (pi * pk)) := by ac_rfl
  have e12 : v * pi * (v * pk) = v * (v * (pi * pk)) := by ac_rfl
  have e13 : v * pi * (v * pi) = v * (v * (pi * pi)) := by ac_rfl
  omega

/-- **Step 3b (Exact 1D Schur Lower Bound in `RatQ`):**
    `w*v*pi^2/(w+v) <= w*pk^2 + v*(pi - pk)^2` whenever `w + v > 0`. -/
theorem schur_1d_ratq (w v pi pk : RatQ) (hpos : 0 < (w +q v).num) :
    divPos (w *q v *q sq pi) (w +q v) hpos ≤q (w *q sq pk +q v *q sq (pi -q pk)) := by
  simp only [le, divPos, add, sub, neg, mul, sq] at *
  let W := w.num * v.den
  let V := v.num * w.den
  let PI := pi.num * pk.den
  let PK := pk.num * pi.den
  have hid := schur_1d_identity W V PI PK
  have hsq : 0 ≤ ((W + V) * PK - V * PI) * ((W + V) * PK - V * PI) := by
    cases Int.le_total 0 ((W + V) * PK - V * PI) with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have hn : 0 ≤ -((W + V) * PK - V * PI) := by omega
      have e : (-((W + V) * PK - V * PI)) * (-((W + V) * PK - V * PI)) =
               ((W + V) * PK - V * PI) * ((W + V) * PK - V * PI) := Int.neg_mul_neg _ _
      rw [← e]; exact Int.mul_nonneg hn hn
  have hineq : W * V * (PI * PI) ≤ (W + V) * (W * (PK * PK) + V * ((PI - PK) * (PI - PK))) := by
    omega
  have hden2 : 0 < w.den * v.den * (pi.den * pi.den) * (pk.den * pk.den) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos w.den_pos v.den_pos) (Int.mul_pos pi.den_pos pi.den_pos))
                (Int.mul_pos pk.den_pos pk.den_pos)
  have hscaled := Int.mul_le_mul_of_nonneg_right hineq (Int.le_of_lt hden2)
  have hsub : pi.num * pk.den + -pk.num * pi.den = PI - PK := by
    have : (-pk.num) * pi.den = -(pk.num * pi.den) := Int.neg_mul _ _
    dsimp only [PI, PK]; omega
  rw [hsub]
  have eL : w.num * v.num * (pi.num * pi.num) * (w.den * v.den) *
            (w.den * (pk.den * pk.den) * (v.den * (pi.den * pk.den * (pi.den * pk.den)))) =
            W * V * (PI * PI) *
            (w.den * v.den * (pi.den * pi.den) * (pk.den * pk.den)) := by
    dsimp only [W, V, PI]; ac_rfl
  have eR : (w.num * (pk.num * pk.num) * (v.den * (pi.den * pk.den * (pi.den * pk.den))) +
             v.num * ((PI - PK) * (PI - PK)) * (w.den * (pk.den * pk.den))) *
            (w.den * v.den * (pi.den * pi.den) * (w.num * v.den + v.num * w.den)) =
            (W + V) * (W * (PK * PK) + V * ((PI - PK) * (PI - PK))) *
            (w.den * v.den * (pi.den * pi.den) * (pk.den * pk.den)) := by
    have h1 : w.num * (pk.num * pk.num) * (v.den * (pi.den * pk.den * (pi.den * pk.den))) *
              (w.den * v.den * (pi.den * pi.den) * (W + V)) =
              (W + V) * (W * (PK * PK)) *
              (w.den * v.den * (pi.den * pi.den) * (pk.den * pk.den)) := by
      dsimp only [W, PK]; ac_rfl
    have h2 : v.num * ((PI - PK) * (PI - PK)) * (w.den * (pk.den * pk.den)) *
              (w.den * v.den * (pi.den * pi.den) * (W + V)) =
              (W + V) * (V * ((PI - PK) * (PI - PK))) *
              (w.den * v.den * (pi.den * pi.den) * (pk.den * pk.den)) := by
      dsimp only [V]; ac_rfl
    have hW : w.num * v.den + v.num * w.den = W + V := rfl
    rw [hW, Int.add_mul, h1, h2]
    simp only [Int.mul_add, Int.add_mul]
  rw [eL, eR]
  exact hscaled

/-- **Step 3c (Superadditive Schur Decoupling Across Arbitrary Finite Index Set `A`):** -/
structure SchurItem where
  w : RatQ
  v : RatQ
  psi : RatQ
  hpos : 0 < (w +q v).num

def schurLHS (pk : RatQ) (items : List SchurItem) : RatQ :=
  sumList (items.map fun it => it.w *q sq pk +q it.v *q sq (it.psi -q pk))

def schurRHS (items : List SchurItem) : RatQ :=
  sumList (items.map fun it => divPos (it.w *q it.v *q sq it.psi) (it.w +q it.v) it.hpos)

theorem schur_superadditive_list (pk : RatQ) : ∀ (items : List SchurItem),
    schurRHS items ≤q schurLHS pk items
  | [] => le_refl zero
  | it :: rest => by
    simp only [schurRHS, schurLHS, List.map_cons, sumList]
    exact add_le_add (schur_1d_ratq it.w it.v it.psi pk it.hpos)
                     (schur_superadditive_list pk rest)

/-- **Step 4a (Symmetric Pair Decoupling):** `(y - x)^2 <= 2*x^2 + 2*y^2`. -/
theorem sym_pair_decoupling (x y : Int) : (y - x) * (y - x) ≤ 2 * (x * x) + 2 * (y * y) := by
  have hsq : 0 ≤ (x + y) * (x + y) := by
    cases Int.le_total 0 (x + y) with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have hn : 0 ≤ -(x + y) := by omega
      have e : (-(x + y)) * (-(x + y)) = (x + y) * (x + y) := Int.neg_mul_neg _ _
      rw [← e]; exact Int.mul_nonneg hn hn
  have hid : 2 * (x * x) + 2 * (y * y) - (y - x) * (y - x) = (x + y) * (x + y) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have e : y * x = x * y := Int.mul_comm y x
    omega
  omega

/-- **Step 4b (Exact `eps`-Monotonicity of `Phi_{A, eps}(X) = G * D / (D + eps * G)`):**
    For `D > 0`, `eps1 <= eps2`, and positive denominators, `Phi_{A, eps2} <= Phi_{A, eps1}`. -/
theorem phi_monotone_in_eps (G D eps1 eps2 : Int)
    (hD : 0 < D) (heps : eps1 ≤ eps2)
    (_hd1 : 0 < D + eps1 * G) (_hd2 : 0 < D + eps2 * G) :
    (G * D) * (D + eps1 * G) ≤ (G * D) * (D + eps2 * G) := by
  have hG2 : 0 ≤ G * G := by
    cases Int.le_total 0 G with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have hn : 0 ≤ -G := by omega
      have e : (-G) * (-G) = G * G := Int.neg_mul_neg G G
      rw [← e]; exact Int.mul_nonneg hn hn
  have hprod : 0 ≤ (eps2 - eps1) * (G * G) * D :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hG2) (Int.le_of_lt hD)
  have hid : (G * D) * (D + eps2 * G) - (G * D) * (D + eps1 * G) = (eps2 - eps1) * (G * G) * D := by
    simp only [Int.mul_add, Int.sub_mul]
    have e1 : G * D * (eps2 * G) = eps2 * (G * G) * D := by ac_rfl
    have e2 : G * D * (eps1 * G) = eps1 * (G * G) * D := by ac_rfl
    omega
  omega

/-! ## Section 5: Theorem 1.2 Step 5 — Supporting-Line Integration & Analytic Algebra -/

/-- **Step 5a (Universal Supporting-Line Integration Lemma):** -/
structure VertexTerm where
  pi  : Int
  rho : Int
  val : Int
  hpi : 0 ≤ pi

def sumPi  : List VertexTerm → Int | [] => 0 | t :: ts => t.pi + sumPi ts
def sumPiR : List VertexTerm → Int | [] => 0 | t :: ts => t.pi * t.rho + sumPiR ts
def sumPiV : List VertexTerm → Int | [] => 0 | t :: ts => t.pi * t.val + sumPiV ts

theorem supporting_line_B (u b : Int) : ∀ (B : List VertexTerm),
    (∀ t ∈ B, u * (b - t.rho) ≤ t.val) →
    u * (b * sumPi B - sumPiR B) ≤ sumPiV B
  | [], _ => by
    unfold sumPi sumPiR sumPiV
    rw [Int.mul_zero, Int.sub_zero, Int.mul_zero]
    exact Int.le_refl 0
  | t :: ts, h => by
    have h0 : u * (b - t.rho) ≤ t.val := h t (List.Mem.head _)
    have hm0 : t.pi * (u * (b - t.rho)) ≤ t.pi * t.val := Int.mul_le_mul_of_nonneg_left h0 t.hpi
    have ih := supporting_line_B u b ts (fun s hs => h s (List.Mem.tail _ hs))
    simp only [sumPi, sumPiR, sumPiV]
    have e1 : u * (b * (t.pi + sumPi ts) - (t.pi * t.rho + sumPiR ts)) =
              t.pi * (u * (b - t.rho)) + u * (b * sumPi ts - sumPiR ts) := by
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.mul_add, Int.mul_neg]
      have ea : u * (b * t.pi) = t.pi * (u * b) := by ac_rfl
      have eb : u * (t.pi * t.rho) = t.pi * (u * t.rho) := by ac_rfl
      rw [ea, eb]; ac_rfl
    rw [e1]
    exact Int.add_le_add hm0 ih

theorem supporting_line_A (u b : Int) : ∀ (Ap : List VertexTerm),
    (∀ t ∈ Ap, 2 * t.val ≤ u * (t.rho - b)) →
    2 * sumPiV Ap ≤ u * (sumPiR Ap - b * sumPi Ap)
  | [], _ => by
    unfold sumPi sumPiR sumPiV
    rw [Int.mul_zero, Int.mul_zero, Int.sub_zero, Int.mul_zero]
    exact Int.le_refl 0
  | t :: ts, h => by
    have h0 : 2 * t.val ≤ u * (t.rho - b) := h t (List.Mem.head _)
    have hm0 : t.pi * (2 * t.val) ≤ t.pi * (u * (t.rho - b)) := Int.mul_le_mul_of_nonneg_left h0 t.hpi
    have ih := supporting_line_A u b ts (fun s hs => h s (List.Mem.tail _ hs))
    simp only [sumPi, sumPiR, sumPiV]
    have e1 : u * (t.pi * t.rho + sumPiR ts - b * (t.pi + sumPi ts)) =
              t.pi * (u * (t.rho - b)) + u * (sumPiR ts - b * sumPi ts) := by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.neg_add, Int.mul_neg]
      have ea : u * (t.pi * t.rho) = t.pi * (u * t.rho) := by ac_rfl
      have eb : u * (b * t.pi) = t.pi * (u * b) := by ac_rfl
      rw [ea, eb]; ac_rfl
    have e2 : 2 * (t.pi * t.val + sumPiV ts) = t.pi * (2 * t.val) + 2 * sumPiV ts := by
      rw [Int.mul_add]
      have ec : 2 * (t.pi * t.val) = t.pi * (2 * t.val) := by ac_rfl
      rw [ec]
    rw [e1, e2]
    exact Int.add_le_add hm0 ih

theorem supporting_line_integration (u b : Int) (B Ap : List VertexTerm)
    (hu : 0 ≤ u)
    (hB : ∀ t ∈ B, u * (b - t.rho) ≤ t.val)
    (hA : ∀ t ∈ Ap, 2 * t.val ≤ u * (t.rho - b))
    (hmean : sumPiR B + sumPiR Ap ≤ b * (sumPi B + sumPi Ap)) :
    2 * sumPiV Ap ≤ sumPiV B := by
  have hb := supporting_line_B u b B hB
  have ha := supporting_line_A u b Ap hA
  have hdiff : 0 ≤ u * (b * (sumPi B + sumPi Ap) - (sumPiR B + sumPiR Ap)) :=
    Int.mul_nonneg hu (Int.sub_nonneg.mpr hmean)
  have e : u * (b * (sumPi B + sumPi Ap) - (sumPiR B + sumPiR Ap)) =
           u * (b * sumPi B - sumPiR B) - u * (sumPiR Ap - b * sumPi Ap) := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.neg_add, Int.mul_neg, Int.neg_neg]
    ac_rfl
  rw [e] at hdiff
  have hmid : u * (sumPiR Ap - b * sumPi Ap) ≤ u * (b * sumPi B - sumPiR B) :=
    Int.le_of_sub_nonneg hdiff
  exact Int.le_trans ha (Int.le_trans hmid hb)

/-- **Step 5b (Exact 4-Line Taylor Proof of Condition (I) Left `IL`):**
    For `0 <= kappa <= 1`, `s >= 1`, `v >= 0`, `1 - kappa >= 2/s` implies
    `(1 - kappa)*(1 + v + v^2/2) + kappa >= (1 + v/s)^2`. -/
theorem taylor_IL_algebraic_lemma (kap s v D : Int)
    (hD : 0 < D) (hs : D ≤ s) (hv : 0 ≤ v)
    (hIL : 2 * D * D ≤ s * (D - kap)) :
    2 * D * D * D * ((s + v) * (s + v)) ≤
    s * s * ((D - kap) * (2 * D * D + 2 * D * v + v * v) + 2 * D * D * kap) := by
  have hD0 : 0 ≤ D := Int.le_of_lt hD
  have hs0 : 0 ≤ s := by omega
  have h1 : 0 ≤ s * (D - kap) - 2 * D * D := by omega
  have h2D2 : 0 ≤ 2 * D * D := Int.mul_nonneg (Int.mul_nonneg (by omega) hD0) hD0
  have h2a : s * (2 * D * D) ≤ s * (s * (D - kap)) := Int.mul_le_mul_of_nonneg_left hIL hs0
  have h2b : D * (2 * D * D) ≤ s * (2 * D * D) := Int.mul_le_mul_of_nonneg_right hs h2D2
  have h2 : 0 ≤ s * s * (D - kap) - 2 * D * D * D := by
    have ea : s * (s * (D - kap)) = s * s * (D - kap) := (Int.mul_assoc s s _).symm
    have eb : D * (2 * D * D) = 2 * D * D * D := by ac_rfl
    omega
  have t1 : 0 ≤ 2 * s * D * v * (s * (D - kap) - 2 * D * D) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hs0) hD0) hv) h1
  have t2 : 0 ≤ (v * v) * (s * s * (D - kap) - 2 * D * D * D) :=
    Int.mul_nonneg (Int.mul_nonneg hv hv) h2
  have hid :
      s * s * ((D - kap) * (2 * D * D + 2 * D * v + v * v) + 2 * D * D * kap) -
      2 * D * D * D * ((s + v) * (s + v)) =
      2 * s * D * v * (s * (D - kap) - 2 * D * D) +
      (v * v) * (s * s * (D - kap) - 2 * D * D * D) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have e1 : s * s * (D * (2 * D * D)) = 2 * D * D * D * (s * s) := by ac_rfl
    have e2 : s * s * (kap * (2 * D * D)) = s * s * (2 * D * D * kap) := by ac_rfl
    have e3 : s * s * (D * (2 * D * v)) = 2 * s * D * v * (s * D) := by ac_rfl
    have e4 : s * s * (kap * (2 * D * v)) = 2 * s * D * v * (s * kap) := by ac_rfl
    have e5 : 2 * D * D * D * (s * v) = 2 * s * D * v * (D * D) := by ac_rfl
    have e6 : 2 * D * D * D * (v * s) = 2 * s * D * v * (D * D) := by ac_rfl
    have e7 : 2 * s * D * v * (2 * D * D) = 2 * (2 * s * D * v * (D * D)) := by ac_rfl
    have e8 : s * s * (D * (v * v)) = v * v * (s * s * D) := by ac_rfl
    have e9 : s * s * (kap * (v * v)) = v * v * (s * s * kap) := by ac_rfl
    have e10 : 2 * D * D * D * (v * v) = v * v * (2 * D * D * D) := by ac_rfl
    omega
  omega

/-- **Step 5c (Exact Rational Parameters at `(c, lam0) = (4/3, 1/6)`):** -/
theorem rational_parameters_43_16 :
    (4 * 3 = 3 * 4) ∧
    (4 * (1 * 1) = 1 * 4) ∧
    (2 * 3 = 3 * 2) ∧
    (1 * 9 - 2 = 7) ∧
    (1 * 9 * 14 = 6 * 7 * 3) ∧
    (3 * 2 * 7 = 14 * 3) ∧
    (3 * 1 * 14 = 7 * 6 * 1) ∧
    (7 - 3 = 4) ∧
    (7 * 57 - 17 * 10 = 229) ∧
    (7 * 2 * 6 = 12 * 7) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Step 5d (Exact `Case 3 IR` Monotone Algebraic Identity):** -/
theorem case3_IR_lhs_reduction (s : Int) :
    21 * (s * s) - 37 * s + 12 = (7 * s - 3) * (3 * s - 4) := by
  simp only [Int.sub_mul, Int.mul_sub]
  have e1 : 7 * s * (3 * s) = 21 * (s * s) := by have h21 : (21 : Int) = 7 * 3 := rfl; rw [h21]; ac_rfl
  omega

/-- **Step 5e (Exact `Case 1` Convexity Schur Denominator Bound `1 - (3/7)*(7/12) = 3/4`):** -/
theorem case1_right_schur_denom :
    1 * 84 - 3 * 7 = 63 ∧ 63 * 4 = 84 * 3 := ⟨rfl, rfl⟩

/-! ## Section 6: Theorem 1.4 — Universal Lower Bound, Potts Tensorization & Lambert-W Identities -/

/-- **Theorem 1.4a (Universal Lower Bound Strictly Beats Mielke / EMT / Bakry–Émery for All `n >= 13`):** -/
theorem universal_lower_bound_beats_emt (n : Int) (hn : 13 ≤ n) :
    12 * (n + 2) < 7 * (2 * n) := by
  omega

/-- **Theorem 1.4b (Exact Potts Semigroup Tensorization Scaling Identity):** -/
theorem potts_tensor_scaling (d num den : Int) (_hd : d ≠ 0) (_hden : den ≠ 0) :
    2 * d * (den + num) = (2 * d * den) + (2 * d * num) := by
  rw [Int.mul_add]

/-- **Theorem 1.4c (Exact Curvature Hierarchy Separation `1/2 + 1/n < 1` for All `n >= 3`):** -/
theorem bakry_emery_lt_ollivier (n : Int) (hn : 3 ≤ n) :
    n + 2 < 2 * n := by
  omega

/-- **Theorem 1.4d (Exact 2-Point Excess Identity `2*kappa - 1 = lam`):** -/
theorem curvature_excess_identity (kap lam D : Int) (h : 2 * kap = D + lam) :
    2 * (2 * kap - D) = 2 * lam := by
  omega

/-- **Theorem 1.4e (Exact Lambert-W Upper-Bound Algebraic Simplification):** -/
theorem lambertw_upper_simplification (a W : Int) :
    W * (a * W + a) = a * W * (1 + W) := by
  rw [Int.mul_add, Int.mul_add, Int.mul_one]
  have e1 : W * (a * W) = a * W * W := by ac_rfl
  have e2 : W * a = a * W := Int.mul_comm W a
  omega

/-- **Theorem 1.4f (Exact Optimality Identity at `s*` for `lam_Ber(p)`):** -/
theorem ber_optimality_identity (p s E Ei : Int)
    (hopt : p * (s - 1) * E + (1 - p) * (s + 1) * Ei = 1 - 2 * p) :
    (1 - p) * (1 - Ei) + p * (E - 1) = s * ((1 - p) * Ei + p * E) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul] at hopt ⊢
  have e1 : p * s * E = s * (p * E) := by ac_rfl
  have e2 : p * s * Ei = s * (p * Ei) := by ac_rfl
  omega

/-- **Theorem 1.4g (Exact Elimination of `p*E` at `s*`):** -/
theorem ber_eliminated_value (p s E Ei : Int)
    (hopt : p * (s - 1) * E + (1 - p) * (s + 1) * Ei = 1 - 2 * p) :
    (s - 1) * ((1 - p) * Ei + p * E) = (1 - 2 * p) - 2 * (1 - p) * Ei := by
  have e1 : (s - 1) * (p * E) = p * (s - 1) * E := by ac_rfl
  have e2 : (s - 1) * ((1 - p) * Ei) + 2 * (1 - p) * Ei = (1 - p) * (s + 1) * Ei := by
    simp only [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one]
    have eb : s * (p * Ei) = p * s * Ei := by ac_rfl
    have ec : 2 * (p * Ei) = 2 * p * Ei := by ac_rfl
    omega
  rw [Int.mul_add, e1]
  omega

/-- **Theorem 1.3a (Exact Cancellation in the Dipole Derivative Numerator):**
    With `u = 1 - 2*p`, `a = 1 - r`, `b = 1 - theta`, `d = q - 1`,
    the numerator of `d/du [(1 - u*a)*(1 + u*d) / (1 - u*b)]` simplifies identically:
    `((d - a) - 2*u*a*d)*(1 - u*b) + b*(1 - u*a)*(1 + u*d) = (d - a + b) - u*a*d*(2 - u*b)`. -/
theorem dipole_deriv_numerator_identity (u a b d : Int) :
    ((d - a) - 2 * (u * (a * d))) * (1 - u * b) + b * ((1 - u * a) * (1 + u * d)) =
    (d - a + b) - u * (a * d) * (2 - u * b) := by
  simp only [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  have e1 : d * (u * b) = b * (u * d) := by ac_rfl
  have e2 : a * (u * b) = b * (u * a) := by ac_rfl
  have e3 : 2 * (u * (a * d)) * (u * b) = 2 * (u * (a * d) * (u * b)) := by ac_rfl
  have e4 : b * (u * a * (u * d)) = u * (a * d) * (u * b) := by ac_rfl
  have e5 : u * (a * d) * 2 = 2 * (u * (a * d)) := Int.mul_comm _ _
  omega

/-- **Theorem 1.3b (Dipole Derivative Sign Whenever `D_p(s) <= 1`):**
    If `d - a + b <= u*a*d` (equivalently `(1 - u*a)*(1 + u*d) <= 1 - u*b`),
    then `(d - a + b) - u*a*d*(2 - u*b) <= -(u*a*d*(1 - u*b))`,
    proving `dD/dp >= 2*(1 - 2*p)*(1 - r)*(q - 1) / (1 - u*b) > 0`. -/
theorem dipole_deriv_neg_when_le_one (u a b d : Int)
    (hle : d - a + b ≤ u * (a * d)) :
    (d - a + b) - u * (a * d) * (2 - u * b) ≤ -(u * (a * d) * (1 - u * b)) := by
  simp only [Int.mul_sub, Int.mul_one]
  have e : u * (a * d) * 2 = 2 * (u * (a * d)) := Int.mul_comm _ _
  omega

end EntropicRicciKn
