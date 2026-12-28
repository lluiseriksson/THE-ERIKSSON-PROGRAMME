/-!
# Two by two blocks over Z[i], integer sums and integer arithmetic

Pure-`Init` Lean 4.36.0. Every statement in this file is about integers or
Gaussian integers. None of them is a reflection-positivity theorem. The names say
what is proved, and the paper supplies the analytic steps that use the arithmetic.
-/

namespace AccretivityRP

/-! ## Section 2: Exact Gaussian-Integer 2x2 gamma_0-Hermitian Algebra -/

/-- Exact element of Q(i) represented as `(re, im) : Int x Int` scaled by a common
denominator or directly as a pair of `Int`s for polynomial/ring identities. -/
structure Zi where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace Zi

def zero : Zi := ⟨0, 0⟩
def one : Zi := ⟨1, 0⟩
def ii : Zi := ⟨0, 1⟩
def add (a b : Zi) : Zi := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : Zi) : Zi := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : Zi) : Zi := ⟨-a.re, -a.im⟩
def conj (a : Zi) : Zi := ⟨a.re, -a.im⟩
def mul (a b : Zi) : Zi := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def normSq (a : Zi) : Int := a.re * a.re + a.im * a.im

theorem mk_eq {r1 i1 r2 i2 : Int} (hr : r1 = r2) (hi : i1 = i2) :
    (⟨r1, i1⟩ : Zi) = ⟨r2, i2⟩ := by
  rw [hr, hi]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hlt : x < 0
  · have h := Int.mul_pos (show 0 < -x by omega) (show 0 < -x by omega)
    rw [Int.neg_mul_neg] at h
    exact Int.le_of_lt h
  · exact Int.mul_nonneg (by omega) (by omega)

theorem normSq_nonneg (a : Zi) : 0 ≤ a.normSq := by
  unfold normSq
  have h1 : 0 ≤ a.re * a.re := int_sq_nonneg a.re
  have h2 : 0 ≤ a.im * a.im := int_sq_nonneg a.im
  omega

theorem mul_conj (a : Zi) : mul a (conj a) = ⟨a.normSq, 0⟩ := by
  dsimp [mul, conj, normSq]
  apply Zi.mk_eq
  · rw [Int.mul_neg]; omega
  · rw [Int.mul_neg, Int.mul_comm a.im a.re]; omega

theorem conj_mul_self (a : Zi) : mul (conj a) a = ⟨a.normSq, 0⟩ := by
  dsimp [mul, conj, normSq]
  apply Zi.mk_eq
  · rw [Int.neg_mul]; omega
  · rw [Int.neg_mul, Int.mul_comm a.im a.re]; omega

theorem im_add_conj (a : Zi) : (add a (conj a)).im = 0 := by
  dsimp [add, conj]; omega

theorem re_add_conj (a : Zi) : (add a (conj a)).re = 2 * a.re := by
  dsimp [add, conj]; omega

end Zi

/-- Exact 2x2 matrix over `Z[i]`, parameterized in the gamma_0-diagonal basis. -/
structure M2Zi where
  a11 : Zi
  a12 : Zi
  a21 : Zi
  a22 : Zi
deriving DecidableEq, Repr

namespace M2Zi

def add (A B : M2Zi) : M2Zi :=
  ⟨Zi.add A.a11 B.a11, Zi.add A.a12 B.a12, Zi.add A.a21 B.a21, Zi.add A.a22 B.a22⟩

def dag (A : M2Zi) : M2Zi :=
  ⟨Zi.conj A.a11, Zi.conj A.a21, Zi.conj A.a12, Zi.conj A.a22⟩

def mul (A B : M2Zi) : M2Zi :=
  ⟨ Zi.add (Zi.mul A.a11 B.a11) (Zi.mul A.a12 B.a21),
    Zi.add (Zi.mul A.a11 B.a12) (Zi.mul A.a12 B.a22),
    Zi.add (Zi.mul A.a21 B.a11) (Zi.mul A.a22 B.a21),
    Zi.add (Zi.mul A.a21 B.a12) (Zi.mul A.a22 B.a22) ⟩

def gamma0 : M2Zi := ⟨Zi.one, Zi.zero, Zi.zero, ⟨-1, 0⟩⟩

def det (A : M2Zi) : Zi := Zi.sub (Zi.mul A.a11 A.a22) (Zi.mul A.a12 A.a21)

def adj (A : M2Zi) : M2Zi := ⟨A.a22, Zi.neg A.a12, Zi.neg A.a21, A.a11⟩

theorem mk_eq {x1 x2 x3 x4 y1 y2 y3 y4 : Zi}
    (h1 : x1 = y1) (h2 : x2 = y2) (h3 : x3 = y3) (h4 : x4 = y4) :
    (⟨x1, x2, x3, x4⟩ : M2Zi) = ⟨y1, y2, y3, y4⟩ := by
  rw [h1, h2, h3, h4]

/-- Block lemma B1 (Canonical gamma_0-Hermitian 2x2 block form):
for every `a, d in Z` and `c in Z[i]`, the block matrix
`B = [[a, c], [-c*, d]]` satisfies `gamma_0 * B^dag * gamma_0 = B`. -/
theorem block2_gamma0_block (a d : Int) (c : Zi) :
    let B : M2Zi := ⟨⟨a, 0⟩, c, Zi.neg (Zi.conj c), ⟨d, 0⟩⟩
    mul (mul gamma0 (dag B)) gamma0 = B := by
  intro B
  dsimp [mul, dag, gamma0, B, Zi.add, Zi.mul, Zi.conj, Zi.neg, Zi.one, Zi.zero]
  apply M2Zi.mk_eq <;> apply Zi.mk_eq <;> omega

/-- Block lemma B2 (Hermitian part is block diagonal):
for every gamma_0-Hermitian `B = [[a, c], [-c*, d]]`,
`B + B^dag = diag(2a, 2d)`. -/
theorem block2_gamma0_re_part (a d : Int) (c : Zi) :
    let B : M2Zi := ⟨⟨a, 0⟩, c, Zi.neg (Zi.conj c), ⟨d, 0⟩⟩
    add B (dag B) = ⟨⟨2 * a, 0⟩, Zi.zero, Zi.zero, ⟨2 * d, 0⟩⟩ := by
  intro B
  dsimp [add, dag, B, Zi.add, Zi.conj, Zi.neg, Zi.zero]
  apply M2Zi.mk_eq <;> apply Zi.mk_eq <;> omega

/-- Block lemma B3 (Exact determinant and positivity):
for every gamma_0-Hermitian `B = [[a, c], [-c*, d]]`,
`det(B) = a*d + |c|^2` (purely real), and if `a > 0 /\ d > 0` then `det(B) > 0`. -/
theorem block2_gamma0_det_real (a d : Int) (c : Zi) :
    let B : M2Zi := ⟨⟨a, 0⟩, c, Zi.neg (Zi.conj c), ⟨d, 0⟩⟩
    det B = ⟨a * d + c.normSq, 0⟩ := by
  intro B
  dsimp [det, B, Zi.sub, Zi.mul, Zi.conj, Zi.neg, Zi.normSq]
  apply Zi.mk_eq
  · rw [Int.mul_neg, Int.mul_neg, Int.mul_neg]; omega
  · rw [Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.mul_comm c.im c.re]; omega

theorem block2_gamma0_det_pos {a d : Int} (c : Zi) (ha : 0 < a) (hd : 0 < d) :
    0 < a * d + c.normSq := by
  have had : 0 < a * d := Int.mul_pos ha hd
  have hc : 0 ≤ c.normSq := Zi.normSq_nonneg c
  omega

/-- Block lemma B4 (Diagonal blocks of `adj(B) + adj(B)^dag`):
for every canonical `B = [[a, c], [-c*, d]]`, the Hermitian part of its
adjugate satisfies `adj(B) + adj(B)^dag = diag(2*d, 2*a)`. (When `det(B) > 0`,
`B^-1 = adj(B)/det(B)` shares the same sign pattern.) -/
theorem block2_gamma0_adj_diag (a d : Int) (c : Zi) :
    let B : M2Zi := ⟨⟨a, 0⟩, c, Zi.neg (Zi.conj c), ⟨d, 0⟩⟩
    add (adj B) (dag (adj B)) = ⟨⟨2 * d, 0⟩, Zi.zero, Zi.zero, ⟨2 * a, 0⟩⟩ := by
  intro B
  dsimp [add, adj, dag, B, Zi.add, Zi.conj, Zi.neg, Zi.zero]
  apply M2Zi.mk_eq <;> apply Zi.mk_eq <;> omega

/-- Block lemma B5 (Arithmetic sign iff for `adj(B)` diagonal entries):
`d > 0 /\ a > 0 <-> 2*a > 0 /\ 2*d > 0`. -/
theorem int_pair_pos_iff_double_pos (a d : Int) :
    (0 < a ∧ 0 < d) ↔ (0 < 2 * d ∧ 0 < 2 * a) :=
  ⟨fun ⟨ha, hd⟩ => ⟨Int.mul_pos (by decide) hd, Int.mul_pos (by decide) ha⟩,
   fun ⟨hd, ha⟩ =>
     ⟨Int.pos_of_mul_pos_right ha (by decide),
      Int.pos_of_mul_pos_right hd (by decide)⟩⟩

/-- Block lemma B6 (Exact Twisted-Mass Invariance):
For `B(M, s, mu) = M*I + i*s*gamma_1 + i*mu*gamma_5` in the gamma_0-diagonal basis,
`gamma_0 * B^dag * gamma_0 = B`, `B + B^dag = diag(2*M, 2*M)` (independent of `mu`),
and `det(B) = M^2 + s^2 + mu^2` (real, and strictly positive whenever
`(M, s, mu) != (0, 0, 0)`, proved in `block2_twisted_det_pos`). -/
def twistedMassBlock (M s mu : Int) : M2Zi :=
  ⟨⟨M, 0⟩, ⟨s, mu⟩, ⟨-s, mu⟩, ⟨M, 0⟩⟩

theorem twistedMassBlock_eq_canonical (M s mu : Int) :
    twistedMassBlock M s mu =
      ⟨⟨M, 0⟩, ⟨s, mu⟩, Zi.neg (Zi.conj ⟨s, mu⟩), ⟨M, 0⟩⟩ := by
  dsimp [twistedMassBlock, Zi.neg, Zi.conj]
  apply M2Zi.mk_eq rfl rfl (Zi.mk_eq rfl (by omega)) rfl

theorem block2_twisted_gamma0_herm (M s mu : Int) :
    mul (mul gamma0 (dag (twistedMassBlock M s mu))) gamma0 = twistedMassBlock M s mu := by
  rw [twistedMassBlock_eq_canonical]
  exact block2_gamma0_block M M ⟨s, mu⟩

theorem block2_twisted_re_independent_of_mu (M s mu1 mu2 : Int) :
    add (twistedMassBlock M s mu1) (dag (twistedMassBlock M s mu1)) =
    add (twistedMassBlock M s mu2) (dag (twistedMassBlock M s mu2)) := by
  rw [twistedMassBlock_eq_canonical M s mu1, twistedMassBlock_eq_canonical M s mu2]
  rw [block2_gamma0_re_part M M ⟨s, mu1⟩, block2_gamma0_re_part M M ⟨s, mu2⟩]

theorem block2_twisted_det (M s mu : Int) :
    det (twistedMassBlock M s mu) = ⟨M * M + s * s + mu * mu, 0⟩ := by
  rw [twistedMassBlock_eq_canonical]
  have h := block2_gamma0_det_real M M ⟨s, mu⟩
  dsimp [Zi.normSq] at h
  rw [h]; apply Zi.mk_eq <;> omega

theorem block2_twisted_det_pos {M s mu : Int} (h : M ≠ 0 ∨ s ≠ 0 ∨ mu ≠ 0) :
    0 < M * M + s * s + mu * mu := by
  have hM0 : 0 ≤ M * M := Zi.int_sq_nonneg M
  have hS0 : 0 ≤ s * s := Zi.int_sq_nonneg s
  have hU0 : 0 ≤ mu * mu := Zi.int_sq_nonneg mu
  have sq_pos : ∀ x : Int, x ≠ 0 → 0 < x * x := fun x hx => by
    rcases Int.lt_or_gt_of_ne hx with hlt | hgt
    · have hp := Int.mul_pos (show 0 < -x by omega) (show 0 < -x by omega)
      rwa [Int.neg_mul_neg] at hp
    · exact Int.mul_pos hgt hgt
  rcases h with hM | hS | hU
  · have := sq_pos M hM; omega
  · have := sq_pos s hS; omega
  · have := sq_pos mu hU; omega

end M2Zi

/-! ## Section 3: Integer sign facts used with the Wilson parameter `r = p/q` -/

/-- Integer-scaled sign iff W1 (`|r| <= 1` for `r = p/q, q > 0`):
both crossing weights `(q + p) >= 0` and `(q - p) >= 0` hold iff `-q <= p /\ p <= q`. -/
theorem int_coeffs_nonneg_iff_abs_le (p q : Int) :
    (0 ≤ q + p ∧ 0 ≤ q - p) ↔ (-q ≤ p ∧ p ≤ q) := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := Int.add_le_add_right h1 (-q)
      have hl : (0 : Int) + -q = -q := by rw [Int.zero_add]
      have hr : q + p + -q = p := by
        rw [Int.add_comm q p, Int.add_assoc, Int.add_right_neg, Int.add_zero]
      rwa [hl, hr] at this
    · have := Int.add_le_add_right h2 p
      have hl : (0 : Int) + p = p := by rw [Int.zero_add]
      have hr : q - p + p = q := Int.sub_add_cancel q p
      rwa [hl, hr] at this
  · intro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := Int.add_le_add_left h1 q
      have hl : q + -q = 0 := Int.add_right_neg q
      rwa [hl] at this
    · have := Int.add_le_add_right h2 (-p)
      have hr : q + -p = q - p := Int.sub_eq_add_neg.symm
      have hl : p + -p = 0 := Int.add_right_neg p
      rwa [hl, hr] at this

/-- Integer-scaled sign iff W2 (condensate variance numerator `q^2 - p^2`):
non-negative iff `-q <= p /\ p <= q` (for `q > 0`), strictly negative iff `|p| > q`. -/
theorem int_sq_diff_nonneg_iff {p q : Int} (hq : 0 < q) :
    0 ≤ q * q - p * p ↔ (-q ≤ p ∧ p ≤ q) := by
  constructor
  · intro h
    constructor
    · by_cases hlt : p < -q
      · have h1 : q < -p := by omega
        have h2 : q * q < (-p) * (-p) := Int.mul_lt_mul h1 (Int.le_of_lt h1) hq (by omega)
        have h3 : (-p) * (-p) = p * p := by
          rw [Int.neg_mul_neg]
        omega
      · omega
    · by_cases hgt : q < p
      · have h2 : q * q < p * p := Int.mul_lt_mul hgt (Int.le_of_lt hgt) hq (by omega)
        omega
      · omega
  · intro ⟨h1, h2⟩
    have hprod : 0 ≤ (q - p) * (q + p) := Int.mul_nonneg (by omega) (by omega)
    have hid : (q - p) * (q + p) = q * q - p * p := by
      have e1 : (q - p) * (q + p) = q * (q + p) - p * (q + p) := Int.sub_mul q p (q + p)
      have e2 : q * (q + p) = q * q + q * p := Int.mul_add q q p
      have e3 : p * (q + p) = p * q + p * p := Int.mul_add p q p
      have e4 : q * p = p * q := Int.mul_comm q p
      omega
    omega

theorem int_two_site_Z_numerator_pos {m p q : Int} (hm : m ≠ 0) (hq : 0 < q)
    (hp1 : -q ≤ p) (hp2 : p ≤ q) :
    0 < 4 * m * m * q * q + (q * q - p * p) := by
  have hm2 : 0 < m * m := by
    rcases Int.lt_or_gt_of_ne hm with hlt | hgt
    · have : 0 < (-m) * (-m) := Int.mul_pos (by omega) (by omega)
      rwa [Int.neg_mul_neg] at this
    · exact Int.mul_pos hgt hgt
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have h1 : 0 < 4 * (m * m) * (q * q) := Int.mul_pos (Int.mul_pos (by omega) hm2) hq2
  have h2 : 0 ≤ q * q - p * p := (int_sq_diff_nonneg_iff hq).mpr ⟨hp1, hp2⟩
  have hassoc : 4 * m * m * q * q = 4 * (m * m) * (q * q) := by
    simp only [Int.mul_assoc]
  omega

/-! ## Section 4: Exact All-`L_s` Shamir Parabolic Rayleigh-Quotient Theorem -/

/-- Exact sum `sum_{s=0}^{L-1} ((s+1)*(L-s))^2` computed as an integer. -/
def shamirNorm2Sum (L : Nat) : Int :=
  match L with
  | 0 => 0
  | n + 1 =>
    let rec go (s : Nat) (acc : Int) : Int :=
      match s with
      | 0 => acc
      | k + 1 =>
        let v : Int := ((k : Int) + 1) * (((n + 1 : Nat) : Int) - (k : Int))
        go k (acc + v * v)
    go (n + 1) 0

/-- Generic indexed sum over `0 .. m-1`. -/
def sumRange (m : Nat) (f : Nat → Int) : Int :=
  match m with
  | 0 => 0
  | k + 1 => sumRange k f + f k

theorem sumRange_add (m : Nat) (f g : Nat → Int) :
    sumRange m (fun k => f k + g k) = sumRange m f + sumRange m g := by
  induction m with
  | zero => rfl
  | succ k ih => dsimp [sumRange]; rw [ih]; omega

theorem sumRange_sub (m : Nat) (f g : Nat → Int) :
    sumRange m (fun k => f k - g k) = sumRange m f - sumRange m g := by
  induction m with
  | zero => rfl
  | succ k ih => dsimp [sumRange]; rw [ih]; omega

theorem sumRange_const_mul (m : Nat) (c : Int) (f : Nat → Int) :
    sumRange m (fun k => c * f k) = c * sumRange m f := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih => dsimp [sumRange]; rw [ih, Int.mul_add]

theorem sum_pow1 (m : Nat) :
    2 * sumRange m (fun k => (k : Int)) = (m : Int) * ((m : Int) - 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    dsimp [sumRange]
    have e : 2 * (sumRange k (fun j => (j : Int)) + (k : Int)) =
        2 * sumRange k (fun j => (j : Int)) + 2 * (k : Int) := Int.mul_add 2 _ _
    rw [e, ih]
    have l1 : (k : Int) * ((k : Int) - 1) = (k : Int) * (k : Int) - (k : Int) := by
      rw [Int.mul_sub, Int.mul_one]
    have r1 : (k : Int) + 1 - 1 = (k : Int) := by omega
    rw [r1]
    have rhs1 : ((k : Int) + 1) * (k : Int) = (k : Int) * (k : Int) + (k : Int) := by
      rw [Int.add_mul, Int.one_mul]
    rw [l1, rhs1]; omega

theorem sum_pow2 (m : Nat) :
    6 * sumRange m (fun k => (k : Int) * (k : Int)) =
      (m : Int) * ((m : Int) - 1) * (2 * (m : Int) - 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    dsimp [sumRange]
    have e : 6 * (sumRange k (fun j => (j : Int) * (j : Int)) + (k : Int) * (k : Int)) =
        6 * sumRange k (fun j => (j : Int) * (j : Int)) + 6 * ((k : Int) * (k : Int)) :=
      Int.mul_add 6 _ _
    rw [e, ih]
    let x : Int := (k : Int)
    have hx1 : x + 1 - 1 = x := by omega
    have hx2 : 2 * (x + 1) - 1 = 2 * x + 1 := by omega
    change x * (x - 1) * (2 * x - 1) + 6 * (x * x) = (x + 1) * (x + 1 - 1) * (2 * (x + 1) - 1)
    rw [hx1, hx2]
    have lhs_e : x * (x - 1) * (2 * x - 1) = 2 * x * x * x - 3 * x * x + x := by
      have h1 : x * (x - 1) = x * x - x := by rw [Int.mul_sub, Int.mul_one]
      have h2 : x * x * (2 * x) = 2 * x * x * x := by
        rw [Int.mul_left_comm (x * x) 2 x, ← Int.mul_assoc 2 (x * x) x, ← Int.mul_assoc 2 x x]
      have h3 : x * (2 * x) = 2 * (x * x) := by rw [Int.mul_left_comm]
      have h4 : 2 * (x * x) = 2 * x * x := by rw [Int.mul_assoc]
      have h5 : 3 * x * x = 2 * x * x + x * x := by
        have : (3 : Int) = 2 + 1 := rfl
        rw [this, Int.add_mul, Int.add_mul, Int.one_mul]
      rw [h1, Int.mul_sub, Int.mul_one, Int.sub_mul, h2, h3, h4, h5]
      omega
    have rhs_e : (x + 1) * x * (2 * x + 1) = 2 * x * x * x + 3 * x * x + x := by
      have h2 : x * x * (2 * x) = 2 * x * x * x := by
        rw [Int.mul_left_comm (x * x) 2 x, ← Int.mul_assoc 2 (x * x) x, ← Int.mul_assoc 2 x x]
      have h3 : x * (2 * x) = 2 * (x * x) := by rw [Int.mul_left_comm]
      have h4 : 2 * (x * x) = 2 * x * x := by rw [Int.mul_assoc]
      have h5 : 3 * x * x = 2 * x * x + x * x := by
        have : (3 : Int) = 2 + 1 := rfl
        rw [this, Int.add_mul, Int.add_mul, Int.one_mul]
      rw [Int.add_mul, Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one]
      rw [h2, h3, h4, h5]
      omega
    have h6 : 6 * (x * x) = 3 * x * x + 3 * x * x := by
      rw [← Int.mul_assoc]
      have : (6 : Int) = 3 + 3 := rfl
      rw [this, Int.add_mul, Int.add_mul]
    rw [lhs_e, rhs_e, h6]; omega

/-- Pure-`Init` polynomial sum identity 4a (Shamir discrete-Laplacian numerator for ALL `L`):
`3 * sum_{s=0}^{L} (L - 2*s)^2 = L * (L + 1) * (L + 2)`. -/
theorem shamir_quad_sum_exact (L : Nat) :
    3 * sumRange (L + 1) (fun s => ((L : Int) - 2 * (s : Int)) * ((L : Int) - 2 * (s : Int))) =
      (L : Int) * ((L : Int) + 1) * ((L : Int) + 2) := by
  let n : Int := (L : Int)
  change 3 * sumRange (L + 1) (fun s => (n - 2 * (s : Int)) * (n - 2 * (s : Int))) =
      n * (n + 1) * (n + 2)
  have hterm : ∀ s : Nat,
      (n - 2 * (s : Int)) * (n - 2 * (s : Int)) =
        n * n + (-(4 * n)) * (s : Int) + 4 * ((s : Int) * (s : Int)) := by
    intro s
    let y : Int := (s : Int)
    change (n - 2 * y) * (n - 2 * y) = n * n + (-(4 * n)) * y + 4 * (y * y)
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
    have e1 : n * (2 * y) = 2 * n * y := by rw [Int.mul_left_comm, Int.mul_assoc]
    have e2 : (2 * y) * n = 2 * n * y := by
      rw [Int.mul_assoc, Int.mul_comm y n, ← Int.mul_assoc]
    have e3 : (2 * y) * (2 * y) = 4 * (y * y) := by
      calc (2 * y) * (2 * y) = 2 * (y * (2 * y)) := by rw [Int.mul_assoc]
        _ = 2 * (2 * (y * y)) := by rw [Int.mul_left_comm y 2 y]
        _ = (2 * 2) * (y * y) := by rw [← Int.mul_assoc]
        _ = 4 * (y * y) := rfl
    have e4 : (-(4 * n)) * y = -(4 * n * y) := by rw [Int.neg_mul]
    have e5 : 4 * n * y = 2 * n * y + 2 * n * y := by
      have : (4 : Int) = 2 + 2 := rfl
      rw [this, Int.add_mul, Int.add_mul]
    rw [e1, e2, e3, e4, e5]
    omega
  have hsum :
      sumRange (L + 1) (fun s => (n - 2 * (s : Int)) * (n - 2 * (s : Int))) =
      sumRange (L + 1) (fun _ => n * n) +
      (-(4 * n)) * sumRange (L + 1) (fun s => (s : Int)) +
      4 * sumRange (L + 1) (fun s => (s : Int) * (s : Int)) := by
    have hfun : (fun s : Nat => (n - 2 * (s : Int)) * (n - 2 * (s : Int))) =
        (fun s : Nat => n * n + (-(4 * n)) * (s : Int) + 4 * ((s : Int) * (s : Int))) :=
      funext hterm
    rw [hfun, sumRange_add, sumRange_add]
    rw [sumRange_const_mul (L + 1) (-(4 * n)) (fun s => (s : Int))]
    rw [sumRange_const_mul (L + 1) 4 (fun s => (s : Int) * (s : Int))]
  have hconst : sumRange (L + 1) (fun _ => n * n) = (n + 1) * (n * n) := by
    have hc : ∀ m : Nat, sumRange m (fun _ => n * n) = (m : Int) * (n * n) := by
      intro m; induction m with
      | zero => simp [sumRange]
      | succ k ih =>
        dsimp [sumRange]; rw [ih, Int.add_mul, Int.one_mul]
    rw [hc (L + 1)]
    have r : ((L + 1 : Nat) : Int) = n + 1 := by omega
    rw [r]
  have hp1 := sum_pow1 (L + 1)
  have hp2 := sum_pow2 (L + 1)
  have hr : ((L + 1 : Nat) : Int) = n + 1 := by omega
  have hr1 : ((L + 1 : Nat) : Int) - 1 = n := by omega
  have hr2 : 2 * ((L + 1 : Nat) : Int) - 1 = 2 * n + 1 := by omega
  rw [hr1, hr] at hp1
  rw [hr2, hr1, hr] at hp2
  rw [hsum, hconst]
  let S1 := sumRange (L + 1) (fun s => (s : Int))
  let S2 := sumRange (L + 1) (fun s => (s : Int) * (s : Int))
  change 3 * ((n + 1) * (n * n) + -(4 * n) * S1 + 4 * S2) = n * (n + 1) * (n + 2)
  calc 3 * ((n + 1) * (n * n) + -(4 * n) * S1 + 4 * S2)
      = 3 * (n + 1) * (n * n) - (6 * n) * (2 * S1) + 2 * (6 * S2) := by
        rw [Int.mul_add, Int.mul_add]
        have a1 : 3 * ((n + 1) * (n * n)) = 3 * (n + 1) * (n * n) := by rw [Int.mul_assoc]
        have a2 : 3 * (-(4 * n) * S1) = -((6 * n) * (2 * S1)) := by
          rw [Int.neg_mul, Int.mul_neg]
          congr 1
          calc 3 * (4 * n * S1) = (3 * 4) * n * S1 := by simp only [Int.mul_assoc]
            _ = (6 * 2) * n * S1 := by rfl
            _ = 6 * n * (2 * S1) := by
              rw [Int.mul_assoc 6 2 n, Int.mul_comm 2 n, ← Int.mul_assoc 6 n 2, Int.mul_assoc (6 * n) 2 S1]
        have a3 : 3 * (4 * S2) = 2 * (6 * S2) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
        rw [a1, a2, a3]; omega
    _ = 3 * (n + 1) * (n * n) - (6 * n) * ((n + 1) * n) + 2 * ((n + 1) * n * (2 * n + 1)) := by
        rw [hp1, hp2]
    _ = n * (n + 1) * (n + 2) := by
        have p1 : 3 * (n + 1) * (n * n) = (n * (n + 1)) * (3 * n) := by
          calc 3 * (n + 1) * (n * n) = 3 * ((n + 1) * (n * n)) := by rw [Int.mul_assoc]
            _ = 3 * (((n + 1) * n) * n) := by rw [← Int.mul_assoc (n + 1) n n]
            _ = 3 * ((n * (n + 1)) * n) := by rw [Int.mul_comm (n + 1) n]
            _ = (n * (n + 1)) * (3 * n) := by
              rw [Int.mul_comm 3, Int.mul_assoc (n * (n + 1)) n 3, Int.mul_comm n 3]
        have p2 : (6 * n) * ((n + 1) * n) = (n * (n + 1)) * (6 * n) := by
          calc (6 * n) * ((n + 1) * n) = ((n + 1) * n) * (6 * n) := Int.mul_comm _ _
            _ = (n * (n + 1)) * (6 * n) := by rw [Int.mul_comm (n + 1) n]
        have p3 : 2 * ((n + 1) * n * (2 * n + 1)) = (n * (n + 1)) * (4 * n + 2) := by
          calc 2 * ((n + 1) * n * (2 * n + 1))
              = ((n * (n + 1)) * (2 * n + 1)) * 2 := by
                rw [Int.mul_comm 2, Int.mul_comm (n + 1) n]
            _ = (n * (n + 1)) * ((2 * n + 1) * 2) := by rw [Int.mul_assoc]
            _ = (n * (n + 1)) * (4 * n + 2) := by
                congr 1; rw [Int.add_mul, Int.one_mul]; omega
        rw [p1, p2, p3, ← Int.mul_sub, ← Int.mul_add]
        congr 1; omega

/-- Pure-`Init` arithmetic inequality 4b (Shamir Rayleigh bound `< 9/5` for ALL `L >= 2`, and `< 11/10` for ALL `L >= 7`):
since `M_5^{crit}(Shamir, L, 0) <= 1 + 5 / (L^2 + 2*L + 2)`. -/
theorem shamir_upper_below_9_5_all_L {L : Nat} (hL : 2 ≤ L) :
    5 * 5 < 4 * ((L : Int) * (L : Int) + 2 * (L : Int) + 2) := by
  have h1 : (2 : Int) ≤ (L : Int) := by omega
  have h2 : (4 : Int) ≤ (L : Int) * (L : Int) := Int.mul_le_mul h1 h1 (by omega) (by omega)
  omega

theorem shamir_upper_below_11_10_all_L {L : Nat} (hL : 7 ≤ L) :
    5 * 10 < 1 * ((L : Int) * (L : Int) + 2 * (L : Int) + 2) := by
  have h1 : (7 : Int) ≤ (L : Int) := by omega
  have h2 : (49 : Int) ≤ (L : Int) * (L : Int) := Int.mul_le_mul h1 h1 (by omega) (by omega)
  omega

/-- First forward difference of the Shamir parabolic denominator sum:
`G(L) = sum_{s=0}^{L} (s+1)^2 * (2*L + 1 - 2*s)`. -/
def shamirG (L : Nat) : Int :=
  sumRange (L + 1) (fun s => ((s : Int) + 1) * ((s : Int) + 1) * (2 * (L : Int) + 1 - 2 * (s : Int)))

theorem shamirG_exact (L : Nat) :
    6 * shamirG L = ((L : Int) + 1) * ((L : Int) + 2) * ((L : Int) * (L : Int) + 3 * (L : Int) + 3) := by
  induction L with
  | zero => decide
  | succ k ih =>
    -- G(k+1) - G(k) = (k+2)^2 + 2 * sum_{s=0}^{k} (s+1)^2
    have hstep : shamirG (k + 1) = shamirG k +
        2 * sumRange (k + 1) (fun s => ((s : Int) + 1) * ((s : Int) + 1)) +
        ((k : Int) + 2) * ((k : Int) + 2) := by
      unfold shamirG
      have hsplit : sumRange (k + 2) (fun s =>
          ((s : Int) + 1) * ((s : Int) + 1) * (2 * ((k + 1 : Nat) : Int) + 1 - 2 * (s : Int))) =
        sumRange (k + 1) (fun s =>
          ((s : Int) + 1) * ((s : Int) + 1) * (2 * ((k + 1 : Nat) : Int) + 1 - 2 * (s : Int))) +
        (((k + 1 : Nat) : Int) + 1) * (((k + 1 : Nat) : Int) + 1) *
          (2 * ((k + 1 : Nat) : Int) + 1 - 2 * ((k + 1 : Nat) : Int)) := rfl
      rw [hsplit]
      have hlast : (((k + 1 : Nat) : Int) + 1) * (((k + 1 : Nat) : Int) + 1) *
          (2 * ((k + 1 : Nat) : Int) + 1 - 2 * ((k + 1 : Nat) : Int)) =
          ((k : Int) + 2) * ((k : Int) + 2) := by
        have h1 : ((k + 1 : Nat) : Int) + 1 = (k : Int) + 2 := by omega
        have h2 : 2 * ((k + 1 : Nat) : Int) + 1 - 2 * ((k + 1 : Nat) : Int) = 1 := by omega
        rw [h1, h2, Int.mul_one]
      have hfun : (fun s : Nat =>
          ((s : Int) + 1) * ((s : Int) + 1) * (2 * ((k + 1 : Nat) : Int) + 1 - 2 * (s : Int))) =
        (fun s : Nat =>
          ((s : Int) + 1) * ((s : Int) + 1) * (2 * (k : Int) + 1 - 2 * (s : Int)) +
          2 * (((s : Int) + 1) * ((s : Int) + 1))) := by
        funext s
        have hdiff : 2 * ((k + 1 : Nat) : Int) + 1 - 2 * (s : Int) =
            (2 * (k : Int) + 1 - 2 * (s : Int)) + 2 := by omega
        rw [hdiff, Int.mul_add, Int.mul_comm (((s : Int) + 1) * ((s : Int) + 1)) 2]
      rw [hlast, hfun, sumRange_add, sumRange_const_mul]
    -- Use sum_pow2 (k+2): sum_{s=0}^k (s+1)^2 = sum_{j=0}^{k+1} j^2 = (k+2)(k+1)(2k+3)/6
    have hsq : 6 * sumRange (k + 1) (fun s => ((s : Int) + 1) * ((s : Int) + 1)) =
        ((k : Int) + 1) * ((k : Int) + 2) * (2 * (k : Int) + 3) := by
      have hshift : ∀ m : Nat,
          sumRange m (fun s => ((s : Int) + 1) * ((s : Int) + 1)) =
          sumRange (m + 1) (fun j => (j : Int) * (j : Int)) := by
        intro m; induction m with
        | zero => simp [sumRange]
        | succ r ihr =>
          change sumRange r (fun s => ((s : Int) + 1) * ((s : Int) + 1)) +
              ((r : Int) + 1) * ((r : Int) + 1) =
            sumRange (r + 1) (fun j => (j : Int) * (j : Int)) +
              ((r + 1 : Nat) : Int) * ((r + 1 : Nat) : Int)
          rw [ihr]
          have hr : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
          rw [hr]
      rw [hshift (k + 1)]
      have hp := sum_pow2 (k + 2)
      have ha : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
      have hb : ((k + 2 : Nat) : Int) - 1 = (k : Int) + 1 := by omega
      have hc : 2 * ((k + 2 : Nat) : Int) - 1 = 2 * (k : Int) + 3 := by omega
      rw [hb, hc, ha] at hp
      rw [hp, Int.mul_comm ((k : Int) + 2) ((k : Int) + 1)]
    rw [hstep, Int.mul_add, Int.mul_add, ih]
    have hsq2 : 6 * (2 * sumRange (k + 1) (fun s => ((s : Int) + 1) * ((s : Int) + 1))) =
        2 * (((k : Int) + 1) * ((k : Int) + 2) * (2 * (k : Int) + 3)) := by
      rw [← Int.mul_assoc, Int.mul_comm 6 2, Int.mul_assoc, hsq]
    rw [hsq2]
    let x : Int := (k : Int)
    have hxn : ((k + 1 : Nat) : Int) = x + 1 := by omega
    rw [hxn]
    change (x + 1) * (x + 2) * (x * x + 3 * x + 3) +
        2 * ((x + 1) * (x + 2) * (2 * x + 3)) + 6 * ((x + 2) * (x + 2)) =
      (x + 1 + 1) * (x + 1 + 2) * ((x + 1) * (x + 1) + 3 * (x + 1) + 3)
    -- Factor out (x + 2) from both sides!
    have hlhs_f : (x + 1) * (x + 2) * (x * x + 3 * x + 3) +
        2 * ((x + 1) * (x + 2) * (2 * x + 3)) + 6 * ((x + 2) * (x + 2)) =
      (x + 2) * ((x + 1) * (x * x + 3 * x + 3) + 2 * ((x + 1) * (2 * x + 3)) + 6 * (x + 2)) := by
      have c1 : (x + 1) * (x + 2) * (x * x + 3 * x + 3) =
          (x + 2) * ((x + 1) * (x * x + 3 * x + 3)) := by
        rw [Int.mul_comm (x + 1) (x + 2), Int.mul_assoc]
      have c2 : 2 * ((x + 1) * (x + 2) * (2 * x + 3)) =
          (x + 2) * (2 * ((x + 1) * (2 * x + 3))) := by
        rw [Int.mul_comm (x + 1) (x + 2), Int.mul_assoc (x + 2) (x + 1) (2 * x + 3),
            Int.mul_left_comm 2 (x + 2)]
      have c3 : 6 * ((x + 2) * (x + 2)) = (x + 2) * (6 * (x + 2)) := by
        rw [Int.mul_left_comm]
      rw [c1, c2, c3, ← Int.mul_add, ← Int.mul_add]
    have hrhs_f : (x + 1 + 1) * (x + 1 + 2) * ((x + 1) * (x + 1) + 3 * (x + 1) + 3) =
      (x + 2) * ((x + 3) * (x * x + 5 * x + 7)) := by
      have r1 : x + 1 + 1 = x + 2 := by omega
      have r2 : x + 1 + 2 = x + 3 := by omega
      have r3 : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
        rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
      rw [r1, r2, r3, Int.mul_assoc]
      congr 2; omega
    rw [hlhs_f, hrhs_f]
    congr 1
    -- Both inner polynomials equal x^3 + 8*x^2 + 22*x + 21
    have i1 : (x + 1) * (x * x + 3 * x + 3) = x * x * x + 4 * (x * x) + 6 * x + 3 := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_add, ← Int.mul_assoc x x x]
      have a : x * (3 * x) = 3 * (x * x) := by rw [Int.mul_left_comm]
      have b : x * 3 = 3 * x := Int.mul_comm x 3
      rw [a, b]; omega
    have i2 : 2 * ((x + 1) * (2 * x + 3)) = 4 * (x * x) + 10 * x + 6 := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add 2 (x * (2 * x + 3)) (2 * x + 3),
          Int.mul_add x (2 * x) 3]
      have a : x * (2 * x) = 2 * (x * x) := by rw [Int.mul_left_comm]
      have b : x * 3 = 3 * x := Int.mul_comm x 3
      rw [a, b]; omega
    have i3 : (x + 3) * (x * x + 5 * x + 7) = x * x * x + 8 * (x * x) + 22 * x + 21 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, ← Int.mul_assoc x x x]
      have a : x * (5 * x) = 5 * (x * x) := by rw [Int.mul_left_comm]
      have b : x * 7 = 7 * x := Int.mul_comm x 7
      have c : 3 * (5 * x) = 15 * x := by rw [← Int.mul_assoc]; rfl
      rw [a, b, c]; omega
    rw [i1, i2, i3]; omega

/-- Pure-`Init` polynomial sum identity 4c (Shamir parabolic denominator for ALL `L : Nat`):
`30 * sum_{s=0}^{L-1} ((s+1)*(L-s))^2 = L*(L+1)*(L+2)*(L^2 + 2*L + 2)`. -/
theorem shamir_norm2_exact_all_L (L : Nat) :
    30 * sumRange L (fun s =>
      ((s : Int) + 1) * ((L : Int) - (s : Int)) * (((s : Int) + 1) * ((L : Int) - (s : Int)))) =
      (L : Int) * ((L : Int) + 1) * ((L : Int) + 2) * ((L : Int) * (L : Int) + 2 * (L : Int) + 2) := by
  induction L with
  | zero => rfl
  | succ k ih =>
    have hstep :
        sumRange (k + 1) (fun s =>
          ((s : Int) + 1) * (((k + 1 : Nat) : Int) - (s : Int)) *
          (((s : Int) + 1) * (((k + 1 : Nat) : Int) - (s : Int)))) =
        sumRange k (fun s =>
          ((s : Int) + 1) * ((k : Int) - (s : Int)) *
          (((s : Int) + 1) * ((k : Int) - (s : Int)))) + shamirG k := by
      have hsplit :
          sumRange (k + 1) (fun s =>
            ((s : Int) + 1) * (((k + 1 : Nat) : Int) - (s : Int)) *
            (((s : Int) + 1) * (((k + 1 : Nat) : Int) - (s : Int)))) =
          sumRange k (fun s =>
            ((s : Int) + 1) * (((k + 1 : Nat) : Int) - (s : Int)) *
            (((s : Int) + 1) * (((k + 1 : Nat) : Int) - (s : Int)))) +
          ((k : Int) + 1) * (((k + 1 : Nat) : Int) - (k : Int)) *
            (((k : Int) + 1) * (((k + 1 : Nat) : Int) - (k : Int))) := rfl
      unfold shamirG
      have hg_split :
          sumRange (k + 1) (fun s => ((s : Int) + 1) * ((s : Int) + 1) * (2 * (k : Int) + 1 - 2 * (s : Int))) =
          sumRange k (fun s => ((s : Int) + 1) * ((s : Int) + 1) * (2 * (k : Int) + 1 - 2 * (s : Int))) +
          ((k : Int) + 1) * ((k : Int) + 1) * (2 * (k : Int) + 1 - 2 * (k : Int)) := rfl
      rw [hsplit, hg_split]
      have hlast :
          ((k : Int) + 1) * (((k + 1 : Nat) : Int) - (k : Int)) *
            (((k : Int) + 1) * (((k + 1 : Nat) : Int) - (k : Int))) =
          ((k : Int) + 1) * ((k : Int) + 1) * (2 * (k : Int) + 1 - 2 * (k : Int)) := by
        have h1 : ((k + 1 : Nat) : Int) - (k : Int) = 1 := by omega
        have h2 : 2 * (k : Int) + 1 - 2 * (k : Int) = 1 := by omega
        rw [h1, h2, Int.mul_one, Int.mul_one]
      have hfun : (fun s : Nat =>
            ((s : Int) + 1) * (((k + 1 : Nat) : Int) - (s : Int)) *
            (((s : Int) + 1) * (((k + 1 : Nat) : Int) - (s : Int)))) =
          (fun s : Nat =>
            ((s : Int) + 1) * ((k : Int) - (s : Int)) *
            (((s : Int) + 1) * ((k : Int) - (s : Int))) +
            ((s : Int) + 1) * ((s : Int) + 1) * (2 * (k : Int) + 1 - 2 * (s : Int))) := by
        funext s
        let u : Int := (s : Int) + 1
        let v : Int := (k : Int) - (s : Int)
        have hks : ((k + 1 : Nat) : Int) - (s : Int) = v + 1 := by dsimp [v]; omega
        have h2v : 2 * (k : Int) + 1 - 2 * (s : Int) = 2 * v + 1 := by dsimp [v]; omega
        change u * (((k + 1 : Nat) : Int) - (s : Int)) * (u * (((k + 1 : Nat) : Int) - (s : Int))) =
          u * v * (u * v) + u * u * (2 * (k : Int) + 1 - 2 * (s : Int))
        rw [hks, h2v]
        rw [Int.mul_add u v 1, Int.mul_one, Int.add_mul (u * v) u (u * v + u)]
        rw [Int.mul_add (u * v) (u * v) u, Int.mul_add u (u * v) u]
        rw [Int.mul_add (u * u) (2 * v) 1, Int.mul_one]
        have eq1 : u * (u * v) = u * v * u := by
          rw [Int.mul_comm (u * v) u]
        have eq2 : u * u * (2 * v) = u * v * u + u * v * u := by
          have : (2 : Int) = 1 + 1 := rfl
          rw [this, Int.add_mul 1 1 v, Int.one_mul, Int.mul_add (u * u) v v]
          have h1 : u * u * v = u * v * u := by
            calc u * u * v = u * (u * v) := Int.mul_assoc u u v
              _ = u * (v * u) := by rw [Int.mul_comm u v]
              _ = u * v * u := (Int.mul_assoc u v u).symm
          rw [h1]
        rw [eq1, eq2]; omega
      rw [hlast, hfun, sumRange_add]; omega
    rw [hstep, Int.mul_add, ih]
    have hg30 : 30 * shamirG k = 5 * (((k : Int) + 1) * ((k : Int) + 2) *
        ((k : Int) * (k : Int) + 3 * (k : Int) + 3)) := by
      have h := shamirG_exact k
      calc 30 * shamirG k = 5 * (6 * shamirG k) := by rw [← Int.mul_assoc]; rfl
        _ = _ := by rw [h]
    rw [hg30]
    let x : Int := (k : Int)
    have hxn : ((k + 1 : Nat) : Int) = x + 1 := by omega
    rw [hxn]
    change x * (x + 1) * (x + 2) * (x * x + 2 * x + 2) +
        5 * ((x + 1) * (x + 2) * (x * x + 3 * x + 3)) =
      (x + 1) * (x + 1 + 1) * (x + 1 + 2) * ((x + 1) * (x + 1) + 2 * (x + 1) + 2)
    have hlhs_f : x * (x + 1) * (x + 2) * (x * x + 2 * x + 2) +
        5 * ((x + 1) * (x + 2) * (x * x + 3 * x + 3)) =
      ((x + 1) * (x + 2)) * (x * (x * x + 2 * x + 2) + 5 * (x * x + 3 * x + 3)) := by
      have c1 : x * (x + 1) * (x + 2) * (x * x + 2 * x + 2) =
          ((x + 1) * (x + 2)) * (x * (x * x + 2 * x + 2)) := by
        rw [Int.mul_assoc x (x + 1) (x + 2), Int.mul_comm x ((x + 1) * (x + 2)), Int.mul_assoc]
      have c2 : 5 * ((x + 1) * (x + 2) * (x * x + 3 * x + 3)) =
          ((x + 1) * (x + 2)) * (5 * (x * x + 3 * x + 3)) := by
        rw [Int.mul_left_comm]
      rw [c1, c2, ← Int.mul_add]
    have hrhs_f : (x + 1) * (x + 1 + 1) * (x + 1 + 2) * ((x + 1) * (x + 1) + 2 * (x + 1) + 2) =
      ((x + 1) * (x + 2)) * ((x + 3) * (x * x + 4 * x + 5)) := by
      have r1 : x + 1 + 1 = x + 2 := by omega
      have r2 : x + 1 + 2 = x + 3 := by omega
      have r3 : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
        rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
      rw [r1, r2, r3, Int.mul_assoc ((x + 1) * (x + 2)) (x + 3)]
      congr 2; omega
    rw [hlhs_f, hrhs_f]
    congr 1
    have i1 : x * (x * x + 2 * x + 2) = x * x * x + 2 * (x * x) + 2 * x := by
      rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc x x x]
      have a : x * (2 * x) = 2 * (x * x) := by rw [Int.mul_left_comm]
      have b : x * 2 = 2 * x := Int.mul_comm x 2
      rw [a, b]
    have i2 : (x + 3) * (x * x + 4 * x + 5) = x * x * x + 7 * (x * x) + 17 * x + 15 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, ← Int.mul_assoc x x x]
      have a : x * (4 * x) = 4 * (x * x) := by rw [Int.mul_left_comm]
      have b : x * 5 = 5 * x := Int.mul_comm x 5
      have c : 3 * (4 * x) = 12 * x := by rw [← Int.mul_assoc]; rfl
      rw [a, b, c]; omega
    rw [i1, i2]; omega

/-- Pure-`Init` polynomial identity 4d (Shamir Rayleigh identity for ALL `L : Nat`):
cross-multiplied form of
`(quad / 2) / norm2 = 5 / (L^2 + 2*L + 2)` with zero division. -/
theorem shamir_parabolic_rayleigh_exact_all_L (L : Nat) :
    let quad2 := sumRange (L + 1) (fun s =>
      ((L : Int) - 2 * (s : Int)) * ((L : Int) - 2 * (s : Int)))
    let norm2 := sumRange L (fun s =>
      ((s : Int) + 1) * ((L : Int) - (s : Int)) * (((s : Int) + 1) * ((L : Int) - (s : Int))))
    quad2 * ((L : Int) * (L : Int) + 2 * (L : Int) + 2) = 10 * norm2 := by
  intro quad2 norm2
  have hq : 3 * quad2 = (L : Int) * ((L : Int) + 1) * ((L : Int) + 2) := shamir_quad_sum_exact L
  have hn : 30 * norm2 =
      (L : Int) * ((L : Int) + 1) * ((L : Int) + 2) * ((L : Int) * (L : Int) + 2 * (L : Int) + 2) :=
    shamir_norm2_exact_all_L L
  have h3 : 3 * (quad2 * ((L : Int) * (L : Int) + 2 * (L : Int) + 2)) = 3 * (10 * norm2) := by
    calc 3 * (quad2 * ((L : Int) * (L : Int) + 2 * (L : Int) + 2))
        = (3 * quad2) * ((L : Int) * (L : Int) + 2 * (L : Int) + 2) := by rw [← Int.mul_assoc]
      _ = _ := by rw [hq]
      _ = 30 * norm2 := hn.symm
      _ = 3 * (10 * norm2) := by rw [← Int.mul_assoc]; rfl
  exact Int.eq_of_mul_eq_mul_left (by decide : (3 : Int) ≠ 0) h3

/-! ## Section 5: Exact `L_s = 2` General Mobius `(b, c, m_f)` Characteristic Roots -/

/-- Numerator trace/product identities M1 for `L_s = 2` Mobius eigenvalue expressions
`lm = (b - c)*(1 + m_f)` and `lp = 3*b + c - (b + 3*c)*m_f`.
The exact 4x4 matrix characteristic-root check is performed in `verify_zero_float.py`. -/
theorem int_ls2_trace_and_product (b c mf : Int) :
    let lm := (b - c) * (1 + mf)
    let lp := 3 * b + c - (b + 3 * c) * mf
    lm + lp = 4 * (b - c * mf) ∧
    lm * lp = -(b - c) * (mf + 1) * (b * mf - 3 * b + 3 * c * mf - c) := by
  intro lm lp
  constructor
  · dsimp [lm, lp]
    have e1 : (b - c) * (1 + mf) = b + b * mf - c - c * mf := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one]; omega
    have e2 : (b + 3 * c) * mf = b * mf + 3 * (c * mf) := by
      rw [Int.add_mul, Int.mul_assoc]
    rw [e1, e2]; omega
  · dsimp [lm, lp]
    have e2 : 1 + mf = mf + 1 := by omega
    have e3 : 3 * b + c - (b + 3 * c) * mf = -(b * mf - 3 * b + 3 * c * mf - c) := by
      rw [Int.add_mul, Int.mul_assoc]; omega
    rw [e2, e3, Int.mul_neg, Int.neg_mul, Int.neg_mul]

/-- Exact specializations of the `L_s = 2` Mobius threshold formula `M_5^{crit} = 1 + lam_minus`:
- Shamir `(1, 0, 0)`: `lam_minus = 1/2`, `M_5^{crit} = 3/2`
- Shamir `(1, 0, 1/20)`: `lam_minus = 21/40`, `M_5^{crit} = 61/40`
- Borici `(1, 1, mf)`: `lam_minus = 0`, `M_5^{crit} = 1`
- RBC/UKQCD Mobius `(3/2, 1/2, 0)`: `lam_minus = 2/9`, `M_5^{crit} = 11/9`
- RBC/UKQCD Mobius `(3/2, 1/2, 1/20)`: `lam_minus = 42/181`, `M_5^{crit} = 223/181`. -/
theorem int_ls2_specializations :
    -- Cross-multiplied exact rational identities (zero integer division):
    -- (b, c, mf) scaled by common denominator q:
    --   lam_minus = (b - c)*(q + mf) * q / (2 * (b*b*q + c*c*mf))
    -- Shamir (1, 0, 0), q=1: lam = 1/2
    ((1 - 0) * (1 + 0) * 1 * 2 : Int) = 1 * (2 * (1 * 1 * 1 + 0 * 0 * 0)) ∧
    -- Shamir (1, 0, 1/20), q=20: b=20, c=0, mf=1 => lam = 21/40
    ((20 - 0) * (20 + 1) * 20 * 40 : Int) = 21 * (2 * (20 * 20 * 20 + 0 * 0 * 1)) ∧
    -- Borici (1, 1, mf): numerator identically zero
    ∀ mf : Int, ((1 - 1) * (1 + mf) : Int) = 0 ∧
    -- Mobius (3/2, 1/2, 0): b=3, c=1, q=2, mf=0 => lam = 2/9
    ((3 - 1) * (2 + 0) * 2 * 9 : Int) = 2 * (2 * (3 * 3 * 2 + 1 * 1 * 0)) ∧
    -- Mobius (3/2, 1/2, 1/20): b=30, c=10, q=20, mf=1 => lam = 42/181
    ((30 - 10) * (20 + 1) * 20 * 181 : Int) = 42 * (2 * (30 * 30 * 20 + 10 * 10 * 1)) := by
  refine ⟨by decide, by decide, fun mf => ?_⟩
  refine ⟨by omega, by decide, by decide⟩

/-! ## Section 6: Closed integer checks -/

/-- Integer cofactor arithmetic 6a (1D Wilson `r = 1/2, m_0 = 1/2, T = 3`):
checks via `decide` that the scaled 3x3 integer blocks `4*D_+` and `4*D_-`
both have determinant `88` and yield `S_+(2, 0) = +9/22 > 0` and `-S_-(2, 0) = -1/22 < 0`. -/
theorem int_cofactor_arithmetic_r_half :
    -- 4*D_+ = [[4, 1, 0], [-3, 4, 1], [0, -3, 4]], det = 88, cofactor(0,2) = 9
    let dp_det : Int := 4 * (4 * 4 - 1 * (-3)) - 1 * ((-3) * 4 - 1 * 0)
    -- 4*D_- = [[4, -3, 0], [1, 4, -3], [0, 1, 4]], det = 88, cofactor(0,2) = 1
    let dm_det : Int := 4 * (4 * 4 - (-3) * 1) - (-3) * (1 * 4 - (-3) * 0)
    dp_det = 88 ∧ dm_det = 88 ∧
    (4 * ((-3) * (-3)) * 22 = 9 * dp_det) ∧
    (-(4 * (1 * 1)) * 22 = (-1) * dm_det) ∧
    (9 : Int) > 0 ∧ (-1 : Int) < 0 := by
  decide

/-- Hard-coded integer 4-vector action for `S_mag = sum_a sigma_a x tau_a`
(derived from Pauli matrices in `verify_zero_float.py` and the tests). -/
def smagMulVec (v : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (v0, v1, v2, v3) := v
  -- S_mag = [[1,0,0,0], [0,-1,2,0], [0,2,-1,0], [0,0,0,1]]
  (v0, -v1 + 2 * v2, 2 * v1 - v2, v3)

/-- Integer check 6b (Hard-coded `4x4` `S_mag` eigenvectors and LSSW bound arithmetic):
1. Explicit action of `S_mag = sum_a sigma_a x tau_a` on all four basis eigenvectors:
   `(1,0,0,0)`, `(0,0,0,1)`, `(0,1,1,0)` have eigenvalue `+1`, and `(0,1,-1,0)`
   has eigenvalue `-3` (trace `0`, Frobenius norm squared `12`).
2. Cross-multiplied integer arithmetic for the LSSW bound formulas derived in the clover section of the paper:
   - Lower bound `(m_0 + 1) - (3/2)*c_SW` equals `0` at `(0, 2/3)`.
   - 1-site upper bound `(m_0 + 4) - (3/2)*c_SW` equals `-1/2 < 0` at `(0, 3)`.
   - `L >= 4` 7-site star upper bound `(m_0 + 32/11) - (105/88)*c_SW` equals
     `-13/176 < 0` at `(0, 5/2)`. -/
theorem smag_four_eigenvectors_arithmetic :
    smagMulVec (1, 0, 0, 0) = (1, 0, 0, 0) ∧
    smagMulVec (0, 0, 0, 1) = (0, 0, 0, 1) ∧
    smagMulVec (0, 1, 1, 0) = (0, 1, 1, 0) ∧
    smagMulVec (0, 1, -1, 0) = (0, -3, 3, 0) ∧
    (3 * 1 + 1 * (-3) : Int) = 0 ∧
    (3 * 1 * 1 + 1 * (-3) * (-3) : Int) = 12 ∧
    -- Universal lower bound at m0=0, csw=2/3: 1 - (3/2)*(2/3) = 0
    (2 * 1 - 2 : Int) = 0 ∧
    -- 1-site upper bound at m0=0, csw=8/3: 4 - (3/2)*(8/3) = 0, at csw=3: 2*4 - 3*3 = -1 < 0
    (2 * 4 - 3 * 3 : Int) = -1 ∧
    -- 7-site star upper bound at m0=0, csw=5/2: 88*(32/11) - 105*(5/2) = 256 - 525/2 = -13/2 < 0
    (2 * 256 - 105 * 5 : Int) = -13 := by
  decide

/-- Integer check 6c (arithmetic for the explicit `2x2` matrix `[[2, -5], [-5, 2]]`):
this matrix represents `10*Re(B_+)` for Shamir `L_s = 2, M_5 = 9/5, m_f = 0`
(trace `4`, determinant `-21 < 0`, eigenvectors `(1,1)` with `-3` and `(1,-1)` with `7`). -/
theorem int_matrix_2_neg5_arithmetic :
    -- 10*Re(B_+) = [[2, -5], [-5, 2]]
    let tr10 : Int := 2 + 2
    let det10 : Int := 2 * 2 - (-5) * (-5)
    tr10 = 4 ∧ det10 = -21 ∧ det10 < 0 ∧
    -- Eigenvectors (1, 1) -> eigenvalue -3 < 0, and (1, -1) -> eigenvalue +7 > 0
    (2 * 1 + (-5) * 1 : Int) = -3 ∧
    (2 * 1 + (-5) * (-1) : Int) = 7 := by
  decide

/-- Integer check 6d (cross-multiplied gap comparisons below `9/5`):
checks `11/9 < 9/5` (gap `26/45`), `1 < 9/5` (gap `4/5`), and `3/2 < 9/5` (gap `3/10`). -/
theorem int_threshold_gap_arithmetic :
    (9 * 9 - 5 * 11 : Int) = 26 ∧ (26 : Int) > 0 ∧
    (9 * 1 - 5 * 1 : Int) = 4 ∧ (4 : Int) > 0 ∧
    (9 * 2 - 5 * 3 : Int) = 3 ∧ (3 : Int) > 0 := by
  decide

end AccretivityRP
