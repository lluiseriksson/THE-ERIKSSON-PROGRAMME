/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-0QNYJBAM9Q9509B5/
  Paper: Complete Resolution of Murray's Conjecture on Homothety of Associative Bilinear Forms on Frobenius and Hopf Algebras
  Source: papers/2026/12/0Q/ARR-2026-0QNYJBAM9Q9509B5/src/lean/MurrayFrobenius/CatalanSqrt.lean (2026-12-18)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  MurrayFrobenius/CatalanSqrt.lean
  Pure-Init Lean 4.36.0 formalization of the Catalan-binomial square root
  in Z[1/2][[t]] and abstract self-adjoint nilpotent square roots over any
  ring with 2 invertible (characteristic != 2).
-/

namespace MurrayFrobenius

/-- Finite sum of `f 0 + f 1 + ... + f (n - 1)` in `Nat`. -/
def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => sumNat m f + f m

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

/-- Structurally recursive fuel-based Catalan table `catalanAux fuel k`:
    for `k <= fuel`, equals the `k`-th Catalan number. -/
def catalanAux : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, m + 1 =>
    sumNat (m + 1) (fun j => catalanAux fuel j * catalanAux fuel (m - j))

theorem catalanAux_eq (f1 f2 k : Nat) (h1 : k ≤ f1) (h2 : k ≤ f2) :
    catalanAux f1 k = catalanAux f2 k := by
  match k with
  | 0 =>
    cases f1 <;> cases f2 <;> rfl
  | m + 1 =>
    cases f1 with
    | zero => exact absurd h1 (Nat.not_succ_le_zero m)
    | succ f1' =>
      cases f2 with
      | zero => exact absurd h2 (Nat.not_succ_le_zero m)
      | succ f2' =>
        simp only [catalanAux]
        apply sumNat_congr
        intro j hj
        have h1j : j ≤ f1' := by omega
        have h2j : j ≤ f2' := by omega
        have h1m : m - j ≤ f1' := by omega
        have h2m : m - j ≤ f2' := by omega
        rw [catalanAux_eq f1' f2' j h1j h2j,
            catalanAux_eq f1' f2' (m - j) h1m h2m]
termination_by k

/-- Catalan numbers defined via Segner's recurrence. -/
def catalan (n : Nat) : Nat := catalanAux n n

theorem catalan_zero : catalan 0 = 1 := rfl
theorem catalan_one : catalan 1 = 1 := rfl
theorem catalan_two : catalan 2 = 2 := rfl
theorem catalan_three : catalan 3 = 5 := rfl
theorem catalan_four : catalan 4 = 14 := rfl

theorem catalan_succ (m : Nat) :
    catalan (m + 1) = sumNat (m + 1) (fun j => catalan j * catalan (m - j)) := by
  unfold catalan
  simp only [catalanAux]
  apply sumNat_congr
  intro j hj
  rw [catalanAux_eq m j j (by omega) (Nat.le_refl j),
      catalanAux_eq m (m - j) (m - j) (by omega) (Nat.le_refl (m - j))]

/-- Finite sum of `f 0 + ... + f (n - 1)` in `Int`. -/
def sumInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => sumInt m f + f m

theorem sumInt_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumInt_const_mul (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt, ih, Int.mul_add]

theorem sumInt_ofNat (n : Nat) (f : Nat → Nat) :
    sumInt n (fun i => (f i : Int)) = (sumNat n f : Int) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt, sumNat, ih, Int.natCast_add]

/-- Sign `(-1)^k` in `Int`. -/
def altSign : Nat → Int
  | 0 => 1
  | k + 1 => -(altSign k)

theorem altSign_add (a b : Nat) : altSign (a + b) = altSign a * altSign b := by
  induction b with
  | zero => simp [altSign]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [altSign, ih, Int.mul_neg]

/-- Scaled integer numerators of the Catalan-binomial coefficients `c_r = binom(1/2, r)`:
    `c_0 = 1`, `c_r = (-1)^{r-1} * C_{r-1} / 2^{2r-1}` for `r >= 1`.
    Multiplying the degree-`k` Cauchy convolution `sum_{j=0}^k c_j c_{k-j}` by `2^{2k-2}`
    (for `k >= 2`) gives an exact integer expression that vanishes identically by Segner's recurrence. -/
def scaledConv (k : Nat) : Int :=
  match k with
  | 0 => 1
  | 1 => 1
  | m + 2 =>
    altSign (m + 1) * (catalan (m + 1) : Int) +
      sumInt (m + 1) (fun i =>
        (altSign i * (catalan i : Int)) * (altSign (m - i) * (catalan (m - i) : Int)))

theorem scaledConv_eq_zero (m : Nat) : scaledConv (m + 2) = 0 := by
  simp only [scaledConv]
  have hterm : ∀ i, i < m + 1 →
      (altSign i * (catalan i : Int)) * (altSign (m - i) * (catalan (m - i) : Int)) =
      altSign m * ((catalan i * catalan (m - i) : Nat) : Int) := by
    intro i hi
    have hle : i ≤ m := Nat.lt_succ_iff.mp hi
    have hadd : i + (m - i) = m := Nat.add_sub_of_le hle
    have hs : altSign i * altSign (m - i) = altSign m := by
      rw [← altSign_add, hadd]
    calc
      (altSign i * (catalan i : Int)) * (altSign (m - i) * (catalan (m - i) : Int))
          = (altSign i * altSign (m - i)) * ((catalan i : Int) * (catalan (m - i) : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (catalan i : Int), ← Int.mul_assoc]
      _ = altSign m * ((catalan i * catalan (m - i) : Nat) : Int) := by
            rw [hs, Int.natCast_mul]
  rw [sumInt_congr hterm, sumInt_const_mul, sumInt_ofNat]
  rw [← catalan_succ m]
  simp only [altSign, Int.neg_mul]
  omega

/-- Abstract unital associative ring with an anti-homomorphism `tr` (the B-transpose)
    and a central `half` satisfying `half + half = 1` (encoding `char(k) != 2`). -/
structure TransposedRing (E : Type) where
  zero : E
  one : E
  add : E → E → E
  neg : E → E
  mul : E → E → E
  tr : E → E
  half : E
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  tr_add : ∀ a b, tr (add a b) = add (tr a) (tr b)
  tr_neg : ∀ a, tr (neg a) = neg (tr a)
  tr_mul : ∀ a b, tr (mul a b) = mul (tr b) (tr a)
  tr_one : tr one = one
  tr_zero : tr zero = zero
  half_add_half : add half half = one
  half_comm : ∀ a, mul half a = mul a half
  tr_half : tr half = half

namespace TransposedRing

def pow {E : Type} (R : TransposedRing E) (a : E) : Nat → E
  | 0 => R.one
  | k + 1 => R.mul (pow R a k) a

def natSmul {E : Type} (R : TransposedRing E) : Nat → E → E
  | 0, _ => R.zero
  | n + 1, a => R.add (natSmul R n a) a

def intSmul {E : Type} (R : TransposedRing E) : Int → E → E
  | Int.ofNat n, a => natSmul R n a
  | Int.negSucc n, a => R.neg (natSmul R (n + 1) a)

def sumE {E : Type} (R : TransposedRing E) (n : Nat) (f : Nat → E) : E :=
  match n with
  | 0 => R.zero
  | m + 1 => R.add (sumE R m f) (f m)

section Ops

variable {E : Type} (R : TransposedRing E)

theorem add_zero (a : E) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem neg_add (a : E) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

theorem add_left_cancel {a b c : E} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add, R.zero_add, R.zero_add] at h1
  exact h1

theorem mul_zero (a : E) : R.mul a R.zero = R.zero := by
  apply R.add_left_cancel (a := R.mul a R.zero)
  rw [← R.mul_add, R.zero_add, R.add_zero]

theorem zero_mul (a : E) : R.mul R.zero a = R.zero := by
  apply R.add_left_cancel (a := R.mul R.zero a)
  rw [← R.add_mul, R.zero_add, R.add_zero]

theorem neg_eq_of_add_eq_zero {a b : E} (h : R.add a b = R.zero) : b = R.neg a := by
  apply R.add_left_cancel (a := a)
  rw [h, R.add_neg]

theorem neg_zero : R.neg R.zero = R.zero := by
  symm
  exact R.neg_eq_of_add_eq_zero (R.zero_add R.zero)

theorem mul_neg (a b : E) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply R.neg_eq_of_add_eq_zero
  rw [← R.mul_add, R.add_neg, R.mul_zero]

theorem neg_mul (a b : E) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply R.neg_eq_of_add_eq_zero
  rw [← R.add_mul, R.add_neg, R.zero_mul]

theorem neg_neg (a : E) : R.neg (R.neg a) = a := by
  symm
  apply R.neg_eq_of_add_eq_zero
  exact R.neg_add a

theorem neg_add_distrib (a b : E) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply R.neg_eq_of_add_eq_zero
  calc
    R.add (R.add a b) (R.add (R.neg a) (R.neg b))
        = R.add (R.add a (R.neg a)) (R.add b (R.neg b)) := by
          rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a),
              R.add_assoc (R.neg a), ← R.add_assoc]
    _ = R.add R.zero R.zero := by rw [R.add_neg, R.add_neg]
    _ = R.zero := R.zero_add R.zero

theorem pow_succ (a : E) (k : Nat) : R.pow a (k + 1) = R.mul (R.pow a k) a := rfl

theorem pow_add (a : E) (m n : Nat) : R.pow a (m + n) = R.mul (R.pow a m) (R.pow a n) := by
  induction n with
  | zero => simp [pow, R.mul_one]
  | succ k ih =>
    rw [Nat.add_succ, pow_succ, pow_succ, ih, R.mul_assoc]

theorem pow_comm_self (a : E) (k : Nat) : R.mul a (R.pow a k) = R.mul (R.pow a k) a := by
  induction k with
  | zero => simp [pow, R.mul_one, R.one_mul]
  | succ m ih =>
    simp only [pow]
    rw [← R.mul_assoc, ih]

theorem tr_pow (a : E) (h : R.tr a = a) (k : Nat) : R.tr (R.pow a k) = R.pow a k := by
  induction k with
  | zero => exact R.tr_one
  | succ m ih =>
    simp only [pow]
    rw [R.tr_mul, h, ih, R.pow_comm_self]

theorem half_pow_comm (k : Nat) (a : E) : R.mul (R.pow R.half k) a = R.mul a (R.pow R.half k) := by
  induction k with
  | zero => simp [pow, R.one_mul, R.mul_one]
  | succ m ih =>
    simp only [pow]
    rw [R.mul_assoc, R.half_comm, ← R.mul_assoc, ih, R.mul_assoc]

theorem tr_half_pow (k : Nat) : R.tr (R.pow R.half k) = R.pow R.half k :=
  R.tr_pow R.half R.tr_half k

theorem tr_natSmul (n : Nat) (a : E) : R.tr (R.natSmul n a) = R.natSmul n (R.tr a) := by
  induction n with
  | zero => exact R.tr_zero
  | succ m ih => simp only [natSmul, R.tr_add, ih]

theorem tr_intSmul (z : Int) (a : E) : R.tr (R.intSmul z a) = R.intSmul z (R.tr a) := by
  cases z with
  | ofNat n => exact R.tr_natSmul n a
  | negSucc n => simp only [intSmul, R.tr_neg, R.tr_natSmul]

theorem tr_sumE (n : Nat) (f : Nat → E) :
    R.tr (R.sumE n f) = R.sumE n (fun i => R.tr (f i)) := by
  induction n with
  | zero => exact R.tr_zero
  | succ m ih => simp only [sumE, R.tr_add, ih]

theorem sumE_congr {n : Nat} {f g : Nat → E} (h : ∀ i, i < n → f i = g i) :
    R.sumE n f = R.sumE n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumE]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumE_zero (n : Nat) : R.sumE n (fun _ => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumE, ih, R.zero_add]

theorem mul_sumE (a : E) (n : Nat) (f : Nat → E) :
    R.mul a (R.sumE n f) = R.sumE n (fun i => R.mul a (f i)) := by
  induction n with
  | zero => exact R.mul_zero a
  | succ m ih => simp only [sumE, R.mul_add, ih]

theorem sumE_mul (n : Nat) (f : Nat → E) (a : E) :
    R.mul (R.sumE n f) a = R.sumE n (fun i => R.mul (f i) a) := by
  induction n with
  | zero => exact R.zero_mul a
  | succ m ih => simp only [sumE, R.add_mul, ih]

theorem sumE_add (n : Nat) (f g : Nat → E) :
    R.sumE n (fun i => R.add (f i) (g i)) = R.add (R.sumE n f) (R.sumE n g) := by
  induction n with
  | zero => symm; exact R.zero_add R.zero
  | succ m ih =>
    simp only [sumE, ih]
    rw [R.add_assoc, ← R.add_assoc (R.sumE m g), R.add_comm (R.sumE m g) (f m),
        R.add_assoc (f m), ← R.add_assoc]

theorem sumE_split (a b : Nat) (g : Nat → E) :
    R.sumE (a + b) g = R.add (R.sumE a g) (R.sumE b (fun t => g (a + t))) := by
  induction b with
  | zero => simp [sumE, R.add_zero]
  | succ b' ih =>
    rw [Nat.add_succ]
    simp only [sumE, ih, R.add_assoc]

theorem sumE_peel_bot (n : Nat) (f : Nat → E) :
    R.sumE (n + 1) f = R.add (f 0) (R.sumE n (fun i => f (i + 1))) := by
  induction n with
  | zero => simp [sumE, R.zero_add, R.add_zero]
  | succ k ih =>
    change R.add (R.sumE (k + 1) f) (f (k + 1)) = R.add (f 0) (R.add (R.sumE k (fun i => f (i + 1))) (f (k + 1)))
    rw [ih, R.add_assoc]

theorem natSmul_add_left (m n : Nat) (a : E) :
    R.natSmul (m + n) a = R.add (R.natSmul m a) (R.natSmul n a) := by
  induction n with
  | zero => simp [natSmul, R.add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [natSmul, ih, R.add_assoc]

theorem natSmul_mul_left (m n : Nat) (a : E) :
    R.natSmul (m * n) a = R.natSmul n (R.natSmul m a) := by
  induction n with
  | zero => simp [natSmul]
  | succ k ih =>
    rw [Nat.mul_succ, R.natSmul_add_left, ih]
    rfl

theorem natSmul_mul_elem (n : Nat) (a b : E) :
    R.mul (R.natSmul n a) b = R.natSmul n (R.mul a b) := by
  induction n with
  | zero => exact R.zero_mul b
  | succ k ih => simp only [natSmul, R.add_mul, ih]

theorem mul_natSmul_elem (n : Nat) (a b : E) :
    R.mul a (R.natSmul n b) = R.natSmul n (R.mul a b) := by
  induction n with
  | zero => exact R.mul_zero a
  | succ k ih => simp only [natSmul, R.mul_add, ih]

theorem intSmul_zero (a : E) : R.intSmul 0 a = R.zero := rfl
theorem intSmul_one (a : E) : R.intSmul 1 a = a := by simp [intSmul, natSmul, R.zero_add]

theorem intSmul_neg (z : Int) (a : E) : R.intSmul (-z) a = R.neg (R.intSmul z a) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      change R.intSmul 0 a = R.neg R.zero
      rw [R.intSmul_zero, R.neg_zero]
    | succ m => rfl
  | negSucc n =>
    simp only [Int.neg_negSucc, intSmul, R.neg_neg]

theorem intSmul_mul_elem (z : Int) (a b : E) :
    R.mul (R.intSmul z a) b = R.intSmul z (R.mul a b) := by
  cases z with
  | ofNat n => exact R.natSmul_mul_elem n a b
  | negSucc n => simp only [intSmul, R.neg_mul, R.natSmul_mul_elem]

theorem mul_intSmul_elem (z : Int) (a b : E) :
    R.mul a (R.intSmul z b) = R.intSmul z (R.mul a b) := by
  cases z with
  | ofNat n => exact R.mul_natSmul_elem n a b
  | negSucc n => simp only [intSmul, R.mul_neg, R.mul_natSmul_elem]

theorem intSmul_subNatNat (m n : Nat) (a : E) :
    R.intSmul (Int.subNatNat m n) a = R.add (R.natSmul m a) (R.neg (R.natSmul n a)) := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero =>
      change R.zero = R.add R.zero (R.neg R.zero)
      rw [R.neg_zero, R.zero_add]
    | succ k =>
      change R.neg (R.natSmul (k + 1) a) = R.add R.zero (R.neg (R.natSmul (k + 1) a))
      rw [R.zero_add]
  | succ m' ih =>
    cases n with
    | zero =>
      have h0 : Int.subNatNat (m' + 1) 0 = Int.ofNat (m' + 1) := by simp [Int.subNatNat]
      rw [h0]
      change R.natSmul (m' + 1) a = R.add (R.natSmul (m' + 1) a) (R.neg R.zero)
      rw [R.neg_zero, R.add_zero]
    | succ n' =>
      have hstep : Int.subNatNat (m' + 1) (n' + 1) = Int.subNatNat m' n' := by
        simp [Int.subNatNat]
      rw [hstep, ih n']
      simp only [natSmul, R.neg_add_distrib]
      rw [R.add_assoc (R.natSmul m' a) a, ← R.add_assoc a (R.neg (R.natSmul n' a)),
          R.add_comm a (R.neg (R.natSmul n' a)), R.add_assoc (R.neg (R.natSmul n' a)),
          R.add_neg, R.add_zero]

theorem intSmul_add_left (x y : Int) (a : E) :
    R.intSmul (x + y) a = R.add (R.intSmul x a) (R.intSmul y a) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact R.natSmul_add_left m n a
    | negSucc n => exact R.intSmul_subNatNat m (n + 1) a
  | negSucc m =>
    cases y with
    | ofNat n =>
      rw [Int.add_comm, R.add_comm]
      exact R.intSmul_subNatNat n (m + 1) a
    | negSucc n =>
      have hneg : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [hneg]
      change R.neg (R.natSmul (m + n + 2) a) =
        R.add (R.neg (R.natSmul (m + 1) a)) (R.neg (R.natSmul (n + 1) a))
      have hmn : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [hmn, R.natSmul_add_left, R.neg_add_distrib]

theorem natSmul_neg_elem (n : Nat) (b : E) :
    R.natSmul n (R.neg b) = R.neg (R.natSmul n b) := by
  induction n with
  | zero => exact R.neg_zero.symm
  | succ k ih => simp only [natSmul, ih, R.neg_add_distrib]

theorem intSmul_mul_left (x y : Int) (a : E) :
    R.intSmul (x * y) a = R.intSmul x (R.intSmul y a) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      change R.natSmul (m * n) a = R.natSmul m (R.natSmul n a)
      rw [Nat.mul_comm, R.natSmul_mul_left]
    | negSucc n =>
      have hm : (Int.ofNat m) * (Int.negSucc n) = -(Int.ofNat (m * (n + 1))) := by
        rw [Int.negSucc_eq, Int.mul_neg]
        rfl
      rw [hm, R.intSmul_neg]
      change R.neg (R.natSmul (m * (n + 1)) a) = R.natSmul m (R.neg (R.natSmul (n + 1) a))
      rw [R.natSmul_neg_elem, Nat.mul_comm, R.natSmul_mul_left]
  | negSucc m =>
    cases y with
    | ofNat n =>
      have hm : (Int.negSucc m) * (Int.ofNat n) = -(Int.ofNat ((m + 1) * n)) := by
        rw [Int.negSucc_eq, Int.neg_mul]
        rfl
      rw [hm, R.intSmul_neg]
      change R.neg (R.natSmul ((m + 1) * n) a) = R.neg (R.natSmul (m + 1) (R.natSmul n a))
      rw [Nat.mul_comm, R.natSmul_mul_left]
    | negSucc n =>
      have hm : (Int.negSucc m) * (Int.negSucc n) = Int.ofNat ((m + 1) * (n + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]
        rfl
      rw [hm]
      change R.natSmul ((m + 1) * (n + 1)) a = R.neg (R.natSmul (m + 1) (R.neg (R.natSmul (n + 1) a)))
      rw [R.natSmul_neg_elem, R.neg_neg, Nat.mul_comm, R.natSmul_mul_left]

theorem intSmul_sumInt (n : Nat) (f : Nat → Int) (a : E) :
    R.intSmul (sumInt n f) a = R.sumE n (fun i => R.intSmul (f i) a) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt, sumE, R.intSmul_add_left, ih]

/-- The `r`-th Catalan-binomial coefficient embedded in `E` via `half`:
    `c 0 = 1`, `c (r + 1) = (-1)^r * C_r * half^{2r + 1}`. -/
def catCoeff : Nat → E
  | 0 => R.one
  | r + 1 => R.intSmul (altSign r * (catalan r : Int)) (R.pow R.half (2 * r + 1))

theorem tr_catCoeff (r : Nat) : R.tr (R.catCoeff r) = R.catCoeff r := by
  cases r with
  | zero => exact R.tr_one
  | succ m =>
    simp only [catCoeff, R.tr_intSmul, R.tr_half_pow]

theorem catCoeff_comm (r : Nat) (a : E) : R.mul (R.catCoeff r) a = R.mul a (R.catCoeff r) := by
  cases r with
  | zero => simp [catCoeff, R.one_mul, R.mul_one]
  | succ m =>
    simp only [catCoeff, R.intSmul_mul_elem, R.mul_intSmul_elem, R.half_pow_comm]

theorem two_mul_half : R.intSmul 2 R.half = R.one := by
  change R.add (R.add R.zero R.half) R.half = R.one
  rw [R.zero_add, R.half_add_half]

theorem two_mul_half_pow (k : Nat) :
    R.intSmul 2 (R.pow R.half (k + 1)) = R.pow R.half k := by
  rw [R.pow_succ, ← R.mul_intSmul_elem, R.two_mul_half, R.mul_one]

/-- Degree-`k` Cauchy convolution of `catCoeff` in `E`. -/
def catConv (k : Nat) : E :=
  R.sumE (k + 1) (fun j => R.mul (R.catCoeff j) (R.catCoeff (k - j)))

theorem catConv_zero : R.catConv 0 = R.one := by
  change R.add R.zero (R.mul (R.catCoeff 0) (R.catCoeff 0)) = R.one
  rw [R.zero_add]
  exact R.one_mul R.one

theorem catConv_one : R.catConv 1 = R.one := by
  change R.add (R.add R.zero (R.mul (R.catCoeff 0) (R.catCoeff 1)))
               (R.mul (R.catCoeff 1) (R.catCoeff 0)) = R.one
  rw [R.zero_add]
  have h1 : R.catCoeff 1 = R.half := by
    change R.intSmul (1 * (1 : Int)) (R.mul R.one R.half) = R.half
    rw [R.one_mul]
    exact R.intSmul_one R.half
  change R.add (R.mul R.one (R.catCoeff 1)) (R.mul (R.catCoeff 1) R.one) = R.one
  rw [h1, R.one_mul, R.mul_one, R.half_add_half]

/-- Key universal identity: for EVERY `m : Nat` (i.e. degree `k = m + 2 >= 2`),
    the Cauchy convolution `sum_{j=0}^{m+2} c_j * c_{m+2-j} = 0` in `E`. -/
theorem catConv_ge_two (m : Nat) : R.catConv (m + 2) = R.zero := by
  unfold catConv
  change R.add (R.sumE (m + 2) (fun j => R.mul (R.catCoeff j) (R.catCoeff (m + 2 - j))))
               (R.mul (R.catCoeff (m + 2)) (R.catCoeff (m + 2 - (m + 2)))) = R.zero
  rw [R.sumE_peel_bot (m + 1)]
  have hj0 : R.mul (R.catCoeff 0) (R.catCoeff (m + 2 - 0)) = R.catCoeff (m + 2) := by
    simp [catCoeff, R.one_mul]
  have hjn : R.mul (R.catCoeff (m + 2)) (R.catCoeff (m + 2 - (m + 2))) = R.catCoeff (m + 2) := by
    simp [catCoeff, R.mul_one]
  rw [hj0, hjn]
  rw [R.add_assoc, R.add_comm _ (R.catCoeff (m + 2)), ← R.add_assoc]
  have h2end : R.add (R.catCoeff (m + 2)) (R.catCoeff (m + 2)) =
      R.intSmul (altSign (m + 1) * (catalan (m + 1) : Int)) (R.pow R.half (2 * m + 2)) := by
    have hadd2 : ∀ x : E, R.add x x = R.intSmul 2 x := by
      intro x; change R.add x x = R.add (R.add R.zero x) x; rw [R.zero_add]
    rw [hadd2]
    simp only [catCoeff]
    rw [← R.intSmul_mul_left, Int.mul_comm 2, R.intSmul_mul_left]
    have hexp : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
    rw [hexp, R.two_mul_half_pow]
  rw [h2end]
  have hmid : ∀ i, i < m + 1 →
      R.mul (R.catCoeff (i + 1)) (R.catCoeff (m + 2 - (i + 1))) =
      R.intSmul ((altSign i * (catalan i : Int)) * (altSign (m - i) * (catalan (m - i) : Int)))
        (R.pow R.half (2 * m + 2)) := by
    intro i hi
    have hsub : m + 2 - (i + 1) = (m - i) + 1 := by omega
    rw [hsub]
    simp only [catCoeff]
    rw [R.intSmul_mul_elem, R.mul_intSmul_elem, ← R.intSmul_mul_left, ← R.pow_add]
    have hexp : (2 * i + 1) + (2 * (m - i) + 1) = 2 * m + 2 := by omega
    rw [hexp]
  rw [R.sumE_congr hmid, ← R.intSmul_sumInt, ← R.intSmul_add_left]
  have hzero : altSign (m + 1) * (catalan (m + 1) : Int) +
      sumInt (m + 1) (fun i =>
        (altSign i * (catalan i : Int)) * (altSign (m - i) * (catalan (m - i) : Int))) = 0 :=
    scaledConv_eq_zero m
  rw [hzero]
  exact R.intSmul_zero _

/-- Truncated Catalan-binomial square root `S = sum_{r=0}^{L-1} c_r N^r`. -/
def catalanSqrt (L : Nat) (N : E) : E :=
  R.sumE L (fun r => R.mul (R.catCoeff r) (R.pow N r))

/-- Theorem: If `N^t = N`, then the Catalan-binomial square root `S` is also self-adjoint (`S^t = S`). -/
theorem catalanSqrt_self_adjoint (L : Nat) (N : E) (hN : R.tr N = N) :
    R.tr (R.catalanSqrt L N) = R.catalanSqrt L N := by
  unfold catalanSqrt
  rw [R.tr_sumE]
  apply R.sumE_congr
  intro r _
  rw [R.tr_mul, R.tr_pow N hN r, R.tr_catCoeff r, ← R.catCoeff_comm]

theorem pow_eq_zero_of_ge {N : E} {L k : Nat} (hNL : R.pow N L = R.zero) (hk : L ≤ k) :
    R.pow N k = R.zero := by
  have hdecomp : k = L + (k - L) := by omega
  rw [hdecomp, R.pow_add, hNL, R.zero_mul]

theorem sumE_swap (a b : Nat) (f : Nat → Nat → E) :
    R.sumE a (fun i => R.sumE b (fun j => f i j)) =
    R.sumE b (fun j => R.sumE a (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [sumE]
    symm
    exact R.sumE_zero b
  | succ a' ih =>
    simp only [sumE]
    rw [ih, ← R.sumE_add]

theorem sumE_eq_of_eq {n m : Nat} (h : n = m) (f : Nat → E) :
    R.sumE n f = R.sumE m f := by
  rw [h]

/-- Anti-diagonal regrouping for square of a polynomial of degree `< L` modulo `N^L = 0`. -/
theorem poly_sq_mod_nilp (L : Nat) (c : Nat → E) (N : E)
    (hcomm : ∀ r x, R.mul (c r) x = R.mul x (c r))
    (hNL : R.pow N L = R.zero) :
    R.mul (R.sumE L (fun i => R.mul (c i) (R.pow N i)))
          (R.sumE L (fun j => R.mul (c j) (R.pow N j))) =
    R.sumE L (fun k => R.mul (R.sumE (k + 1) (fun j => R.mul (c j) (c (k - j)))) (R.pow N k)) := by
  have hterm : ∀ i j,
      R.mul (R.mul (c i) (R.pow N i)) (R.mul (c j) (R.pow N j)) =
      R.mul (R.mul (c i) (c j)) (R.pow N (i + j)) := by
    intro i j
    rw [R.mul_assoc (c i), ← R.mul_assoc (R.pow N i) (c j), ← hcomm j (R.pow N i),
        R.mul_assoc (c j), ← R.pow_add, ← R.mul_assoc]
  rw [R.sumE_mul]
  have h1 : R.sumE L (fun i => R.mul (R.mul (c i) (R.pow N i))
              (R.sumE L (fun j => R.mul (c j) (R.pow N j)))) =
            R.sumE L (fun i => R.sumE L (fun j => R.mul (R.mul (c i) (c j)) (R.pow N (i + j)))) := by
    apply R.sumE_congr
    intro i _
    rw [R.mul_sumE]
    apply R.sumE_congr
    intro j _
    exact hterm i j
  rw [h1]
  have hshift : ∀ i, i < L →
      R.sumE L (fun j => R.mul (R.mul (c i) (c j)) (R.pow N (i + j))) =
      R.sumE L (fun k => if i ≤ k then R.mul (R.mul (c i) (c (k - i))) (R.pow N k) else R.zero) := by
    intro i hi
    have hL1 : L = (L - i) + i := by omega
    have hL2 : L = i + (L - i) := by omega
    have hlhs : R.sumE L (fun j => R.mul (R.mul (c i) (c j)) (R.pow N (i + j))) =
        R.sumE (L - i) (fun j => R.mul (R.mul (c i) (c j)) (R.pow N (i + j))) := by
      rw [R.sumE_eq_of_eq hL1, R.sumE_split (L - i) i]
      have htail_zero : R.sumE i (fun t => R.mul (R.mul (c i) (c (L - i + t))) (R.pow N (i + (L - i + t)))) = R.zero := by
        have h0 : ∀ t, t < i → R.mul (R.mul (c i) (c (L - i + t))) (R.pow N (i + (L - i + t))) = R.zero := by
          intro t _
          rw [R.pow_eq_zero_of_ge hNL (by omega), R.mul_zero]
        rw [R.sumE_congr h0, R.sumE_zero]
      rw [htail_zero, R.add_zero]
    have hrhs : R.sumE L (fun k => if i ≤ k then R.mul (R.mul (c i) (c (k - i))) (R.pow N k) else R.zero) =
        R.sumE (L - i) (fun t => if i ≤ i + t then R.mul (R.mul (c i) (c (i + t - i))) (R.pow N (i + t)) else R.zero) := by
      rw [R.sumE_eq_of_eq hL2, R.sumE_split i (L - i)]
      have hhead_zero : R.sumE i (fun k => if i ≤ k then R.mul (R.mul (c i) (c (k - i))) (R.pow N k) else R.zero) = R.zero := by
        have h0 : ∀ k, k < i → (if i ≤ k then R.mul (R.mul (c i) (c (k - i))) (R.pow N k) else R.zero) = R.zero := by
          intro k hk
          have hnot : ¬(i ≤ k) := by omega
          simp [hnot]
        rw [R.sumE_congr h0, R.sumE_zero]
      rw [hhead_zero, R.zero_add]
    rw [hlhs, hrhs]
    apply R.sumE_congr
    intro t _
    have hle : i ≤ i + t := Nat.le_add_right i t
    simp [hle]
  rw [R.sumE_congr hshift, R.sumE_swap]
  apply R.sumE_congr
  intro k hk
  rw [R.sumE_mul]
  have hLk : L = (k + 1) + (L - (k + 1)) := by omega
  rw [R.sumE_eq_of_eq hLk, R.sumE_split (k + 1) (L - (k + 1))]
  have htail : R.sumE (L - (k + 1)) (fun t =>
      if k + 1 + t ≤ k then R.mul (R.mul (c (k + 1 + t)) (c (k - (k + 1 + t)))) (R.pow N k) else R.zero) = R.zero := by
    have h0 : ∀ t, t < L - (k + 1) →
        (if k + 1 + t ≤ k then R.mul (R.mul (c (k + 1 + t)) (c (k - (k + 1 + t)))) (R.pow N k) else R.zero) = R.zero := by
      intro t _
      have hnot : ¬(k + 1 + t ≤ k) := by omega
      simp [hnot]
    rw [R.sumE_congr h0, R.sumE_zero]
  rw [htail, R.add_zero]
  apply R.sumE_congr
  intro j hj
  have hle : j ≤ k := Nat.lt_succ_iff.mp hj
  simp [hle]

/-- MAIN ALGEBRAIC SQUARE-ROOT THEOREM (ALL NILPOTENCY INDICES `L >= 1`, ANY CHAR != 2):
    If `N^L = 0`, then `(catalanSqrt L N)^2 = 1 + N`. -/
theorem catalanSqrt_sq (L : Nat) (hL : 1 ≤ L) (N : E) (hNL : R.pow N L = R.zero) :
    R.mul (R.catalanSqrt L N) (R.catalanSqrt L N) = R.add R.one N := by
  unfold catalanSqrt
  rw [R.poly_sq_mod_nilp L R.catCoeff N R.catCoeff_comm hNL]
  cases L with
  | zero => exact absurd hL (Nat.not_succ_le_zero 0)
  | succ L1 =>
    cases L1 with
    | zero =>
      have hN0 : N = R.zero := by
        simpa [pow, R.one_mul] using hNL
      change R.add R.zero (R.mul (R.catConv 0) (R.pow N 0)) = R.add R.one N
      rw [R.zero_add, R.catConv_zero, hN0, R.add_zero]
      exact R.one_mul R.one
    | succ L2 =>
      rw [R.sumE_peel_bot (L2 + 1), R.sumE_peel_bot L2]
      have hk0 : R.mul (R.catConv 0) (R.pow N 0) = R.one := by
        rw [R.catConv_zero]; simp [pow, R.one_mul]
      have hk1 : R.mul (R.catConv 1) (R.pow N 1) = N := by
        rw [R.catConv_one]; simp [pow, R.one_mul]
      change R.add (R.mul (R.catConv 0) (R.pow N 0))
               (R.add (R.mul (R.catConv 1) (R.pow N 1))
                 (R.sumE L2 (fun i => R.mul (R.catConv (i + 2)) (R.pow N (i + 2))))) = R.add R.one N
      rw [hk0, hk1]
      have htail : R.sumE L2 (fun i => R.mul (R.catConv (i + 2)) (R.pow N (i + 2))) = R.zero := by
        have h0 : ∀ i, i < L2 → R.mul (R.catConv (i + 2)) (R.pow N (i + 2)) = R.zero := by
          intro i _
          rw [R.catConv_ge_two i, R.zero_mul]
        rw [R.sumE_congr h0, R.sumE_zero]
      rw [htail, R.add_zero]

/-- MAIN FACTORIZATION THEOREM:
    If `T = W^t * rho * W` is self-adjoint (`T^t = T`) and unipotent (`(T - 1)^L = 0`),
    and `W` has two-sided inverse `Winv`, then `V := catalanSqrt L (T - 1) * Winv`
    satisfies `V^t * V = rho`. -/
theorem homothety_factorization (L : Nat) (hL : 1 ≤ L)
    (W Winv rho T : E)
    (hWR : R.mul W Winv = R.one)
    (hTdef : T = R.mul (R.mul (R.tr W) rho) W)
    (hTsym : R.tr T = T)
    (hNilp : R.pow (R.add T (R.neg R.one)) L = R.zero) :
    let S := R.catalanSqrt L (R.add T (R.neg R.one))
    let V := R.mul S Winv
    R.mul (R.tr V) V = rho := by
  intro S V
  have hNsym : R.tr (R.add T (R.neg R.one)) = R.add T (R.neg R.one) := by
    rw [R.tr_add, hTsym, R.tr_neg, R.tr_one]
  have hSsym : R.tr S = S := R.catalanSqrt_self_adjoint L _ hNsym
  have hSsq : R.mul S S = T := by
    have h1 := R.catalanSqrt_sq L hL (R.add T (R.neg R.one)) hNilp
    rw [h1, R.add_comm R.one, R.add_assoc, R.neg_add, R.add_zero]
  have hWinvT : R.mul (R.tr Winv) (R.tr W) = R.one := by
    rw [← R.tr_mul, hWR, R.tr_one]
  have h_eq : R.mul (R.tr V) V = R.mul (R.mul (R.tr Winv) T) Winv := by
    change R.mul (R.tr (R.mul S Winv)) (R.mul S Winv) = _
    rw [R.tr_mul, hSsym, R.mul_assoc (R.tr Winv), ← R.mul_assoc S S, hSsq, ← R.mul_assoc]
  rw [h_eq, hTdef]
  calc
    R.mul (R.mul (R.tr Winv) (R.mul (R.mul (R.tr W) rho) W)) Winv
        = R.mul (R.mul (R.tr Winv) (R.mul (R.tr W) rho)) (R.mul W Winv) := by
          rw [← R.mul_assoc (R.tr Winv) (R.mul (R.tr W) rho) W,
              R.mul_assoc (R.mul (R.tr Winv) (R.mul (R.tr W) rho)) W Winv]
    _ = R.mul (R.mul (R.mul (R.tr Winv) (R.tr W)) rho) (R.mul W Winv) := by
          rw [← R.mul_assoc (R.tr Winv) (R.tr W) rho]
    _ = R.mul (R.mul R.one rho) R.one := by rw [hWinvT, hWR]
    _ = rho := by rw [R.one_mul, R.mul_one]

end Ops

end TransposedRing

end MurrayFrobenius
