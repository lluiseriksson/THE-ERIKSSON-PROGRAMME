/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-3BEYQCJMKF84VTKZ/
  Paper: Exact Thermal Bounds on Krylov Operator Complexity and Lanczos Growth across Petz-Monotone Inner Products: Non-Asymptotic Inequalities, a -1/2 Subleading Deficit, Three-Regime Classification, and Lacunary Breakdown
  Source: papers/2026/12/3B/ARR-2026-3BEYQCJMKF84VTKZ/src/lean/ThermalKrylov/Core.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  ThermalKrylov.Core — Pure-Init Lean 4.36.0 Formalization
  Author: Lluis Eriksson
  Axioms: strictly {propext, Quot.sound} (zero sorry, zero native_decide, zero Classical.choice).
-/

namespace ThermalKrylov

/-! ### Exact Rational Arithmetic (pure Init) -/

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0 := by omega
deriving DecidableEq

namespace Q

def norm (n : Int) (d : Nat) (hd : d > 0) : Q :=
  let g := Nat.gcd n.natAbs d
  if hg : g > 0 then
    { num := n / (g : Int)
      den := d / g
      den_pos := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg }
  else
    { num := n, den := d, den_pos := hd }

def ofInt (n : Int) : Q := { num := n, den := 1, den_pos := by decide }

def mkQ (n : Int) (d : Nat) (hd : d > 0 := by omega) : Q := norm n d hd

def add (a b : Q) : Q :=
  norm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)

def neg (a : Q) : Q := { num := -a.num, den := a.den, den_pos := a.den_pos }

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  norm (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def inv (a : Q) : Q :=
  if _ : a.num > 0 then
    norm (a.den : Int) a.num.natAbs (by omega)
  else if _ : a.num < 0 then
    norm (-(a.den : Int)) a.num.natAbs (by omega)
  else
    ofInt 0

def div (a b : Q) : Q := mul a (inv b)

def isZero (a : Q) : Bool := decide (a.num ≤ 0) && decide (0 ≤ a.num)
def isPos (a : Q) : Bool := a.num > 0
def geQ (a b : Q) : Bool := a.num * (b.den : Int) >= b.num * (a.den : Int)
def eqQ (a b : Q) : Bool := geQ a b && geQ b a

def powQ (a : Q) : Nat → Q
  | 0 => ofInt 1
  | n + 1 => mul a (powQ a n)

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Neg Q := ⟨neg⟩

end Q

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases Int.le_total 0 z with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -z := by omega
    have hprod := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hprod
    exact hprod

/-! ### Part 1: Petz-Monotone Thermal Envelope Algebraic Theorems (Theorems 1.1 & 1.3) -/

/-- Theorem 1: Cleared algebraic identity underlying the alpha-Wightman envelope
    (1 + t)/(t^alpha + t^{1-alpha}) >= (t^{-alpha} + t^alpha)/2.
    Setting x = t^alpha, y = t^{1-alpha} (so xy = t) with cleared denominator d > 0:
    2 x (d^2 + x y) - (x + y)(d^2 + x^2) = (x - y)(d^2 - x^2). -/
theorem alpha_wightman_envelope_identity (x y d : Int) :
    2 * x * (d * d + x * y) - (x + y) * (d * d + x * x) =
    (x - y) * (d * d - x * x) := by
  have h1 : 2 * x * (d * d + x * y) = 2 * (d * (d * x)) + 2 * (x * (x * y)) := by
    rw [Int.mul_add, Int.mul_assoc 2, Int.mul_assoc 2]
    have ha : x * (d * d) = d * (d * x) := by simp [Int.mul_left_comm, Int.mul_comm]
    have hb : x * (x * y) = x * (x * y) := rfl
    rw [ha]
  have h2 : (x + y) * (d * d + x * x) =
      d * (d * x) + x * (x * x) + (d * (d * y) + x * (x * y)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have ha : x * (d * d) = d * (d * x) := by simp [Int.mul_left_comm, Int.mul_comm]
    have hb : y * (d * d) = d * (d * y) := by simp [Int.mul_left_comm, Int.mul_comm]
    have hc : y * (x * x) = x * (x * y) := by simp [Int.mul_left_comm, Int.mul_comm]
    rw [ha, hb, hc]
  have h3 : (x - y) * (d * d - x * x) =
      d * (d * x) - x * (x * x) - (d * (d * y) - x * (x * y)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : x * (d * d) = d * (d * x) := by simp [Int.mul_left_comm, Int.mul_comm]
    have hb : y * (d * d) = d * (d * y) := by simp [Int.mul_left_comm, Int.mul_comm]
    have hc : y * (x * x) = x * (x * y) := by simp [Int.mul_left_comm, Int.mul_comm]
    rw [ha, hb, hc]
  omega

/-- Theorem 2: Non-negativity of the cleared alpha-Wightman margin for 0 <= y <= x <= d. -/
theorem alpha_wightman_envelope_nonneg (x y d : Int)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hxd : x ≤ d) :
    0 ≤ 2 * x * (d * d + x * y) - (x + y) * (d * d + x * x) := by
  rw [alpha_wightman_envelope_identity]
  have h1 : 0 ≤ x - y := by omega
  have h2 : 0 ≤ d - x := by omega
  have h3 : 0 ≤ d + x := by omega
  have h4 : d * d - x * x = (d - x) * (d + x) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm d x]; omega
  rw [h4]
  exact Int.mul_nonneg h1 (Int.mul_nonneg h2 h3)

/-- Theorem 3: Cleared identity for the Harmonic-Wightman Petz branch
    f_s(t) = 2 / (t^{-s} + t^{s-1}), s in [1/2, 1]. -/
theorem harmonic_wightman_envelope_identity (u v d : Int) :
    (d * d + u * v) * (u + v) = u * (d * d + v * v) + v * (d * d + u * u) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  have h1 : d * d * u = u * (d * d) := Int.mul_comm (d * d) u
  have h2 : d * d * v = v * (d * d) := Int.mul_comm (d * d) v
  have h3 : u * v * u = v * (u * u) := by rw [Int.mul_comm u v, Int.mul_assoc]
  have h4 : u * v * v = u * (v * v) := Int.mul_assoc u v v
  omega

/-- Theorem 4: Strict lower bound for the Harmonic-Wightman envelope:
    since (d - v)^2 >= 0 implies d^2 + v^2 >= 2 d v, the (1-s)-cosh term contributes >= 1/2. -/
theorem harmonic_wightman_envelope_lower (u v d : Int) (hu : 0 ≤ u) :
    u * (2 * (d * v)) + v * (d * d + u * u) ≤ (d * d + u * v) * (u + v) := by
  rw [harmonic_wightman_envelope_identity]
  have hsq : 0 ≤ (d - v) * (d - v) := int_sq_nonneg (d - v)
  have hexp : (d - v) * (d - v) = d * d - 2 * (d * v) + v * v := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v d]; omega
  have hdv : 2 * (d * v) ≤ d * d + v * v := by omega
  have hmul : u * (2 * (d * v)) ≤ u * (d * d + v * v) := by
    have hdiff : 0 ≤ (d * d + v * v) - 2 * (d * v) := by omega
    have hprod := Int.mul_nonneg hu hdiff
    rw [Int.mul_sub] at hprod
    omega
  omega

/-- Theorem 5: Universal Petz sandwich f_harm(t) <= f_std(t): 4(ab) <= (a + b)^2. -/
theorem petz_harmonic_le_standard (a b : Int) :
    4 * (a * b) ≤ (a + b) * (a + b) := by
  have hsq : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have h1 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
  have h2 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
  omega

/-- Theorem 6: Exact Harmonic Petz envelope decomposition (a + b)^2 = 2(ab) + (a^2 + b^2),
    yielding (1 + t)/(2 f_harm(t)) = (1/2) + (1/2) cosh(log(1/t)). -/
theorem petz_harmonic_envelope_exact (a b : Int) :
    (a + b) * (a + b) = 2 * (a * b) + (a * a + b * b) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega

/-- Theorem 7: Exact Wightman envelope inequality 2(sd) <= d^2 + s^2 (yielding R_W >= 1). -/
theorem petz_wightman_ge_one (s d : Int) :
    2 * (s * d) ≤ d * d + s * s := by
  have hsq : 0 ≤ (d - s) * (d - s) := int_sq_nonneg (d - s)
  have h1 : (d - s) * (d - s) = d * d - 2 * (s * d) + s * s := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm d s]; omega
  omega

/-! ### Part 2: Krylov Layer-Cake, Midpoint Optimization & Ehrenfest Identities (Theorem 1.1) -/

/-- Helper finite sum: sum_{i=0}^{n-1} f(i). -/
def sumFin (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumFin f n + f n

private theorem sumFin_add (f g : Nat → Int) (n : Nat) :
    sumFin (fun i => f i + g i) n = sumFin f n + sumFin g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih]
    omega

private theorem sumFin_const (c : Int) (n : Nat) :
    sumFin (fun _ => c) n = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

/-- Tail sum: sum_{n = lo}^{hi - 1} f(n). -/
def sumRange (f : Nat → Int) (lo hi : Nat) : Int :=
  sumFin (fun i => f (lo + i)) (hi - lo)

private theorem sumRange_succ_hi (f : Nat → Int) (lo hi : Nat) (hle : lo ≤ hi) :
    sumRange f lo (hi + 1) = sumRange f lo hi + f hi := by
  unfold sumRange
  have h1 : hi + 1 - lo = (hi - lo) + 1 := by omega
  rw [h1, sumFin]
  have h2 : lo + (hi - lo) = hi := by omega
  rw [h2]

/-- Theorem 8: Exact Krylov layer-cake summation identity over ALL finite truncations M:
    sum_{N=0}^{M-1} sum_{n=N+1}^{M} a(n) = sum_{n=1}^{M} n * a(n). -/
theorem layer_cake_sum_identity (a : Nat → Int) (M : Nat) :
    sumFin (fun N => sumRange a (N + 1) (M + 1)) M =
    sumFin (fun k => ((k + 1 : Nat) : Int) * a (k + 1)) M := by
  induction M with
  | zero => rfl
  | succ m ih =>
    rw [sumFin]
    have hlast : sumRange a (m + 1) (m + 2) = a (m + 1) := by
      unfold sumRange
      have : m + 2 - (m + 1) = 1 := by omega
      rw [this]; simp [sumFin]
    rw [hlast]
    have hstep : sumFin (fun N => sumRange a (N + 1) (m + 2)) m =
                 sumFin (fun N => sumRange a (N + 1) (m + 1) + a (m + 1)) m := by
      clear ih hlast
      suffices ∀ k, k ≤ m →
          sumFin (fun N => sumRange a (N + 1) (m + 2)) k =
          sumFin (fun N => sumRange a (N + 1) (m + 1) + a (m + 1)) k from this m (Nat.le_refl m)
      intro k hk
      induction k with
      | zero => rfl
      | succ j ihj =>
        simp only [sumFin]
        rw [ihj (by omega)]
        rw [sumRange_succ_hi a (j + 1) (m + 1) (by omega)]
    rw [hstep, sumFin_add, ih, sumFin_const]
    rw [sumFin]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Theorem 9: Exact p=2 higher Krylov moment layer-cake identity over ALL M:
    sum_{N=0}^{M-1} (2 N + 1) * sum_{n=N+1}^{M} a(n) = sum_{n=1}^{M} n^2 * a(n). -/
theorem higher_moment_p2_layer_cake (a : Nat → Int) (M : Nat) :
    sumFin (fun N => ((2 * N + 1 : Nat) : Int) * sumRange a (N + 1) (M + 1)) M =
    sumFin (fun k => ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) * a (k + 1)) M := by
  have hodd : ∀ m : Nat, sumFin (fun N => ((2 * N + 1 : Nat) : Int)) m = (m : Int) * (m : Int) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ihk =>
      simp only [sumFin, ihk]
      have hc1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      have hc2 : ((2 * k + 1 : Nat) : Int) = 2 * (k : Int) + 1 := by omega
      rw [hc1, hc2, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
  induction M with
  | zero => rfl
  | succ m ih =>
    rw [sumFin]
    have hlast : sumRange a (m + 1) (m + 2) = a (m + 1) := by
      unfold sumRange
      have : m + 2 - (m + 1) = 1 := by omega
      rw [this]; simp [sumFin]
    rw [hlast]
    have hstep : sumFin (fun N => ((2 * N + 1 : Nat) : Int) * sumRange a (N + 1) (m + 2)) m =
                 sumFin (fun N => ((2 * N + 1 : Nat) : Int) * sumRange a (N + 1) (m + 1) +
                                  ((2 * N + 1 : Nat) : Int) * a (m + 1)) m := by
      clear ih hlast
      suffices ∀ k, k ≤ m →
          sumFin (fun N => ((2 * N + 1 : Nat) : Int) * sumRange a (N + 1) (m + 2)) k =
          sumFin (fun N => ((2 * N + 1 : Nat) : Int) * sumRange a (N + 1) (m + 1) +
                           ((2 * N + 1 : Nat) : Int) * a (m + 1)) k from this m (Nat.le_refl m)
      intro k hk
      induction k with
      | zero => rfl
      | succ j ihj =>
        simp only [sumFin]
        rw [ihj (by omega), sumRange_succ_hi a (j + 1) (m + 1) (by omega), Int.mul_add]
    have hmul_out : ∀ k : Nat, sumFin (fun N => ((2 * N + 1 : Nat) : Int) * a (m + 1)) k =
                               sumFin (fun N => ((2 * N + 1 : Nat) : Int)) k * a (m + 1) := by
      intro k
      induction k with
      | zero => simp only [sumFin, Int.zero_mul]
      | succ j ihj => simp only [sumFin, ihj, Int.add_mul]
    rw [hstep, sumFin_add, ih, hmul_out, hodd]
    rw [sumFin]
    have hc1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    have hc2 : ((2 * m + 1 : Nat) : Int) = 2 * (m : Int) + 1 := by omega
    rw [hc1, hc2]
    have hexp : ((m : Int) + 1) * ((m : Int) + 1) = (m : Int) * (m : Int) + (2 * (m : Int) + 1) := by
      rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    simp only [hexp, Int.add_mul, Int.one_mul]
    omega

/-- Theorem 10: Exact cleared algebraic identity for Theorem 1.1 midpoint r^2 = (1 + q)/2. -/
theorem midpoint_factor_identity (a b : Int) :
    (b - a) * (2 * a * (b + a)) * (b - a) =
    (2 * (b + a) * a) * ((b - a) * (b - a)) := by
  have h1 : (b - a) * (2 * a * (b + a)) = (2 * (b + a) * a) * (b - a) := by
    have : 2 * a * (b + a) = 2 * (b + a) * a := by
      rw [Int.mul_assoc, Int.mul_comm a (b + a), ← Int.mul_assoc]
    rw [this, Int.mul_comm]
  rw [h1, Int.mul_assoc]

/-- Theorem 11: Exact Loewner minimal derivative characterization across F_Petz:
    (d + lam)^2 >= 4 d lam with equality iff lam = d (so f'(0^+) = int (1+lam)^2/(2 lam) dsigma >= 2,
    attained uniquely by sigma = delta_1, i.e., f_harm(t) = 2t/(1+t)). -/
theorem petz_loewner_minimal_deriv (lam d : Int) :
    4 * (d * lam) ≤ (d + lam) * (d + lam) ∧
    ((d + lam) * (d + lam) = 4 * (d * lam) ↔ lam = d) := by
  have hdiff : (d + lam) * (d + lam) - 4 * (d * lam) = (lam - d) * (lam - d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_comm lam d]; omega
  constructor
  · have hsq := int_sq_nonneg (lam - d)
    omega
  · constructor
    · intro heq
      have hsq0 : (lam - d) * (lam - d) = 0 := by omega
      cases Int.mul_eq_zero.mp hsq0 with
      | inl h => omega
      | inr h => omega
    · intro hld
      rw [hld]
      have h1 : (d + d) * (d + d) = 4 * (d * d) := by
        rw [Int.add_mul, Int.mul_add]; omega
      exact h1

/-- Theorem 12 (new): Exact Hiai-Kosaki p=-1/2 power-difference envelope identity:
    for f_{-1/2}(t) = 3t/(t + sqrt(t) + 1) with sqrt(t) = s/d > 0,
    (d^2 + s^2)(s^2 + s d + d^2) - (s^4 + d^4) = s d (s + d)^2 >= 0,
    proving gamma = 1 with c_f = 1/3 (non-uniqueness of gamma = 1 in F_Petz). -/
theorem hiai_kosaki_gamma1_envelope (s d : Int) (hs : 0 ≤ s) (hd : 0 ≤ d) :
    (d * d + s * s) * (s * s + s * d + d * d) - (s * s * (s * s) + d * d * (d * d)) =
    s * d * ((s + d) * (s + d)) ∧
    0 ≤ (d * d + s * s) * (s * s + s * d + d * d) - (s * s * (s * s) + d * d * (d * d)) := by
  have hid : (d * d + s * s) * (s * s + s * d + d * d) - (s * s * (s * s) + d * d * (d * d)) =
             s * d * ((s + d) * (s + d)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have h1 : d * d * (s * s) = s * s * (d * d) := Int.mul_comm (d * d) (s * s)
    have h2 : d * d * (s * d) = s * d * (d * d) := Int.mul_comm (d * d) (s * d)
    have h3 : s * s * (s * d) = s * d * (s * s) := Int.mul_comm (s * s) (s * d)
    have h4 : s * d * ((s + d) * (s + d)) = s * d * (s * s) + 2 * (s * s * (d * d)) + s * d * (d * d) := by
      have hsq : (s + d) * (s + d) = s * s + 2 * (s * d) + d * d := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm d s]; omega
      rw [hsq, Int.mul_add, Int.mul_add]
      have hmid : s * d * (2 * (s * d)) = 2 * (s * s * (d * d)) := by
        rw [Int.mul_comm (s * d) (2 * (s * d)), Int.mul_assoc 2, Int.mul_assoc s d, Int.mul_left_comm d s d, ← Int.mul_assoc s s]
      rw [hmid]
    omega
  refine ⟨hid, ?_⟩
  rw [hid]
  exact Int.mul_nonneg (Int.mul_nonneg hs hd) (int_sq_nonneg (s + d))

/-- Theorem 13 (new): Higher-moment binomial domination (N+1)^p - N^p <= p! C(N+p-1, p-1)
    proved for all N : Nat at p = 2 and p = 3. -/
theorem higher_moment_binomial_dom (N : Nat) :
    ((N + 1) * (N + 1) - N * N ≤ 2 * (N + 1)) ∧
    ((N + 1) * (N + 1) * (N + 1) - N * N * N ≤ 3 * (N + 1) * (N + 2)) := by
  constructor
  · have h : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega
  · have h1 : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have h2 : (N + 1) * (N + 1) * (N + 1) = N * N * N + 3 * (N * N) + 3 * N + 1 := by
      rw [h1, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      have ha : 2 * N * N = 2 * (N * N) := Nat.mul_assoc 2 N N
      omega
    have h3 : 3 * (N + 1) * (N + 2) = 3 * (N * N) + 9 * N + 6 := by
      rw [Nat.mul_add (3 * (N + 1)), Nat.mul_add 3 N 1, Nat.add_mul, Nat.add_mul, Nat.mul_one]
      have ha : 3 * N * N = 3 * (N * N) := Nat.mul_assoc 3 N N
      omega
    omega

/-! ### Part 3: Triangular Weights, Meixner-Pollaczek & Hankel Certificates (Theorem 1.2) -/

/-- Theorem 14: Exact inductive sum of triangular Lanczos weights:
    sum_{k=1}^{n} 2 (n + 1 - k) = n (n + 1) for all n : Nat. -/
theorem triangular_weight_sum (n : Nat) :
    sumFin (fun j => ((2 * (n - j) : Nat) : Int)) n = (n : Int) * ((n + 1 : Nat) : Int) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumFin]
    have hlast : m + 1 - m = 1 := by omega
    rw [hlast]
    have hstep : sumFin (fun j => ((2 * (m + 1 - j) : Nat) : Int)) m =
                 sumFin (fun j => ((2 * (m - j) : Nat) : Int) + 2) m := by
      clear ih hlast
      suffices ∀ k, k ≤ m →
          sumFin (fun j => ((2 * (m + 1 - j) : Nat) : Int)) k =
          sumFin (fun j => ((2 * (m - j) : Nat) : Int) + 2) k from this m (Nat.le_refl m)
      intro k hk
      induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [sumFin]
        rw [ihr (by omega)]
        have hsub : m + 1 - r = (m - r) + 1 := by omega
        rw [hsub]; omega
    rw [hstep, sumFin_add, ih, sumFin_const]
    have hc1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    have hc2 : ((m + 2 : Nat) : Int) = (m : Int) + 2 := by omega
    rw [hc1, hc2]
    have hexp1 : (m : Int) * ((m : Int) + 1) = (m : Int) * (m : Int) + (m : Int) := by
      rw [Int.mul_add, Int.mul_one]
    have hexp2 : ((m : Int) + 1) * ((m : Int) + 2) = (m : Int) * (m : Int) + 3 * (m : Int) + 2 := by
      rw [Int.add_mul, Int.mul_add, Int.one_mul]; omega
    omega

/-! Exact polynomial and determinant evaluators for kernel `decide` certificates -/

def polyAdd (p q : List Q) : List Q :=
  match p, q with
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (c : Q) (p : List Q) : List Q :=
  p.map (fun x => c * x)

def polyMul (p q : List Q) : List Q :=
  match p with
  | [] => []
  | a :: rest => polyAdd (polyScale a q) (Q.ofInt 0 :: polyMul rest q)

def polyShiftX (p : List Q) : List Q :=
  Q.ofInt 0 :: p

def mpPoly : Nat → List Q
  | 0 => [Q.ofInt 1]
  | 1 => [Q.ofInt 0, Q.ofInt 1]
  | n + 2 =>
    let pn1 := mpPoly (n + 1)
    let pn := mpPoly n
    let invN2 := Q.mkQ 1 (n + 2) (by omega)
    let cPrev := Q.mkQ (-(n + 1 : Int)) (n + 2) (by omega)
    polyAdd (polyScale invN2 (polyShiftX pn1)) (polyScale cPrev pn)

/-- Exact Euler secant numbers E_0, E_2, ..., E_16. -/
def eulerSecant : Nat → Int
  | 0 => 1
  | 1 => 1
  | 2 => 5
  | 3 => 61
  | 4 => 1385
  | 5 => 50521
  | 6 => 2702765
  | 7 => 199360981
  | 8 => 19391512145
  | _ => 0

def mpInnerAux (p : List Q) (deg : Nat) : Q :=
  match p with
  | [] => Q.ofInt 0
  | c :: rest =>
    let term := if deg % 2 == 0 then c * Q.ofInt (eulerSecant (deg / 2)) else Q.ofInt 0
    term + mpInnerAux rest (deg + 1)

def mpInner (p q : List Q) : Q := mpInnerAux (polyMul p q) 0

def checkMPOrthonormality (nMax : Nat) : Bool :=
  (List.range (nMax + 1)).all fun i =>
    (List.range (nMax + 1)).all fun j =>
      let inner := mpInner (mpPoly i) (mpPoly j)
      let target := if i == j then Q.ofInt 1 else Q.ofInt 0
      Q.eqQ inner target

/-- Theorem 15: Kernel-verified exact orthonormality <P_i, P_j> = delta_{ij}
    of Meixner-Pollaczek polynomials P_0..P_7 against exact Euler secant moments E_0..E_14. -/
theorem mp_orthonormality_cert : checkMPOrthonormality 7 = true := by
  decide

/-- Gaussian exact rational determinant on square matrix (List (List Q)). -/
def gaussDetFuel : Nat → List (List Q) → Q
  | 0, _ => Q.ofInt 1
  | _, [] => Q.ofInt 1
  | _ + 1, [[x]] => x
  | fuel + 1, rows =>
    let rec findPivot (idx : Nat) : List (List Q) → Option (Nat × List Q)
      | [] => none
      | r :: rs =>
        match r with
        | c :: _ => if !Q.isZero c then some (idx, r) else findPivot (idx + 1) rs
        | [] => findPivot (idx + 1) rs
    match findPivot 0 rows with
    | none => Q.ofInt 0
    | some (pIdx, pRow) =>
      match pRow with
      | [] => Q.ofInt 0
      | piv :: pTail =>
        let sign : Q := if pIdx % 2 == 0 then Q.ofInt 1 else Q.ofInt (-1)
        let remRows := (rows.zipIdx).filterMap fun (r, i) =>
          if i == pIdx then none
          else
            match r with
            | [] => none
            | c :: rTail =>
              let factor := Q.div c piv
              some (List.zipWith (fun a b => a - factor * b) rTail pTail)
        sign * piv * gaussDetFuel fuel remRows

def hankelMatrixEuler (n : Nat) : List (List Q) :=
  (List.range (n + 1)).map fun i =>
    (List.range (n + 1)).map fun j =>
      if (i + j) % 2 == 0 then Q.ofInt (eulerSecant ((i + j) / 2)) else Q.ofInt 0

def natPow (base : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => base * natPow base e

def expectedMPHankelAux (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => expectedMPHankelAux n k (acc * natPow (k + 1) (2 * (n - k)))

def expectedMPHankel (n : Nat) : Int :=
  (expectedMPHankelAux n n 1 : Int)

def checkMPHankelAll (nMax : Nat) : Bool :=
  (List.range (nMax + 1)).all fun n =>
    Q.eqQ (gaussDetFuel (n + 2) (hankelMatrixEuler n)) (Q.ofInt (expectedMPHankel n))

/-- Theorem 16: Kernel-verified exact Hankel determinant identity
    det H_n(E) = prod_{k=1}^n k^{2(n+1-k)} for n = 0..6. -/
theorem mp_hankel_det_cert : checkMPHankelAll 6 = true := by
  decide

/-! ### Part 4: Continuous Hahn Exact Recurrence & Subleading -1/2 Deficit (Theorem 1.2(c)) -/

/-- Theorem 17: Exact factor reduction for equal-parameter Continuous Hahn (a = b):
    (2 n d + 4 a - 2 d)^2 = 4 (n d + 2 a - d)^2. -/
theorem continuous_hahn_equal_param_reduce (n a d : Int) :
    (2 * (n * d) + 4 * a - 2 * d) * (2 * (n * d) + 4 * a - 2 * d) =
    4 * ((n * d + 2 * a - d) * (n * d + 2 * a - d)) := by
  have h : 2 * (n * d) + 4 * a - 2 * d = 2 * (n * d + 2 * a - d) := by omega
  rw [h]
  generalize n * d + 2 * a - d = t
  have h2 : (2 * t) * (2 * t) = (2 * 2) * (t * t) := by
    rw [Int.mul_assoc 2 t (2 * t), Int.mul_left_comm t 2 t, ← Int.mul_assoc 2 2]
  rw [h2]; rfl

/-- Theorem 18: Exact n=1 cancellation of (4a - d) in Continuous Hahn b_1^2 = 16 a^2 / (4a + 1). -/
theorem continuous_hahn_n1_cancel (a d : Int) :
    4 * d * ((2 * a) * (2 * a)) * (4 * a - d) =
    (4 * a - d) * (16 * (d * (a * a))) := by
  have h1 : (2 * a) * (2 * a) = 4 * (a * a) := by
    rw [Int.mul_assoc 2 a (2 * a), Int.mul_left_comm a 2 a, ← Int.mul_assoc 2 2]; rfl
  rw [h1]
  have h2 : 4 * d * (4 * (a * a)) = 16 * (d * (a * a)) := by
    rw [Int.mul_assoc 4 d (4 * (a * a)), Int.mul_left_comm d 4 (a * a), ← Int.mul_assoc 4 4]; rfl
  rw [h2, Int.mul_comm]

/-- Theorem 19: Exact polynomial identity for Continuous Hahn subleading shift delta_0 = 2a - 1:
    4 (n d) (n d + 4 a - 2 d) - (2 (n d) + 4 a - 3 d)(2 (n d) + 4 a - d)
    = - (4 a - 3 d)(4 a - d).
    In particular, the n^4 and n^3 terms of (b_n^2 - (n + 2a - 1)^2) cancel identically. -/
theorem continuous_hahn_subleading_exact (n a d : Int) :
    4 * (n * d) * (n * d + 4 * a - 2 * d) -
    (2 * (n * d) + 4 * a - 3 * d) * (2 * (n * d) + 4 * a - d) =
    - ((4 * a - 3 * d) * (4 * a - d)) := by
  generalize n * d = x
  generalize 4 * a = y
  have h1 : 4 * x * (x + y - 2 * d) = 4 * (x * x) + 4 * (x * y) - 8 * (x * d) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_assoc 4 x x, Int.mul_assoc 4 x y]
    have hc : 4 * x * (2 * d) = 8 * (x * d) := by
      rw [Int.mul_assoc 4 x (2 * d), Int.mul_left_comm x 2 d, ← Int.mul_assoc 4 2]; rfl
    rw [hc]
  have h2 : (2 * x + y - 3 * d) * (2 * x + y - d) =
            (2 * x + y) * (2 * x + y) - 4 * ((2 * x + y) * d) + 3 * (d * d) := by
    generalize 2 * x + y = s
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : 3 * d * s = 3 * (s * d) := by rw [Int.mul_assoc, Int.mul_comm d s]
    have hb : 3 * d * d = 3 * (d * d) := Int.mul_assoc 3 d d
    omega
  have h3 : (2 * x + y) * (2 * x + y) = 4 * (x * x) + 4 * (x * y) + y * y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have ha : 2 * x * (2 * x) = 4 * (x * x) := by
      rw [Int.mul_assoc 2 x (2 * x), Int.mul_left_comm x 2 x, ← Int.mul_assoc 2 2]; rfl
    have hb : 2 * x * y = 2 * (x * y) := Int.mul_assoc 2 x y
    have hc : y * (2 * x) = 2 * (x * y) := by rw [Int.mul_comm y (2 * x), Int.mul_assoc]
    omega
  have h4 : 4 * ((2 * x + y) * d) = 8 * (x * d) + 4 * (y * d) := by
    rw [Int.add_mul, Int.mul_add]
    have ha : 4 * (2 * x * d) = 8 * (x * d) := by
      rw [Int.mul_assoc 2 x d, ← Int.mul_assoc 4 2]; rfl
    rw [ha]
  have h5 : (y - 3 * d) * (y - d) = y * y - 4 * (y * d) + 3 * (d * d) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : 3 * d * y = 3 * (y * d) := by rw [Int.mul_assoc, Int.mul_comm d y]
    have hb : 3 * d * d = 3 * (d * d) := Int.mul_assoc 3 d d
    omega
  omega

/-! ### Part 5: Cauchy-Schwarz, Lacunary Cancellation & Rational Witness (Theorem 1.4) -/

private theorem int_sub_expand_sq (x y : Int) :
    (x - y) * (x - y) + 2 * (x * y) = x * x + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
  have h2 : 2 * (x * y) = x * y + x * y := by
    have : (2 : Int) = 1 + 1 := rfl
    rw [this, Int.add_mul, Int.one_mul]
  rw [h2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  generalize x * y = p
  calc x * x + -p + (-p + y * y) + (p + p) = x * x + y * y + ((p + -p) + (p + -p)) := by simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
    _ = x * x + y * y := by rw [Int.add_right_neg, Int.add_zero, Int.add_zero]

private theorem quad_sum_expand (u v : Nat → Int) (a b : Int) (k : Nat) :
    sumFin (fun i => (u i * b - v i * a) * (u i * b - v i * a)) k +
    2 * (sumFin (fun i => u i * v i) k * (a * b)) =
    sumFin (fun i => u i * u i) k * (b * b) +
    sumFin (fun i => v i * v i) k * (a * a) := by
  induction k with
  | zero => simp only [sumFin, Int.zero_mul, Int.mul_zero, Int.add_zero]
  | succ r ihr =>
    simp only [sumFin]
    have h1 : (u r * b) * (u r * b) = (u r * u r) * (b * b) := by
      rw [Int.mul_assoc, Int.mul_left_comm b (u r) b, ← Int.mul_assoc]
    have h2 : (v r * a) * (v r * a) = (v r * v r) * (a * a) := by
      rw [Int.mul_assoc, Int.mul_left_comm a (v r) a, ← Int.mul_assoc]
    have h3 : (u r * b) * (v r * a) = (u r * v r) * (a * b) := by
      rw [Int.mul_assoc, Int.mul_left_comm b (v r) a, Int.mul_comm b a, ← Int.mul_assoc]
    have hterm := int_sub_expand_sq (u r * b) (v r * a)
    rw [h1, h2, h3] at hterm
    rw [Int.add_mul (sumFin (fun i => u i * v i) r), Int.mul_add 2,
        Int.add_mul (sumFin (fun i => u i * u i) r),
        Int.add_mul (sumFin (fun i => v i * v i) r)]
    calc (sumFin (fun i => (u i * b - v i * a) * (u i * b - v i * a)) r +
          (u r * b - v r * a) * (u r * b - v r * a)) +
         (2 * (sumFin (fun i => u i * v i) r * (a * b)) + 2 * ((u r * v r) * (a * b)))
      _ = (sumFin (fun i => (u i * b - v i * a) * (u i * b - v i * a)) r +
           2 * (sumFin (fun i => u i * v i) r * (a * b))) +
          ((u r * b - v r * a) * (u r * b - v r * a) + 2 * ((u r * v r) * (a * b))) := by
            simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
      _ = (sumFin (fun i => u i * u i) r * (b * b) +
           sumFin (fun i => v i * v i) r * (a * a)) +
          ((u r * u r) * (b * b) + (v r * v r) * (a * a)) := by
            rw [ihr, hterm]
      _ = (sumFin (fun i => u i * u i) r * (b * b) + (u r * u r) * (b * b)) +
          (sumFin (fun i => v i * v i) r * (a * a) + (v r * v r) * (a * a)) := by
            simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]

private theorem sumFin_sq_nonneg (f : Nat → Int) (k : Nat) :
    0 ≤ sumFin (fun i => f i * f i) k := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ r ihr =>
    simp only [sumFin]
    exact Int.add_nonneg ihr (int_sq_nonneg (f r))

/-- Theorem 20: Exact inductive Cauchy-Schwarz inequality over Int for all m : Nat:
    (sum_{i<m} u_i v_i)^2 <= (sum_{i<m} u_i^2) * (sum_{i<m} v_i^2). -/
theorem cauchy_schwarz_finite_sum (u v : Nat → Int) (m : Nat) :
    let S := sumFin (fun i => u i * v i) m
    let U := sumFin (fun i => u i * u i) m
    let V := sumFin (fun i => v i * v i) m
    S * S ≤ U * V := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    dsimp only at ih ⊢
    simp only [sumFin]
    have hquad : 2 * (sumFin (fun i => u i * v i) k * (u k * v k)) ≤
                     sumFin (fun i => u i * u i) k * (v k * v k) +
                     sumFin (fun i => v i * v i) k * (u k * u k) := by
      rw [← quad_sum_expand u v (u k) (v k) k]
      have hnn := sumFin_sq_nonneg (fun i => u i * v k - v i * u k) k
      have h0 := Int.add_le_add_right hnn (2 * (sumFin (fun i => u i * v i) k * (u k * v k)))
      rw [Int.zero_add] at h0
      exact h0
    generalize sumFin (fun i => u i * v i) k = S at ih hquad ⊢
    generalize sumFin (fun i => u i * u i) k = U at ih hquad ⊢
    generalize sumFin (fun i => v i * v i) k = V at ih hquad ⊢
    generalize u k = a at hquad ⊢
    generalize v k = b at hquad ⊢
    have hexp1 : (S + a * b) * (S + a * b) = S * S + 2 * (S * (a * b)) + (a * a) * (b * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : (a * b) * (a * b) = (a * a) * (b * b) := by
        rw [Int.mul_assoc, Int.mul_left_comm b a b, ← Int.mul_assoc]
      have h2 : a * b * S = S * (a * b) := Int.mul_comm _ _
      rw [h1, h2]
      have h2s : S * (a * b) + S * (a * b) = 2 * (S * (a * b)) := by
        have : (2 : Int) = 1 + 1 := rfl
        rw [this, Int.add_mul, Int.one_mul]
      rw [← Int.add_assoc, Int.add_assoc (S * S), h2s]
    have hexp2 : (U + a * a) * (V + b * b) =
                 U * V + U * (b * b) + V * (a * a) + (a * a) * (b * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (a * a) V, ← Int.add_assoc]
    rw [hexp1, hexp2]
    have hq2 : 2 * (S * (a * b)) ≤ U * (b * b) + V * (a * a) := hquad
    have hstep1 : S * S + 2 * (S * (a * b)) ≤ U * V + (U * (b * b) + V * (a * a)) :=
      Int.add_le_add ih hq2
    have hstep2 : S * S + 2 * (S * (a * b)) + (a * a) * (b * b) ≤
                  U * V + (U * (b * b) + V * (a * a)) + (a * a) * (b * b) :=
      Int.add_le_add_right hstep1 ((a * a) * (b * b))
    rw [← Int.add_assoc (U * V)] at hstep2
    exact hstep2

/-- Theorem 21: Exact cancellation of the strictly positive factor w_m * om^2 * P_m
    yielding the cancelled ratio inequality U * om^2 <= (d1 * e1) * L directly. -/
theorem lacunary_ratio_cancellation (L U w om2 P d1 e1 : Int)
    (hL : w * (om2 * om2) * P ≤ d1 * L)
    (hU : U ≤ e1 * (w * om2 * P))
    (he1 : 0 ≤ e1) (hP : 0 < w * om2 * P) (hom2 : 0 ≤ om2) :
    U * om2 ≤ (d1 * e1) * L := by
  have hre : w * (om2 * om2) * P = (w * om2 * P) * om2 := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have hP0 : 0 ≤ w * om2 * P := by omega
  have h1 : U * (w * (om2 * om2) * P) ≤ (e1 * (w * om2 * P)) * (w * (om2 * om2) * P) := by
    have hnon : 0 ≤ w * (om2 * om2) * P := by
      rw [hre]; exact Int.mul_nonneg hP0 hom2
    have hdiff : 0 ≤ e1 * (w * om2 * P) - U := by omega
    have hprod := Int.mul_nonneg hdiff hnon
    rw [Int.sub_mul] at hprod; omega
  have h2 : (e1 * (w * om2 * P)) * (w * (om2 * om2) * P) ≤ (e1 * (w * om2 * P)) * (d1 * L) := by
    have hnon : 0 ≤ e1 * (w * om2 * P) := Int.mul_nonneg he1 hP0
    have hdiff : 0 ≤ d1 * L - w * (om2 * om2) * P := by omega
    have hprod := Int.mul_nonneg hnon hdiff
    rw [Int.mul_sub] at hprod; omega
  have hchain : (U * om2) * (w * om2 * P) ≤ ((d1 * e1) * L) * (w * om2 * P) := by
    have hl : U * (w * (om2 * om2) * P) = (U * om2) * (w * om2 * P) := by
      rw [hre]; simp only [Int.mul_left_comm, Int.mul_comm]
    have hr : (e1 * (w * om2 * P)) * (d1 * L) = ((d1 * e1) * L) * (w * om2 * P) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    omega
  exact Int.le_of_mul_le_mul_right hchain hP

/-- Theorem 22: Kernel-verified exact rational certificate for the 3-level lacunary witness
    (omega = [4, 16, 64], w = [10^-3, 10^-11, 10^-27]):
    verifies det H_n > 0 for n = 0..6 and b_{2m}^2 >= (99/100) omega_m^2 for m = 1, 2, 3. -/
def lacOmegas : List Q := [Q.ofInt 4, Q.ofInt 16, Q.ofInt 64]
def lacWeights : List Q :=
  [ Q.mkQ 1 (10^3) (by decide)
  , Q.mkQ 1 (10^11) (by decide)
  , Q.mkQ 1 (10^27) (by decide) ]

def lacMomentEven (k : Nat) : Q :=
  if k == 0 then Q.ofInt 1
  else
    (List.zipWith (fun w om => w * Q.powQ om (2 * k)) lacWeights lacOmegas).foldl
      (fun acc x => acc + x) (Q.ofInt 0)

def lacHankel (n : Nat) : List (List Q) :=
  (List.range (n + 1)).map fun i =>
    (List.range (n + 1)).map fun j =>
      if (i + j) % 2 == 0 then lacMomentEven ((i + j) / 2) else Q.ofInt 0

def lacW0 : Q :=
  Q.ofInt 1 - (lacWeights.foldl (fun acc w => acc + w) (Q.ofInt 0))

def prodQ (xs : List Q) : Q := xs.foldl (fun acc x => acc * x) (Q.ofInt 1)
def sumQ (xs : List Q) : Q := xs.foldl (fun acc x => acc + x) (Q.ofInt 0)

def checkLacunaryWitness : Bool :=
  let dets := (List.range 7).map fun n => gaussDetFuel (n + 2) (lacHankel n)
  let allPos := dets.all Q.isPos
  let piNorm (n : Nat) : Q :=
    if n == 0 then Q.ofInt 1
    else Q.div (dets.getD n (Q.ofInt 0)) (dets.getD (n - 1) (Q.ofInt 1))
  let thresh := Q.mkQ 99 100 (by decide)
  -- Check for m = 1, 2, 3:
  --   (a) monic odd upper bound ||pi_{2m-1}||^2 <= UB_{2m-1}
  --   (b) Lagrange-CS lower bound ||pi_{2m}||^2 >= LB_{2m}
  --   (c) ratio LB_{2m} / UB_{2m-1} >= (99/100) * omega_m^2
  --   (d) exact b_{2m}^2 >= LB_{2m} / UB_{2m-1}
  let levelsOk := ([1, 2, 3]).all fun m =>
    let omM := lacOmegas.getD (m - 1) (Q.ofInt 0)
    -- UB_{2m-1} = sum_{k = m-1}^{2} w_k * om_k^2 * prod_{j < m-1} (om_k^2 - om_j^2)^2
    let ubOdd := sumQ ((List.range 3).filterMap fun k =>
      if k < m - 1 then none
      else
        let wk := lacWeights.getD k (Q.ofInt 0)
        let omk := lacOmegas.getD k (Q.ofInt 0)
        let pSq := prodQ ((List.range (m - 1)).map fun j =>
          let omj := lacOmegas.getD j (Q.ofInt 0)
          let diff := omk * omk - omj * omj
          diff * diff)
        some (wk * omk * omk * pSq))
    -- LB_{2m} = (1 / (w0 * prod_{j < m} om_j^4) + sum_{k < m} 1 / (w_k * om_k^4 * prod_{j < m, j != k} (om_k^2 - om_j^2)^2))^{-1}
    let term0 := Q.inv (lacW0 * prodQ ((List.range m).map fun j =>
      let omj := lacOmegas.getD j (Q.ofInt 0)
      Q.powQ omj 4))
    let termsK := sumQ ((List.range m).map fun k =>
      let wk := lacWeights.getD k (Q.ofInt 0)
      let omk := lacOmegas.getD k (Q.ofInt 0)
      let pOther := prodQ ((List.range m).filterMap fun j =>
        if j == k then none
        else
          let omj := lacOmegas.getD j (Q.ofInt 0)
          let diff := omk * omk - omj * omj
          some (diff * diff))
      Q.inv (wk * Q.powQ omk 4 * pOther))
    let lbEven := Q.inv (term0 + termsK)
    let pOdd := piNorm (2 * m - 1)
    let pEven := piNorm (2 * m)
    let lbRatio := Q.div lbEven ubOdd
    let b2mSq := Q.div pEven pOdd
    Q.geQ ubOdd pOdd && Q.geQ pEven lbEven && Q.geQ b2mSq lbRatio && Q.geQ lbRatio (thresh * omM * omM)
  allPos && levelsOk

theorem lacunary_rational_witness_cert : checkLacunaryWitness = true := by
  decide

end ThermalKrylov
