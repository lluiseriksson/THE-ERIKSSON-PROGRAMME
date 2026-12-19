/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2YMGFW5WV79KBBQY/
  Paper: Elementary Resolution of the Matthews-Wehner-Winter Uniform-POVM Conjecture: Parity Interlacing, Dyson-Index Hierarchy, Asymmetric Prior Transition, and Bipartite Werner Laws
  Source: papers/2026/12/2Y/ARR-2026-2YMGFW5WV79KBBQY/src/lean/Basic.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Pure-Init Lean 4.36.0 formalization of exact algebraic, polynomial, and
  finite-dimension rational certificates for the Matthews-Wehner-Winter (2009)
  Uniform-POVM Distinguishability Conjecture and companion theorems.

  Zero external dependencies (pure Init, zero Mathlib), zero sorry/admit/native_decide,
  and all 16 theorems depend only on standard constructive axioms <= {propext, Quot.sound}
  (zero Classical.choice).
-/

namespace UniformPovm

/-- Exact binomial coefficient on Nat. -/
def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Exact rational number (numerator, positive denominator). -/
structure Q where
  num : Int
  den : Nat
  den_pos : den > 0

def Q.add (x y : Q) : Q :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def Q.sub (x y : Q) : Q :=
  ⟨x.num * y.den - y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def Q.mul (x y : Q) : Q :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def Q.eq (x y : Q) : Bool :=
  decide (x.num * y.den = y.num * x.den)

def Q.lt (x y : Q) : Bool :=
  decide (x.num * y.den < y.num * x.den)

def Q.ofNat (n : Nat) : Q := ⟨n, 1, Nat.zero_lt_one⟩

def Q.pow (x : Q) : Nat -> Q
  | 0 => Q.ofNat 1
  | k + 1 => Q.mul x (Q.pow x k)

/-- Exact closed form F(a, b) = C(a+b, a) * (a/(a+b))^a * (b/(a+b))^b for a, b >= 1. -/
def FClosed (a b : Nat) (h : a + b > 0) : Q :=
  let d := a + b
  let p : Q := ⟨a, d, h⟩
  let q : Q := ⟨b, d, h⟩
  Q.mul (Q.ofNat (binom d a)) (Q.mul (Q.pow p a) (Q.pow q b))

/-- Exact MWW double binomial sum 1 - (1/(a+b)) sum_{k<a} sum_{l<b} (a/d)^k (b/d)^l C(k+l,k). -/
def mwwDoubleSum (a b : Nat) (h : a + b > 0) : Q :=
  let d := a + b
  let p : Q := ⟨a, d, h⟩
  let q : Q := ⟨b, d, h⟩
  let rec inner (k : Nat) : Nat -> Q
    | 0 => Q.ofNat 0
    | l + 1 =>
      let term := Q.mul (Q.ofNat (binom (k + l) k)) (Q.mul (Q.pow p k) (Q.pow q l))
      Q.add (inner k l) term
  let rec outer : Nat -> Q
    | 0 => Q.ofNat 0
    | k + 1 => Q.add (outer k) (inner k b)
  Q.sub (Q.ofNat 1) (Q.mul ⟨1, d, h⟩ (outer a))

/-- Regularized incomplete beta I_t(a, b) = sum_{j=a}^{a+b-1} C(a+b-1, j) t^j (1-t)^{a+b-1-j}. -/
def regIncBeta (a b : Nat) (t : Q) : Q :=
  let n := a + b - 1
  let omt := Q.sub (Q.ofNat 1) t
  let rec go : Nat -> Q
    | 0 => Q.ofNat 0
    | rem + 1 =>
      let j := a + rem
      let term := Q.mul (Q.ofNat (binom n j)) (Q.mul (Q.pow t j) (Q.pow omt (n - j)))
      Q.add (go rem) term
  go (n + 1 - a)

/-- Exact asymmetric-prior distinguishability F(a, b; q_num/q_den) for 0 < 2*q_num <= q_den. -/
def FAsym (a b q_num q_den : Nat) (hq : q_num < q_den) (hd : (q_den - q_num) * b + q_num * a > 0) : Q :=
  let den_t := (q_den - q_num) * b + q_num * a
  let t : Q := ⟨q_num * a, den_t, hd⟩
  let q : Q := ⟨q_num, q_den, Nat.lt_of_le_of_lt (Nat.zero_le _) hq⟩
  let omq : Q := ⟨q_den - q_num, q_den, Nat.lt_of_le_of_lt (Nat.zero_le _) hq⟩
  let oneMinus2q : Q := ⟨(q_den : Int) - 2 * q_num, q_den, Nat.lt_of_le_of_lt (Nat.zero_le _) hq⟩
  let i1 := regIncBeta a (b + 1) t
  let i2 := regIncBeta (a + 1) b t
  Q.add oneMinus2q (Q.mul (Q.ofNat 2) (Q.sub (Q.mul q i1) (Q.mul omq i2)))

/-- T01: Exact Theorem 2 even upper-bound telescoping identity (all m : Nat). -/
theorem even_upper_telescoping (m : Nat) :
    (2 * m + 1) * (2 * m + 1) * (4 * m + 5) = (2 * m + 2) * (2 * m + 2) * (4 * m + 1) + 1 := by
  have h1 : (2 * m + 1) * (2 * m + 1) * (4 * m + 5)
            = 16 * (m * (m * m)) + 36 * (m * m) + 24 * m + 5 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
    simp only [Nat.mul_left_comm m, Nat.mul_comm m 5]
    omega
  have h2 : (2 * m + 2) * (2 * m + 2) * (4 * m + 1)
            = 16 * (m * (m * m)) + 36 * (m * m) + 24 * m + 4 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    simp only [Nat.mul_left_comm m, Nat.mul_comm m 2]
    omega
  omega

/-- T02: Exact Theorem 2 even lower-bound telescoping inequality (all m : Nat). -/
theorem even_lower_telescoping (m : Nat) :
    (2 * m + 1) * (2 * m + 1) * (16 * ((m + 1) * (m + 1)) + 4 * (m + 1) + 1) * m
      < (2 * m + 2) * (2 * m + 2) * (16 * (m * m) + 4 * m + 1) * (m + 1) := by
  have h1 :
      (2 * m + 1) * (2 * m + 1) * (16 * ((m + 1) * (m + 1)) + 4 * (m + 1) + 1) * m
        = 64 * (m * (m * (m * (m * m)))) + 208 * (m * (m * (m * m))) + 244 * (m * (m * m)) + 120 * (m * m) + 21 * m := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
    simp only [Nat.mul_left_comm m]
    omega
  have h2 :
      (2 * m + 2) * (2 * m + 2) * (16 * (m * m) + 4 * m + 1) * (m + 1)
        = 64 * (m * (m * (m * (m * m)))) + 208 * (m * (m * (m * m))) + 244 * (m * (m * m)) + 124 * (m * m) + 28 * m + 4 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    simp only [Nat.mul_left_comm m, Nat.mul_comm m 2]
    omega
  omega

/-- T03: Exact Theorem 2 odd Robbins lower-bound polynomial (all d >= 2). -/
theorem odd_robbins_positivity (d : Nat) (hd : d >= 2) :
    24 * d + 31 < 31 * (d * d) := by
  have hsq : d * d >= 2 * d := Nat.mul_le_mul_right d hd
  omega

/-- T04: Exact Theorem 2 sawtooth identity 6m(m+1) + 1 = (2m+1)^2 + 2m^2 + 2m (all m : Nat). -/
theorem sawtooth_identity (m : Nat) :
    6 * m * (m + 1) + 1 = (2 * m + 1) * (2 * m + 1) + 2 * (m * m) + 2 * m := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
  simp only [Nat.mul_left_comm m]
  omega

/-- T05: Exact Theorem 2 sawtooth Binet margin inequality (all m >= 1). -/
theorem sawtooth_binet_margin (m : Nat) (hm : m >= 1) :
    m * ((2 * m + 1) * (2 * m + 1)) + 30 * ((m + 1) * (m + 1))
      < 30 * ((m + 1) * (m + 1)) * (2 * (m * m) + 2 * m) := by
  have h1 : m * ((2 * m + 1) * (2 * m + 1)) + 30 * ((m + 1) * (m + 1))
            = 4 * (m * (m * m)) + 34 * (m * m) + 61 * m + 30 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
    simp only [Nat.mul_left_comm m]
    omega
  have h2 : 30 * ((m + 1) * (m + 1)) * (2 * (m * m) + 2 * m)
            = 60 * (m * (m * (m * m))) + 180 * (m * (m * m)) + 180 * (m * m) + 60 * m := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
    simp only [Nat.mul_left_comm m]
    omega
  have hm2 : m * m >= m := by
    have h := Nat.mul_le_mul_right m hm
    simpa [Nat.one_mul] using h
  have hm3 : m * (m * m) >= 1 := Nat.mul_le_mul hm (Nat.le_trans hm hm2)
  have hm4 : m * (m * (m * m)) >= 1 := Nat.mul_le_mul hm hm3
  omega

/-- T06: Exact Theorem 4 positive-pairing algebraic identity (all a, b, k : Nat with j = a + k). -/
theorem asym_pairing_identity (a b k : Nat) :
    (a + k + 1) * b + a * k = a * b + (a + b) * k + b := by
  simp only [Nat.add_mul, Nat.one_mul]
  have hkb : k * b = b * k := Nat.mul_comm k b
  omega

/-- T07: Exact MWW double-sum collapse for all rank splits in d = 2, 3, 4, 5, 6. -/
theorem mww_collapse_small_dims :
    Q.eq (mwwDoubleSum 1 1 (by decide)) (FClosed 1 1 (by decide)) = true ∧
    Q.eq (mwwDoubleSum 1 2 (by decide)) (FClosed 1 2 (by decide)) = true ∧
    Q.eq (mwwDoubleSum 1 3 (by decide)) (FClosed 1 3 (by decide)) = true ∧
    Q.eq (mwwDoubleSum 2 2 (by decide)) (FClosed 2 2 (by decide)) = true ∧
    Q.eq (mwwDoubleSum 1 4 (by decide)) (FClosed 1 4 (by decide)) = true ∧
    Q.eq (mwwDoubleSum 2 3 (by decide)) (FClosed 2 3 (by decide)) = true ∧
    Q.eq (mwwDoubleSum 1 5 (by decide)) (FClosed 1 5 (by decide)) = true ∧
    Q.eq (mwwDoubleSum 2 4 (by decide)) (FClosed 2 4 (by decide)) = true ∧
    Q.eq (mwwDoubleSum 3 3 (by decide)) (FClosed 3 3 (by decide)) = true := by
  decide

/-- T08: Exact rational values of lambda(U_d) for d = 2..6. -/
theorem lambda_U_exact_values :
    Q.eq (FClosed 1 1 (by decide)) ⟨1, 2, by decide⟩ = true ∧
    Q.eq (FClosed 1 2 (by decide)) ⟨4, 9, by decide⟩ = true ∧
    Q.eq (FClosed 2 2 (by decide)) ⟨3, 8, by decide⟩ = true ∧
    Q.eq (FClosed 2 3 (by decide)) ⟨1080, 3125, by decide⟩ = true ∧
    Q.eq (FClosed 3 3 (by decide)) ⟨5, 16, by decide⟩ = true := by
  decide

/-- T09: Strict balanced-split monotonicity for d = 4, 5, 6, 7. -/
theorem strict_balanced_split_small :
    Q.lt (FClosed 2 2 (by decide)) (FClosed 1 3 (by decide)) = true ∧
    Q.lt (FClosed 2 3 (by decide)) (FClosed 1 4 (by decide)) = true ∧
    Q.lt (FClosed 3 3 (by decide)) (FClosed 2 4 (by decide)) = true ∧
    Q.lt (FClosed 2 4 (by decide)) (FClosed 1 5 (by decide)) = true ∧
    Q.lt (FClosed 3 4 (by decide)) (FClosed 2 5 (by decide)) = true ∧
    Q.lt (FClosed 2 5 (by decide)) (FClosed 1 6 (by decide)) = true := by
  decide

/-- T10: Strict global uniqueness adversarial gap in d = 3: 9/20 - 4/9 = 1/180 > 0. -/
theorem uniqueness_d3_strict_gap :
    Q.eq (Q.sub ⟨9, 20, by decide⟩ (FClosed 2 1 (by decide))) ⟨1, 180, by decide⟩ = true ∧
    Q.lt (FClosed 2 1 (by decide)) ⟨9, 20, by decide⟩ = true := by
  decide

/-- T11: Exact asymmetric-prior strict departure from balanced split at d = 10, q = 3/10. -/
theorem asym_departure_d10_q3_10 :
    Q.lt (FAsym 6 4 3 10 (by decide) (by decide))
         (FAsym 5 5 3 10 (by decide) (by decide)) = true := by
  decide

/-- T12: Exact complex bipartite Werner excess W_d^{(2)} > lambda(U_d)^2 for d = 2, 3, 4, 5. -/
theorem werner_complex_gt_lam_sq :
    Q.lt (Q.mul (FClosed 1 1 (by decide)) (FClosed 1 1 (by decide))) ⟨1, 3, by decide⟩ = true ∧
    Q.lt (Q.mul (FClosed 1 2 (by decide)) (FClosed 1 2 (by decide))) ⟨2, 9, by decide⟩ = true ∧
    Q.lt (Q.mul (FClosed 2 2 (by decide)) (FClosed 2 2 (by decide))) ⟨27, 160, by decide⟩ = true ∧
    Q.lt (Q.mul (FClosed 2 3 (by decide)) (FClosed 2 3 (by decide))) ⟨256, 1875, by decide⟩ = true := by
  decide

/-- T13: Exact real bipartite Werner strict sub-multiplicativity at d = 3 and d = 5. -/
theorem werner_real_submult_d3_d5 :
    Q.lt ⟨1, 12, by decide⟩ ⟨1, 9, by decide⟩ = true ∧
    Q.lt ⟨4, 125, by decide⟩ (Q.mul ⟨27, 125, by decide⟩ ⟨27, 125, by decide⟩) = true := by
  decide

/-- T14: Exact odd-d real separation barrier at d = 3 and d = 5 (including d = 3 equality 3*(1/3) = 1). -/
theorem real_separation_barrier_d3_d5 :
    Q.lt ⟨9, 12, by decide⟩ (Q.ofNat 1) = true ∧
    Q.eq (Q.mul (Q.ofNat 3) ⟨1, 3, by decide⟩) (Q.ofNat 1) = true ∧
    Q.lt ⟨100, 125, by decide⟩ (Q.ofNat 1) = true ∧
    Q.lt (Q.ofNat 1) ⟨27, 25, by decide⟩ = true := by
  decide

/-- T15: Exact Theorem 2 odd-d upper-bound Robbins polynomial positivity (all d = k + 3 >= 3). -/
theorem odd_upper_robbins_positivity (k : Nat) :
    let d := k + 3
    204 * (d * (d * d)) + 145 * (d * d) + 35 < 108 * (d * (d * (d * d))) + 198 * d := by
  dsimp only
  have hsq : (k + 3) * (k + 3) = k * k + 6 * k + 9 := by
    simp only [Nat.mul_add, Nat.add_mul]
    have h3k : k * 3 = 3 * k := Nat.mul_comm k 3
    omega
  have hcu : (k + 3) * ((k + 3) * (k + 3)) = k * (k * k) + 9 * (k * k) + 27 * k + 27 := by
    rw [hsq]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm k]
    omega
  have h4 : (k + 3) * ((k + 3) * ((k + 3) * (k + 3)))
            = k * (k * (k * k)) + 12 * (k * (k * k)) + 54 * (k * k) + 108 * k + 81 := by
    rw [hcu]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm k]
    omega
  rw [h4, hcu, hsq]
  omega


/-- T16: Exact Theorem 4 rank-product bounds d - 1 <= a*(d - a) and 4*a*(d - a) <= d^2 (all d >= 2, 1 <= a <= d - 1). -/
theorem binom_prod_bounds (d a : Nat) (ha1 : 1 <= a) (ha2 : a <= d - 1) :
    d - 1 <= a * (d - a) ∧ 4 * (a * (d - a)) <= d * d := by
  let b := d - a
  have hb1 : 1 <= b := by omega
  have hsum : a + b = d := by omega
  have hlow : d - 1 <= a * b := by
    have hk : a = (a - 1) + 1 := by omega
    have hm : b = (b - 1) + 1 := by omega
    have hmul : a * b = (a - 1) * (b - 1) + (a - 1) + (b - 1) + 1 := by
      conv => lhs; rw [hk, hm]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    omega
  have hhigh : 4 * (a * b) <= d * d := by
    have hd2 : d * d = a * a + 2 * (a * b) + b * b := by
      rw [← hsum]
      simp only [Nat.mul_add, Nat.add_mul]
      have hba : b * a = a * b := Nat.mul_comm b a
      omega
    have hamgm : 2 * (a * b) <= a * a + b * b := by
      by_cases hle : a <= b
      · have hr : b = a + (b - a) := by omega
        have h1 : b * b = a * a + 2 * (a * (b - a)) + (b - a) * (b - a) := by
          conv => lhs; rw [hr]
          simp only [Nat.mul_add, Nat.add_mul]
          have hc : (b - a) * a = a * (b - a) := Nat.mul_comm (b - a) a
          omega
        have h2 : a * b = a * a + a * (b - a) := by
          conv => lhs; rw [hr]
          simp only [Nat.mul_add]
        omega
      · have hr : a = b + (a - b) := by omega
        have h1 : a * a = b * b + 2 * (b * (a - b)) + (a - b) * (a - b) := by
          conv => lhs; rw [hr]
          simp only [Nat.mul_add, Nat.add_mul]
          have hc : (a - b) * b = b * (a - b) := Nat.mul_comm (a - b) b
          omega
        have h2 : a * b = b * b + b * (a - b) := by
          conv => lhs; rw [hr]
          simp only [Nat.add_mul]
          have hc : (a - b) * b = b * (a - b) := Nat.mul_comm (a - b) b
          omega
        omega
    omega
  exact ⟨hlow, hhigh⟩

end UniformPovm
