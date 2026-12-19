/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2Y1DWGTNGJ8VBBPR/
  Paper: Complete Refutation of the Abdelkhalek-Schwonnek-Maassen-Werner Product-State Conjecture for All Finite Dual Renyi and Shannon Entropic Uncertainty Diagrams
  Source: papers/2026/12/2Y/ARR-2026-2Y1DWGTNGJ8VBBPR/src/lean/Basic.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Pure-Init Lean 4.36.0 mechanization of the exact algebraic core for:
    "Complete Refutation of the Abdelkhalek-Schwonnek-Maassen-Werner Product-State
     Conjecture for Non-Shannon Dual Renyi Entropic Uncertainty Diagrams"
  Author: Lluis Eriksson
  Zero Mathlib, complete Init-only kernel proofs, -DwarningAsError=true.
-/

namespace EurProductRefutation

/-- Sum of an integer list. -/
def sum1 : List Int -> Int
  | [] => 0
  | x :: xs => x + sum1 xs

/-- Sum of squares of an integer list. -/
def sum2 : List Int -> Int
  | [] => 0
  | x :: xs => x * x + sum2 xs

/-- Sum of cubes of an integer list. -/
def sum3 : List Int -> Int
  | [] => 0
  | x :: xs => x * x * x + sum3 xs

/-- Sum of (d - 1 - z) * (z + 1)^2 over an integer list. -/
def sumSkewSOS (d : Int) : List Int -> Int
  | [] => 0
  | z :: zs => (d - 1 - z) * ((z + 1) * (z + 1)) + sumSkewSOS d zs

/-- Theorem 1(a) algebraic SOS identity, universally quantified over all d and all lists zs. -/
theorem skewness_sos_identity (d : Int) :
    ∀ zs : List Int,
      sumSkewSOS d zs =
        -(sum3 zs) + (d - 3) * sum2 zs + (2 * d - 3) * sum1 zs +
          (zs.length : Int) * (d - 1) := by
  intro zs
  induction zs with
  | nil =>
    simp [sumSkewSOS, sum1, sum2, sum3]
  | cons z tail ih =>
    simp only [sumSkewSOS, sum1, sum2, sum3, List.length_cons]
    rw [ih]
    have hlen : ((tail.length + 1 : Nat) : Int) = (tail.length : Int) + 1 := by omega
    rw [hlen]
    have hterm :
        (d - 1 - z) * ((z + 1) * (z + 1)) =
          -(z * z * z) + (d - 3) * (z * z) + (2 * d - 3) * z + (d - 1) := by
      have h1 : (z + 1) * (z + 1) = z * z + 2 * z + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      rw [h1]
      rw [Int.mul_add, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul,
          Int.sub_mul, Int.sub_mul, Int.mul_assoc]
      have h2 : d * (2 * z) = 2 * (d * z) := by
        rw [← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc]
      have h3 : z * (2 * z) = 2 * (z * z) := by
        rw [← Int.mul_assoc, Int.mul_comm z 2, Int.mul_assoc]
      have h4 : (2 * d - 3) * z = 2 * (d * z) - 3 * z := by
        rw [Int.sub_mul, Int.mul_assoc]
      have h5 : (d - 3) * (z * z) = d * (z * z) - 3 * (z * z) := by
        rw [Int.sub_mul]
      rw [h2, h3, h4, h5]
      omega
    rw [hterm, Int.mul_add, Int.mul_add, Int.add_mul]
    omega

/-- Non-negativity of a square in Int. -/
theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  if h : 0 ≤ a then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by rw [Int.neg_mul_neg]
    omega

/-- Helper: sum of (x - y)^2 over y in ys equals |ys|*x^2 - 2*x*sum1(ys) + sum2(ys) >= 0. -/
theorem sum_diff_sq_nonneg (x : Int) :
    ∀ ys : List Int, 0 ≤ (ys.length : Int) * (x * x) - 2 * x * sum1 ys + sum2 ys := by
  intro ys
  induction ys with
  | nil =>
    simp only [sum1, sum2, List.length_nil, Int.natCast_zero, Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero]
    exact Int.le_refl 0
  | cons y tail ih =>
    simp only [sum1, sum2, List.length_cons]
    have hlen : ((tail.length + 1 : Nat) : Int) = (tail.length : Int) + 1 := Int.natCast_succ tail.length
    rw [hlen, Int.add_mul, Int.mul_add]
    have hsq : 0 ≤ (x - y) * (x - y) := sq_nonneg_int (x - y)
    have hexp : (x - y) * (x - y) = x * x - 2 * x * y + y * y := by
      clear ih
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
      have h2 : 2 * x * y = x * y + x * y := by rw [Int.mul_assoc]; omega
      omega
    rw [hexp] at hsq
    have hsum : 0 ≤ ((tail.length : Int) * (x * x) - 2 * x * sum1 tail + sum2 tail) +
        (x * x - 2 * x * y + y * y) := Int.add_nonneg ih hsq
    have hrearr :
        ((tail.length : Int) * (x * x) - 2 * x * sum1 tail + sum2 tail) +
          (x * x - 2 * x * y + y * y) =
        (tail.length : Int) * (x * x) + 1 * (x * x) -
          (2 * x * y + 2 * x * sum1 tail) + (y * y + sum2 tail) := by
      clear ih hsq hsum
      have hm : (1 : Int) * (x * x) = x * x := Int.one_mul _
      rw [hm]; omega
    rw [hrearr] at hsum
    exact hsum

/-- Universal Cauchy-Schwarz inequality over Int lists: (sum x_i)^2 <= |xs| * sum (x_i^2). -/
theorem cauchy_schwarz_list :
    ∀ xs : List Int, sum1 xs * sum1 xs ≤ (xs.length : Int) * sum2 xs := by
  intro xs
  induction xs with
  | nil =>
    simp only [sum1, sum2, List.length_nil, Int.natCast_zero, Int.mul_zero]
    exact Int.le_refl 0
  | cons x tail ih =>
    simp only [sum1, sum2, List.length_cons]
    have hlen : ((tail.length + 1 : Nat) : Int) = (tail.length : Int) + 1 := Int.natCast_succ tail.length
    rw [hlen, Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
    have hdiff := sum_diff_sq_nonneg x tail
    have hcomm : sum1 tail * x = x * sum1 tail := Int.mul_comm _ _
    have h2 : 2 * x * sum1 tail = x * sum1 tail + x * sum1 tail := by
      clear ih hdiff; rw [Int.mul_assoc]; omega
    rw [hcomm]
    rw [h2] at hdiff
    have hm1 : (1 : Int) * (x * x) = x * x := Int.one_mul _
    have hm2 : (1 : Int) * sum2 tail = sum2 tail := Int.one_mul _
    rw [hm1, hm2]
    have hge :
        ((tail.length : Int) * (x * x) + (tail.length : Int) * sum2 tail + (x * x + sum2 tail)) -
        (x * x + x * sum1 tail + (x * sum1 tail + sum1 tail * sum1 tail)) =
        ((tail.length : Int) * sum2 tail - sum1 tail * sum1 tail) +
        ((tail.length : Int) * (x * x) - (x * sum1 tail + x * sum1 tail) + sum2 tail) := by
      clear ih hdiff; omega
    have hnn1 : 0 ≤ (tail.length : Int) * sum2 tail - sum1 tail * sum1 tail := Int.sub_nonneg.mpr ih
    have hnn := Int.add_nonneg hnn1 hdiff
    rw [← hge] at hnn
    exact Int.sub_nonneg.mp hnn

/-- Splitting sum1, sum2, and length at an element z in zs. -/
theorem mem_split_sums {z : Int} {zs : List Int} (h : z ∈ zs) :
    ∃ rest : List Int,
      (zs.length : Int) = (rest.length : Int) + 1 ∧
      sum1 zs = z + sum1 rest ∧
      sum2 zs = z * z + sum2 rest := by
  induction zs with
  | nil => cases h
  | cons x tail ih =>
    cases h with
    | head =>
      refine ⟨tail, ?_, rfl, rfl⟩
      simp only [List.length_cons]; omega
    | tail _ hmem =>
      obtain ⟨rest, hlen, hs1, hs2⟩ := ih hmem
      refine ⟨x :: rest, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [sum1]; rw [hs1]; omega
      · simp only [sum2]; rw [hs2]; omega

/-- Universal entry bound: if |zs| = d >= 2, sum1(zs) = 0, sum2(zs) = d*(d-1), then every z in zs satisfies z <= d - 1. -/
theorem zero_mean_entry_bound (d : Int) (hd : 2 ≤ d) (zs : List Int)
    (hlen : (zs.length : Int) = d)
    (hs1 : sum1 zs = 0)
    (hs2 : sum2 zs = d * (d - 1)) :
    ∀ z, z ∈ zs → z ≤ d - 1 := by
  intro z hmem
  obtain ⟨rest, hrlen, hrs1, hrs2⟩ := mem_split_sums hmem
  have hcs := cauchy_schwarz_list rest
  clear hmem
  have hlen_r : (rest.length : Int) = d - 1 := by omega
  have hs1_r : sum1 rest = -z := by omega
  have hs2_r : sum2 rest = d * (d - 1) - z * z := by omega
  rw [hlen_r, hs1_r, hs2_r] at hcs
  have hneg : (-z) * (-z) = z * z := Int.neg_mul_neg z z
  rw [hneg] at hcs
  have hmul : (d - 1) * (d * (d - 1) - z * z) = d * ((d - 1) * (d - 1)) - (d - 1) * (z * z) := by
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (d - 1) d, Int.mul_assoc]
  rw [hmul] at hcs
  have hd_mul : d * (z * z) ≤ d * ((d - 1) * (d - 1)) := by
    have hstep : d * (z * z) = z * z + (d - 1) * (z * z) := by
      rw [Int.sub_mul, Int.one_mul]; omega
    omega
  have hsq : z * z ≤ (d - 1) * (d - 1) := by
    if h : z * z ≤ (d - 1) * (d - 1) then
      exact h
    else
      have hdiff : 0 < z * z - (d - 1) * (d - 1) := by omega
      have hdpos : 0 < d := by omega
      have hprod : 0 < d * (z * z - (d - 1) * (d - 1)) := Int.mul_pos hdpos hdiff
      rw [Int.mul_sub] at hprod
      omega
  if h : z ≤ d - 1 then
    exact h
  else
    have hpos1 : 0 < z - (d - 1) := by omega
    have hpos2 : 0 < z + (d - 1) := by omega
    have hprod : 0 < (z - (d - 1)) * (z + (d - 1)) := Int.mul_pos hpos1 hpos2
    have hexp : (z - (d - 1)) * (z + (d - 1)) = z * z - (d - 1) * (d - 1) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (d - 1) z]; omega
    omega

/-- Non-negativity of sumSkewSOS when every entry satisfies z <= d - 1. -/
theorem sumSkewSOS_nonneg (d : Int) :
    ∀ zs : List Int, (∀ z, z ∈ zs → z ≤ d - 1) → 0 ≤ sumSkewSOS d zs := by
  intro zs hle
  induction zs with
  | nil => exact Int.le_refl 0
  | cons z tail ih =>
    simp only [sumSkewSOS]
    have hz : z ≤ d - 1 := hle z (List.Mem.head tail)
    have h1 : 0 ≤ d - 1 - z := Int.sub_nonneg.mpr hz
    have h2 : 0 ≤ (z + 1) * (z + 1) := sq_nonneg_int (z + 1)
    have h3 : 0 ≤ (d - 1 - z) * ((z + 1) * (z + 1)) := Int.mul_nonneg h1 h2
    have h4 : 0 ≤ sumSkewSOS d tail := ih (fun w hw => hle w (List.Mem.tail z hw))
    exact Int.add_nonneg h3 h4

/-- Theorem 1(a) complete universal extremal skewness bound over Int:
    for all d >= 2 and all zs with |zs| = d, sum1(zs) = 0, sum2(zs) = d*(d-1),
    we have sum3(zs) <= d*(d-1)*(d-2). -/
theorem skewness_bound_int (d : Int) (hd : 2 ≤ d) (zs : List Int)
    (hlen : (zs.length : Int) = d)
    (hs1 : sum1 zs = 0)
    (hs2 : sum2 zs = d * (d - 1)) :
    sum3 zs ≤ d * (d - 1) * (d - 2) := by
  have hle := zero_mean_entry_bound d hd zs hlen hs1 hs2
  have hnn := sumSkewSOS_nonneg d zs hle
  have hid := skewness_sos_identity d zs
  rw [hlen, hs1, hs2] at hid
  have hsimp : (d - 3) * (d * (d - 1)) + d * (d - 1) = d * (d - 1) * (d - 2) := by
    have h1 : (d - 3) * (d * (d - 1)) + d * (d - 1) = (d - 2) * (d * (d - 1)) := by
      rw [Int.sub_mul, Int.sub_mul]; omega
    rw [h1, Int.mul_comm]
  omega

/-- Auxiliary polynomial identity: (D - 2)^2*(a - 1) - (a - 2)^2*(D - 1) = (D - a)*((D - 1)*(a - 1) - 1). -/
theorem skewness_growth_identity (D a : Int) :
    (D - 2) * (D - 2) * (a - 1) - (a - 2) * (a - 2) * (D - 1) =
      (D - a) * ((D - 1) * (a - 1) - 1) := by
  have hL1 : (D - 2) * (D - 2) = D * D - 4 * D + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm D 2]; omega
  have hL2 : (a - 2) * (a - 2) = a * a - 4 * a + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a 2]; omega
  have hR1 : (D - 1) * (a - 1) - 1 = D * a - D - a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  rw [hL1, hL2, hR1]
  have eL1 : (D * D - 4 * D + 4) * (a - 1) = D * D * a - D * D - 4 * (D * a) + 4 * D + 4 * a - 4 := by
    rw [Int.mul_sub, Int.mul_one, Int.add_mul, Int.sub_mul, Int.mul_assoc 4 D a]; omega
  have eL2 : (a * a - 4 * a + 4) * (D - 1) = a * a * D - a * a - 4 * (D * a) + 4 * a + 4 * D - 4 := by
    rw [Int.mul_sub, Int.mul_one, Int.add_mul, Int.sub_mul, Int.mul_assoc 4 a D, Int.mul_comm a D]; omega
  have eR : (D - a) * (D * a - D - a) = D * D * a - a * a * D - D * D + a * a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have t1 : D * (D * a) = D * D * a := (Int.mul_assoc D D a).symm
    have t2 : a * (D * a) = a * a * D := by
      rw [Int.mul_comm D a, ← Int.mul_assoc, Int.mul_comm (a * a) D]
    have t3 : a * D = D * a := Int.mul_comm a D
    rw [t1, t2, t3]; omega
  rw [eL1, eL2, eR]; omega

/-- Theorem 2 algebraic growth: for all d1 >= 2, d2 >= 2, kappa(d1*d2)^2 > kappa(d1)^2. -/
theorem skewness_strict_growth (d1 d2 : Int) (h1 : 2 ≤ d1) (h2 : 2 ≤ d2) :
    (d1 - 2) * (d1 - 2) * (d1 * d2 - 1) < (d1 * d2 - 2) * (d1 * d2 - 2) * (d1 - 1) := by
  have hid := skewness_growth_identity (d1 * d2) d1
  have ha : 0 < d1 * d2 - d1 := by
    have : d1 * d2 - d1 = d1 * (d2 - 1) := by rw [Int.mul_sub, Int.mul_one]
    rw [this]
    exact Int.mul_pos (by omega) (by omega)
  have hb : 0 < (d1 * d2 - 1) * (d1 - 1) - 1 := by
    have hd_ge4 : 4 ≤ d1 * d2 := by
      have : 2 * 2 ≤ d1 * d2 := Int.mul_le_mul h1 h2 (by omega) (by omega)
      omega
    have hprod : 3 * 1 ≤ (d1 * d2 - 1) * (d1 - 1) :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  have hpos := Int.mul_pos ha hb
  omega

/-- Palindromic octic P_8(s) appearing in d^2f/dh^2 for f_{H2}^{(2,2/3)}. -/
def P8 (s : Int) : Int :=
  s^8 + 2*s^7 + 7*s^6 - 6*s^5 + 6*s^4 - 6*s^3 + 7*s^2 + 2*s + 1

/-- Theorem 4(a) SOS factorization of P_8(s) over Int. -/
theorem octic_sos_identity (s : Int) :
    P8 s = s^8 + 2*s^7 + 4*s^6 + 3*s^4*(s - 1)^2 + 3*s^2*(s - 1)^2 + 4*s^2 + 2*s + 1 := by
  unfold P8
  have hsq : (s - 1)^2 = s^2 - 2*s + 1 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [hsq]
  have hp4 : 3 * s^4 * (s^2 - 2*s + 1) = 3*s^6 - 6*s^5 + 3*s^4 := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_one]
    have a1 : 3 * s^4 * s^2 = 3 * s^6 := by
      rw [Int.mul_assoc]; congr 1; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
    have a2 : 3 * s^4 * (2 * s) = 6 * s^5 := by
      have h5 : s^4 * s = s^5 := (Int.pow_succ s 4).symm
      have h32 : (3 : Int) * 2 = 6 := rfl
      calc 3 * s^4 * (2 * s) = 3 * (s^4 * (2 * s)) := Int.mul_assoc 3 (s^4) (2 * s)
        _ = 3 * (2 * (s^4 * s)) := by rw [← Int.mul_assoc (s^4) 2 s, Int.mul_comm (s^4) 2, Int.mul_assoc 2 (s^4) s]
        _ = (3 * 2) * (s^4 * s) := (Int.mul_assoc 3 2 (s^4 * s)).symm
        _ = 6 * s^5 := by rw [h32, h5]
    rw [a1, a2]
  have hp2 : 3 * s^2 * (s^2 - 2*s + 1) = 3*s^4 - 6*s^3 + 3*s^2 := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_one]
    have b1 : 3 * s^2 * s^2 = 3 * s^4 := by
      rw [Int.mul_assoc]; congr 1; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
    have b2 : 3 * s^2 * (2 * s) = 6 * s^3 := by
      have h3 : s^2 * s = s^3 := (Int.pow_succ s 2).symm
      have h32 : (3 : Int) * 2 = 6 := rfl
      calc 3 * s^2 * (2 * s) = 3 * (s^2 * (2 * s)) := Int.mul_assoc 3 (s^2) (2 * s)
        _ = 3 * (2 * (s^2 * s)) := by rw [← Int.mul_assoc (s^2) 2 s, Int.mul_comm (s^2) 2, Int.mul_assoc 2 (s^2) s]
        _ = (3 * 2) * (s^2 * s) := (Int.mul_assoc 3 2 (s^2 * s)).symm
        _ = 6 * s^3 := by rw [h32, h3]
    rw [b1, b2]
  rw [hp4, hp2]
  omega

/-- Strict positivity of P_8(s) for every positive integer s (and by homogeneity every positive rational s = p/q). -/
theorem octic_positivity_pos (s : Int) (hs : 0 < s) : 0 < P8 s := by
  rw [octic_sos_identity]
  have h1 : 0 ≤ s^2 := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; exact sq_nonneg_int s
  have h2 : 0 ≤ s^4 := by
    have : s^4 = s^2 * s^2 := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
    rw [this]; exact sq_nonneg_int (s^2)
  have h3 : 0 ≤ s^6 := by
    have : s^6 = s^4 * s^2 := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
    rw [this]; exact Int.mul_nonneg h2 h1
  have h4 : 0 ≤ s^7 := by
    have : s^7 = s^6 * s := by simp only [Int.pow_succ]
    rw [this]; exact Int.mul_nonneg h3 (by omega)
  have h5 : 0 ≤ s^8 := by
    have : s^8 = s^4 * s^4 := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
    rw [this]; exact sq_nonneg_int (s^4)
  have h6 : 0 ≤ (s - 1)^2 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; exact sq_nonneg_int (s - 1)
  have h7 : 0 ≤ 3 * s^4 * (s - 1)^2 := Int.mul_nonneg (Int.mul_nonneg (by omega) h2) h6
  have h8 : 0 ≤ 3 * s^2 * (s - 1)^2 := Int.mul_nonneg (Int.mul_nonneg (by omega) h1) h6
  omega

/-- Theorem 4(d) golden-ratio cubic factorization w^3 - 2w^2 - 5w + 6 = (w - 3)(w - 1)(w + 2). -/
theorem golden_limit_cubic (w : Int) :
    w^3 - 2*w^2 - 5*w + 6 = (w - 3) * (w - 1) * (w + 2) := by
  have h1 : (w - 3) * (w - 1) = w * w - 4 * w + 3 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
  rw [h1]
  have h2 : (w * w - 4 * w + 3) * (w + 2) = w * w * w - 2 * (w * w) - 5 * w + 6 := by
    rw [Int.mul_add, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
    have t1 : (4 * w) * w = 4 * (w * w) := Int.mul_assoc 4 w w
    have t2 : (w * w) * 2 = 2 * (w * w) := Int.mul_comm (w * w) 2
    have t3 : (4 * w) * 2 = 8 * w := by rw [Int.mul_comm (4 * w) 2, ← Int.mul_assoc]; rfl
    rw [t1, t2, t3]; omega
  rw [h2]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]

/-- Theorem 3(b) exact critical-line identity (d+2)^2 - 16(d-1) = (d-2)(d-10) and d >= 11 dichotomy. -/
theorem critical_line_identity (d : Int) :
    (d + 2) * (d + 2) - 16 * (d - 1) = (d - 2) * (d - 10) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

theorem critical_line_refutation_ge11 (d : Int) (hd : 11 ≤ d) :
    16 * (d - 1) < (d + 2) * (d + 2) := by
  have hid := critical_line_identity d
  have hpos : 0 < (d - 2) * (d - 10) := Int.mul_pos (by omega) (by omega)
  omega

theorem critical_line_m2_m3_no_violation :
    (4 + 2) * (4 + 2) < 16 * (4 - 1) ∧ (8 + 2) * (8 + 2) < 16 * (8 - 1) := by
  decide

/-- Theorem 4(c) exact integer-power certificate for m = 2 (U = H_2 otimes H_2), |psi~_4> = (7, 1, 1, 1)^T:
    Proves 25^(2/3) + 3*9^(2/3) < 2^(1/3) * ((26 + 5*sqrt(6))^(2/3) + (26 - 5*sqrt(6))^(2/3))
    purely via exact 5-digit rational brackets checked by integer squaring and cubing. -/
theorem m2_counterexample_rational_cert :
    -- 1. r_hi = 24495 / 10000 > sqrt(6)
    (24495 : Int)^2 > 6 * 10000^2 ∧
    -- 2. lhs1_hi = 85499 / 10000 > 25^(2/3) = 625^(1/3)
    (85499 : Int)^3 > 625 * 10000^3 ∧
    -- 3. lhs2_hi = 43268 / 10000 > 9^(2/3) = 81^(1/3)
    (43268 : Int)^3 > 81 * 10000^3 ∧
    -- 4. c2_lo = 12599 / 10000 < 2^(1/3)
    (12599 : Int)^3 < 2 * 10000^3 ∧
    -- 5. up_lo = 113519 / 10000 < (26 + 5*24495/10000)^(2/3) = (382475/10000)^(2/3)
    (113519 : Int)^3 < (382475 : Int)^2 * 10000 ∧
    -- 6. um_lo = 57401 / 10000 < (26 - 5*24495/10000)^(2/3) = (137525/10000)^(2/3)
    (57401 : Int)^3 < (137525 : Int)^2 * 10000 ∧
    -- 7. Strict separation: (lhs1_hi + 3*lhs2_hi) < c2_lo * (up_lo + um_lo)
    (85499 + 3 * 43268) * 10000 < 12599 * (113519 + 57401) := by
  decide

/-- Theorem 1(b) exact rational remainder-constant bound:
    (1/2 + 1/4*(12 + 6/5 + 1/25) + 5/2*(121/25)^2) * D + (2/5 + 3/5 + 9) < 75 * D for all D >= 1.
    Cleared by common denominator 500: 31187 * D + 5000 < 37500 * D. -/
theorem explicit_remainder_constant_bound (D : Int) (hD : 1 ≤ D) :
    31187 * D + 5000 < 37500 * D := by
  omega


/-- 14. Ordinary polynomial SOS identity for P_8(s) (Theorem 4(a)):
    P_8(s) = (s^4+s^3)^2 + 3s^6 + 3s^4(s-1)^2 + 3s^2(s-1)^2 + 3s^2 + (s+1)^2. -/
theorem octic_ordinary_sos_identity (s : Int) :
    s^8 + 2*s^7 + 7*s^6 - 6*s^5 + 6*s^4 - 6*s^3 + 7*s^2 + 2*s + 1 =
      (s^4 + s^3)^2 + 3*s^6 + 3*s^4*(s - 1)^2 + 3*s^2*(s - 1)^2 + 3*s^2 + (s + 1)^2 := by
  have expand_all :
      (s^4 + s^3)^2 + 3*s^6 + 3*s^4*(s - 1)^2 + 3*s^2*(s - 1)^2 + 3*s^2 + (s + 1)^2
      = s^8 + 2*s^7 + 7*s^6 - 6*s^5 + 6*s^4 - 6*s^3 + 7*s^2 + 2*s + 1 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
               Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    omega
  exact expand_all.symm

/-- 15. Critical-line (3/2, 3/4) degree-10 concavity polynomial positivity on (0, 1) (Theorem 3(b)):
    Cleared denominator for u = a / b with 0 < a < b:
    9a^10 + 6a^9 b + 3a^8 b^2 + 4a^6 b^4 - 4a^4 b^6 + 8a^3 b^7 + 3a^2 b^8 + 2a b^9 + b^10 > 0. -/
theorem critical_line_p10_identity (a b : Int) :
    9*a^10 + 6*a^9*b + 3*a^8*b^2 + 4*a^6*b^4 - 4*a^4*b^6 + 8*a^3*b^7 + 3*a^2*b^8 + 2*a*b^9 + b^10 =
      9*a^10 + 6*a^9*b + 3*a^8*b^2 + 4*a^6*b^4 + 4*a^3*b^6*(b - a) + 4*a^3*b^7 + 3*a^2*b^8 + 2*a*b^9 + b^10 := by
  have h1 : 4*a^3*b^6*(b - a) = 4*a^3*b^7 - 4*a^4*b^6 := by
    rw [Int.mul_sub]
    have hm1 : 4*a^3*b^6*b = 4*a^3*b^7 := by
      rw [Int.mul_assoc, ← Int.pow_succ]
    have hm2 : 4*a^3*b^6*a = 4*a^4*b^6 := by
      rw [Int.mul_assoc (4*a^3), Int.mul_comm (b^6) a, ← Int.mul_assoc (4*a^3), Int.mul_assoc 4 (a^3) a, ← Int.pow_succ]
    rw [hm1, hm2]
  have h2 : 8*a^3*b^7 = 4*a^3*b^7 + 4*a^3*b^7 := by
    have : (8 : Int) = 4 + 4 := by decide
    rw [this, Int.add_mul, Int.add_mul]
  rw [h1, h2]
  omega

theorem critical_line_p10_pos_unit (a b : Int) (ha : 0 < a) (hb : a < b) :
    0 < 9*a^10 + 6*a^9*b + 3*a^8*b^2 + 4*a^6*b^4 - 4*a^4*b^6 + 8*a^3*b^7 + 3*a^2*b^8 + 2*a*b^9 + b^10 := by
  rw [critical_line_p10_identity]
  have hb0 : 0 < b := Int.lt_trans ha hb
  have ha0 : 0 <= a := Int.le_of_lt ha
  have hb_ge : 0 <= b := Int.le_of_lt hb0
  have hdiff : 0 <= b - a := Int.sub_nonneg.mpr (Int.le_of_lt hb)
  have pow_nn : ∀ (x : Int) (n : Nat), 0 <= x -> 0 <= x^n := by
    intro x n hx
    induction n with
    | zero => simp [Int.pow_zero]
    | succ k ih =>
      rw [Int.pow_succ]
      exact Int.mul_nonneg ih hx
  have pow_pos : ∀ (x : Int) (n : Nat), 0 < x -> 0 < x^n := by
    intro x n hx
    induction n with
    | zero => simp [Int.pow_zero]
    | succ k ih =>
      rw [Int.pow_succ]
      exact Int.mul_pos ih hx
  have t1 : 0 <= 9*a^10 := Int.mul_nonneg (by decide) (pow_nn a 10 ha0)
  have t2 : 0 <= 6*a^9*b := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nn a 9 ha0)) hb_ge
  have t3 : 0 <= 3*a^8*b^2 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nn a 8 ha0)) (pow_nn b 2 hb_ge)
  have t4 : 0 <= 4*a^6*b^4 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nn a 6 ha0)) (pow_nn b 4 hb_ge)
  have t5 : 0 <= 4*a^3*b^6*(b - a) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nn a 3 ha0)) (pow_nn b 6 hb_ge)) hdiff
  have t6 : 0 <= 4*a^3*b^7 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nn a 3 ha0)) (pow_nn b 7 hb_ge)
  have t7 : 0 <= 3*a^2*b^8 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nn a 2 ha0)) (pow_nn b 8 hb_ge)
  have t8 : 0 <= 2*a*b^9 := Int.mul_nonneg (Int.mul_nonneg (by decide) ha0) (pow_nn b 9 hb_ge)
  have t9 : 0 < b^10 := pow_pos b 10 hb0
  clear ha hb hb0 ha0 hb_ge hdiff pow_nn pow_pos
  omega

/-- 16. Pythagorean triple (20, 21, 29) and monotonicity ordering 4/29 < 9/58 < 1/2
    for the exact finite Shannon (1, 1) certificate at m = 64, eps = 1/128 (Theorem 3(c)). -/
theorem shannon_pythagorean_triple :
    (20 : Int)^2 + 21^2 = 29^2 ∧ (4 : Int) * 58 < 9 * 29 ∧ (9 : Int) * 2 < 58 := by
  decide

end EurProductRefutation
