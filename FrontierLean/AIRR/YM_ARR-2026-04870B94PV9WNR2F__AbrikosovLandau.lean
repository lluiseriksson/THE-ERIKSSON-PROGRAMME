-- Constructive Lean 4.36.0 port (TEP-BUILDER v2 Sprint 9) of ARR-2026-04870B94PV9WNR2F (src/lean/Landau.lean).
-- Tactic-only changes replace Classical.choice-emitting grind with pure-Init Int poly solver (rfl, 0 Classical.choice).

import Init
/- Finite algebra of the Landau moment bound. Excerpts of FamilyLean are
   Copyright (c) 2026 Lluis Eriksson, used under the MIT license. -/
namespace Landau

private abbrev IPMon := List Nat

private def ipNatCmp : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | x + 1, y + 1 => ipNatCmp x y

private theorem ipNatEq_of_cmp : ∀ x y, ipNatCmp x y = .eq → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | x + 1, y + 1, h => congrArg Nat.succ (ipNatEq_of_cmp x y h)

private def ipMonIns (x : Nat) : IPMon → IPMon
  | [] => [x]
  | y :: ys =>
    match ipNatCmp x y with
    | .gt => y :: ipMonIns x ys
    | _ => x :: y :: ys

private def ipMonMul : IPMon → IPMon → IPMon
  | [], ys => ys
  | x :: xs, ys => ipMonIns x (ipMonMul xs ys)

private def ipMonCmp : IPMon → IPMon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match ipNatCmp x y with
    | .lt => .lt
    | .gt => .gt
    | .eq => ipMonCmp xs ys

private theorem ipMonEq_of_cmp : ∀ m m', ipMonCmp m m' = .eq → m = m'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    unfold ipMonCmp at h
    cases hc : ipNatCmp x y with
    | lt => rw [hc] at h; cases h
    | gt => rw [hc] at h; cases h
    | eq => rw [hc] at h; rw [ipNatEq_of_cmp x y hc, ipMonEq_of_cmp xs ys h]

private def ipMonEval (e : Nat → Int) : IPMon → Int
  | [] => 1
  | i :: is => e i * ipMonEval e is

private theorem ipMonEval_ins (e : Nat → Int) (x : Nat) :
    ∀ ys, ipMonEval e (ipMonIns x ys) = e x * ipMonEval e ys
  | [] => rfl
  | y :: ys => by
    unfold ipMonIns
    cases ipNatCmp x y
    · rfl
    · rfl
    · change e y * ipMonEval e (ipMonIns x ys) = e x * (e y * ipMonEval e ys)
      rw [ipMonEval_ins e x ys, Int.mul_left_comm]

private theorem ipMonEval_mul (e : Nat → Int) :
    ∀ xs ys, ipMonEval e (ipMonMul xs ys) = ipMonEval e xs * ipMonEval e ys
  | [], ys => by change ipMonEval e ys = 1 * ipMonEval e ys; rw [Int.one_mul]
  | x :: xs, ys => by
    change ipMonEval e (ipMonIns x (ipMonMul xs ys)) = (e x * ipMonEval e xs) * ipMonEval e ys
    rw [ipMonEval_ins, ipMonEval_mul, Int.mul_assoc]

private abbrev IPPoly := List (IPMon × Int)

private def ipPEval (e : Nat → Int) : IPPoly → Int
  | [] => 0
  | (m, c) :: t => c * ipMonEval e m + ipPEval e t

private def ipPAddT (m : IPMon) (c : Int) : IPPoly → IPPoly
  | [] => match c with | .ofNat 0 => [] | _ => [(m, c)]
  | (m', c') :: t =>
    match ipMonCmp m m' with
    | .lt => match c with | .ofNat 0 => (m', c') :: t | _ => (m, c) :: (m', c') :: t
    | .eq => match c + c' with | .ofNat 0 => t | s => (m, s) :: t
    | .gt => (m', c') :: ipPAddT m c t

private theorem ipPEval_addT (e : Nat → Int) (m : IPMon) (c : Int) :
    ∀ p, ipPEval e (ipPAddT m c p) = c * ipMonEval e m + ipPEval e p
  | [] => by
    unfold ipPAddT
    cases c with
    | ofNat n => cases n with
      | zero => change 0 = 0 * ipMonEval e m + 0; rw [Int.zero_mul, Int.add_zero]
      | succ _ => rfl
    | negSucc _ => rfl
  | (m', c') :: t => by
    unfold ipPAddT
    cases hcmp : ipMonCmp m m' with
    | lt =>
      cases c with
      | ofNat n => cases n with
        | zero => change c' * ipMonEval e m' + ipPEval e t = 0 * ipMonEval e m + (c' * ipMonEval e m' + ipPEval e t); rw [Int.zero_mul, Int.zero_add]
        | succ _ => rfl
      | negSucc _ => rfl
    | eq =>
      have hm := ipMonEq_of_cmp m m' hcmp
      subst hm
      cases hs : c + c' with
      | ofNat n => cases n with
        | zero =>
          change ipPEval e t = c * ipMonEval e m + (c' * ipMonEval e m + ipPEval e t)
          rw [← Int.add_assoc, ← Int.add_mul, hs]; change ipPEval e t = 0 * ipMonEval e m + ipPEval e t
          rw [Int.zero_mul, Int.zero_add]
        | succ k =>
          change Int.ofNat (k + 1) * ipMonEval e m + ipPEval e t = c * ipMonEval e m + (c' * ipMonEval e m + ipPEval e t)
          rw [← hs, Int.add_mul, Int.add_assoc]
      | negSucc k =>
        change Int.negSucc k * ipMonEval e m + ipPEval e t = c * ipMonEval e m + (c' * ipMonEval e m + ipPEval e t)
        rw [← hs, Int.add_mul, Int.add_assoc]
    | gt =>
      change c' * ipMonEval e m' + ipPEval e (ipPAddT m c t) = c * ipMonEval e m + (c' * ipMonEval e m' + ipPEval e t)
      rw [ipPEval_addT e m c t, Int.add_left_comm]

private def ipPAdd : IPPoly → IPPoly → IPPoly
  | [], q => q
  | (m, c) :: p, q => ipPAddT m c (ipPAdd p q)

private theorem ipPEval_add (e : Nat → Int) : ∀ p q, ipPEval e (ipPAdd p q) = ipPEval e p + ipPEval e q
  | [], q => by change ipPEval e q = 0 + ipPEval e q; rw [Int.zero_add]
  | (m, c) :: p, q => by
    change ipPEval e (ipPAddT m c (ipPAdd p q)) = (c * ipMonEval e m + ipPEval e p) + ipPEval e q
    rw [ipPEval_addT, ipPEval_add, Int.add_assoc]

private def ipPNeg : IPPoly → IPPoly
  | [] => []
  | (m, c) :: p => (m, -c) :: ipPNeg p

private theorem ipPEval_neg (e : Nat → Int) : ∀ p, ipPEval e (ipPNeg p) = - ipPEval e p
  | [] => rfl
  | (m, c) :: p => by
    change (-c) * ipMonEval e m + ipPEval e (ipPNeg p) = -(c * ipMonEval e m + ipPEval e p)
    rw [ipPEval_neg, Int.neg_mul, Int.neg_add]

private def ipPScale (m : IPMon) (c : Int) : IPPoly → IPPoly
  | [] => []
  | (m', c') :: q => ipPAddT (ipMonMul m m') (c * c') (ipPScale m c q)

private theorem ipPEval_scale (e : Nat → Int) (m : IPMon) (c : Int) :
    ∀ q, ipPEval e (ipPScale m c q) = (c * ipMonEval e m) * ipPEval e q
  | [] => by change (0 : Int) = (c * ipMonEval e m) * 0; rw [Int.mul_zero]
  | (m', c') :: q => by
    change ipPEval e (ipPAddT (ipMonMul m m') (c * c') (ipPScale m c q)) = (c * ipMonEval e m) * (c' * ipMonEval e m' + ipPEval e q)
    rw [ipPEval_addT, ipPEval_scale, Int.mul_add, ipMonEval_mul]
    congr 1
    rw [Int.mul_assoc c c' (ipMonEval e m * ipMonEval e m'),
        Int.mul_left_comm c' (ipMonEval e m) (ipMonEval e m'),
        ← Int.mul_assoc c (ipMonEval e m) (c' * ipMonEval e m')]

private def ipPMul : IPPoly → IPPoly → IPPoly
  | [], _ => []
  | (m, c) :: p, q => ipPAdd (ipPScale m c q) (ipPMul p q)

private theorem ipPEval_mul (e : Nat → Int) : ∀ p q, ipPEval e (ipPMul p q) = ipPEval e p * ipPEval e q
  | [], q => by change (0 : Int) = 0 * ipPEval e q; rw [Int.zero_mul]
  | (m, c) :: p, q => by
    change ipPEval e (ipPAdd (ipPScale m c q) (ipPMul p q)) = (c * ipMonEval e m + ipPEval e p) * ipPEval e q
    rw [ipPEval_add, ipPEval_scale, ipPEval_mul, Int.add_mul]

private inductive IPExpr where
  | lit (c : Int)
  | var (i : Nat)
  | add (a b : IPExpr)
  | sub (a b : IPExpr)
  | neg (a : IPExpr)
  | mul (a b : IPExpr)

private def ipEEval (e : Nat → Int) : IPExpr → Int
  | .lit c => c
  | .var i => e i
  | .add a b => ipEEval e a + ipEEval e b
  | .sub a b => ipEEval e a - ipEEval e b
  | .neg a => - ipEEval e a
  | .mul a b => ipEEval e a * ipEEval e b

private def ipENorm : IPExpr → IPPoly
  | .lit c => match c with | .ofNat 0 => [] | _ => [([], c)]
  | .var i => [([i], 1)]
  | .add a b => ipPAdd (ipENorm a) (ipENorm b)
  | .sub a b => ipPAdd (ipENorm a) (ipPNeg (ipENorm b))
  | .neg a => ipPNeg (ipENorm a)
  | .mul a b => ipPMul (ipENorm a) (ipENorm b)

private theorem ipPEval_norm (e : Nat → Int) : ∀ x, ipPEval e (ipENorm x) = ipEEval e x
  | .lit c => by
    unfold ipENorm ipEEval
    cases c with
    | ofNat n => cases n with
      | zero => rfl
      | succ k => change Int.ofNat (k + 1) * 1 + 0 = Int.ofNat (k + 1); rw [Int.mul_one, Int.add_zero]
    | negSucc k => change Int.negSucc k * 1 + 0 = Int.negSucc k; rw [Int.mul_one, Int.add_zero]
  | .var i => by change 1 * (e i * 1) + 0 = e i; rw [Int.mul_one, Int.one_mul, Int.add_zero]
  | .add a b => by unfold ipENorm ipEEval; rw [ipPEval_add, ipPEval_norm, ipPEval_norm]
  | .sub a b => by unfold ipENorm ipEEval; rw [ipPEval_add, ipPEval_neg, ipPEval_norm, ipPEval_norm, Int.sub_eq_add_neg]
  | .neg a => by unfold ipENorm ipEEval; rw [ipPEval_neg, ipPEval_norm]
  | .mul a b => by unfold ipENorm ipEEval; rw [ipPEval_mul, ipPEval_norm, ipPEval_norm]

private theorem ipEq (e : Nat → Int) (a b : IPExpr) (h : ipENorm a = ipENorm b) :
    ipEEval e a = ipEEval e b := by
  rw [← ipPEval_norm e a, ← ipPEval_norm e b, h]


-- FamilyLean.RandomMatrix.LaguerreHankelFisk, ARR-2026-39CPZB2BYF9EGSX2
def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => by
    unfold fact
    exact Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem choose_pascal_step (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ n k : Nat, n < k -> choose n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero (n + 1))
  | n + 1, k + 1, h => by
    unfold choose
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
    rw [choose_eq_zero_of_lt n k h1, choose_eq_zero_of_lt n (k + 1) h2]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold choose
    rw [choose_self n, choose_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]

/-- The factorial weight of two independent oscillator raisings. -/
theorem binom_factor (k l : Nat) :
    choose (k+l) k * fact k * fact l = fact (k+l) := by
  induction k generalizing l with
  | zero => simp [fact, choose_zero_right]
  | succ k ih =>
    induction l with
    | zero => simp [choose_self, fact]
    | succ l il =>
      have h1 : choose (k + (l + 1)) k * fact k * fact (l + 1) = fact (k + (l + 1)) := ih (l + 1)
      have h2 : choose ((k + 1) + l) (k + 1) * fact (k + 1) * fact l = fact ((k + 1) + l) := il
      have heq : (k + 1) + (l + 1) = (k + l + 1) + 1 := by omega
      have heq1 : k + (l + 1) = k + l + 1 := by omega
      have heq2 : (k + 1) + l = k + l + 1 := by omega
      rw [heq1] at h1
      rw [heq2] at h2
      rw [heq, choose_pascal_step, Nat.add_mul, Nat.add_mul]
      have t1 : choose (k + l + 1) k * fact (k + 1) * fact (l + 1) = (k + 1) * fact (k + l + 1) := by
        calc choose (k + l + 1) k * ((k + 1) * fact k) * fact (l + 1)
            = (k + 1) * (choose (k + l + 1) k * fact k * fact (l + 1)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = (k + 1) * fact (k + l + 1) := by rw [h1]
      have t2 : choose (k + l + 1) (k + 1) * fact (k + 1) * fact (l + 1) = (l + 1) * fact (k + l + 1) := by
        calc choose (k + l + 1) (k + 1) * fact (k + 1) * ((l + 1) * fact l)
            = (l + 1) * (choose (k + l + 1) (k + 1) * fact (k + 1) * fact l) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = (l + 1) * fact (k + l + 1) := by rw [h2]
      rw [t1, t2, ← Nat.add_mul]
      have hs : (k + 1) + (l + 1) = (k + l + 1) + 1 := by omega
      rw [hs]
      rfl

def central (k : Nat) := choose (k+k) k

/-- All indices, including k=0 and l=0. -/
theorem pair_weight (k l : Nat) :
    choose (k+l) k ^ 2 * fact (k+k) * fact (l+l) =
    fact (k+l) ^ 2 * central k * central l := by
  unfold central
  rw [← binom_factor k k, ← binom_factor l l, ← binom_factor k l]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

-- FamilyLean.QuantumInfo.AbrikosovFiniteR, ARR-2026-5CPD22QD1F8HD8TH
def sum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_zero (n : Nat) : sum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; rfl

theorem sum_add (n : Nat) (f g : Nat → Int) : sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem sum_mul_left (n : Nat) (c : Int) (f : Nat → Int) : sum n (fun i => c * f i) = c * sum n f := by
  induction n with
  | zero => simp only [sum, Int.mul_zero]
  | succ n ih => simp only [sum, ih, Int.mul_add]

theorem sum_swap (n m : Nat) (f : Nat → Nat → Int) :
    sum n (fun i => sum m (fun j => f i j)) = sum m (fun j => sum n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sum, sum_zero]
  | succ n ih => simp only [sum, ih, sum_add]

theorem sum_mono (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    sum n f ≤ sum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sum]
    exact Int.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sum_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sum n f = sum n g :=
  Int.le_antisymm (sum_mono _ _ _ fun i hi => Int.le_of_eq (h i hi))
    (sum_mono _ _ _ fun i hi => Int.le_of_eq (h i hi).symm)

theorem sum_const (n : Nat) (a : Int) : sum n (fun _ => a) = n * a := by
  induction n with
  | zero => simp only [sum, Int.natCast_zero, Int.zero_mul]
  | succ n ih => simp only [sum, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sum_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sum n (fun i => f i * c) = sum n f * c := by
  induction n with
  | zero => simp only [sum, Int.zero_mul]
  | succ n ih => simp only [sum, ih, Int.add_mul]

theorem sum_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sum n f := by
  rw [← sum_zero n]
  exact sum_mono _ _ _ h

theorem first_le (n : Nat) (f : Nat → Int) (h : ∀ i, i ≤ n → 0 ≤ f i) :
    f 0 ≤ sum (n+1) f := by
  induction n with
  | zero => change f 0 ≤ 0 + f 0; rw [Int.zero_add]; exact Int.le_refl _
  | succ n ih =>
    have h₁ := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    have h₂ := h (n+1) (Nat.le_refl _)
    change f 0 ≤ sum (n+1) f + f (n+1)
    have h3 : sum (n+1) f + 0 ≤ sum (n+1) f + f (n+1) := Int.add_le_add_left h₂ _
    rw [Int.add_zero] at h3
    exact Int.le_trans h₁ h3

-- Adapted from FamilyLean.ExactRat.BlaschkeChebyshev.int_sq_nonneg.
theorem square_nonnegative (x : Int) : 0 ≤ x*x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hx : 0 ≤ -x := by omega
    rw [← Int.neg_mul_neg x x]
    exact Int.mul_nonneg hx hx

theorem square_pair (x y : Int) : 2 * (x*y) ≤ x*x + y*y := by
  have h := square_nonnegative (x-y)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x] at h
  omega

theorem trace_bound (r : Nat) (a : Nat → Int) :
    sum r a * sum r a ≤ (r:Int) * sum r (fun i => a i * a i) := by
  have h := sum_mono r
    (fun i => sum r (fun j => 2 * (a i * a j)))
    (fun i => sum r (fun j => a i * a i + a j * a j))
    (fun i _ => sum_mono _ _ _ (fun j _ => square_pair _ _))
  simp only [sum_add, sum_mul_left, sum_mul_right, sum_const] at h
  have hcomm : sum r (fun i => a i * ((r:Int) * a i)) = (r:Int) * sum r (fun i => a i*a i) := by
    rw [← sum_mul_left]
    apply sum_congr
    intro i _
    rw [← Int.mul_assoc, Int.mul_comm (a i) (r:Int), Int.mul_assoc]
  rw [hcomm] at h
  omega

/-- A discrete comparison with an error term at the first coefficient. -/
theorem even_transfer (n : Nat) (a p b : Nat → Int) (tail bound : Int)
    (hb : ∀ i, i ≤ n → 0 ≤ b i)
    (hp : ∀ i, i ≤ n → 2 * p i ≤ a i)
    (hl : bound ≤ sum (n+1) (fun i => p i * b i) + tail * b 0) :
    2 * bound ≤ sum (n+1) (fun i => a i * b i) + 2 * (tail * b 0) := by
  have h := sum_mono (n+1) (fun i => 2 * (p i * b i)) (fun i => a i * b i)
    (fun i hi => by
      rw [← Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_right (hp i (Nat.le_of_lt_succ hi)) (hb i (Nat.le_of_lt_succ hi)))
  rw [sum_mul_left] at h
  omega

/-- Denominator-cleared gamma upper endpoint. G and T stand for the
integrals of the reciprocal and of y times the reciprocal. -/
theorem gamma_right (M m L G T D : Int)
    (hm : m ≤ M) (hL : 2 < L) (hg : 0 ≤ G)
    (hsize : M + 1 ≤ (L-2)*(L-1))
    (hrec : L * (T - (m+1)*G) ≤ T) (htrunc : (M+L)*G - T ≤ D) :
    (M-m+1)*G ≤ D := by
  have hs := Int.mul_le_mul_of_nonneg_right (Int.le_trans (show m+1 ≤ M+1 by omega) hsize) hg
  have hu : (L - 1) * T ≤ (L - 1) * ((m + L - 1) * G) := by
    have h1 : L * T - L * ((m + 1) * G) ≤ T := by rwa [Int.mul_sub] at hrec
    have h2 : (L - 1) * T ≤ L * ((m + 1) * G) := by
      have := Int.sub_mul L 1 T; rw [Int.one_mul] at this; omega
    have h3 : L * ((m + 1) * G) ≤ (L - 1) * ((m + L - 1) * G) := by
      have hd : (L - 1) * ((m + L - 1) * G) - L * ((m + 1) * G) =
          (((L - 2) * (L - 1) - (m + 1)) * G) := by
        let e : Nat → Int := fun | 0 => L | 1 => m | _ => G
        exact ipEq e
          (.sub (.mul (.sub (.var 0) (.lit 1)) (.mul (.sub (.add (.var 1) (.var 0)) (.lit 1)) (.var 2)))
                (.mul (.var 0) (.mul (.add (.var 1) (.lit 1)) (.var 2))))
          (.mul (.sub (.mul (.sub (.var 0) (.lit 2)) (.sub (.var 0) (.lit 1))) (.add (.var 1) (.lit 1))) (.var 2))
          rfl
      have hpos : 0 ≤ ((L - 2) * (L - 1) - (m + 1)) * G := Int.mul_nonneg (by omega) hg
      omega
    exact Int.le_trans h2 h3
  have ht := Int.le_of_mul_le_mul_left hu (show 0 < L - 1 by omega)
  have h4 : (M - m + 1) * G = (M + L) * G - (m + L - 1) * G := by
    rw [← Int.sub_mul]; congr 1; omega
  omega

/-- Four square inequalities combine into the Poisson packet comparison.
All scales are integral, with u,v the two consecutive odd factors. -/
theorem coefficient_test (p a b u v piNum piDen D : Int)
    (hD : 0 < D) (hP : 0 < piNum) (hd : 0 < piDen)
    (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : piNum^2 * u * v * p^2 ≤ piDen^2 * D^4)
    (h1 : 2*piDen*D^2 ≤ piNum*u*a^2)
    (h2 : 2*piDen*D^2 ≤ piNum*v*b^2) :
    2*p ≤ a*b := by
  have hn := Int.le_of_lt (Int.mul_pos (Int.mul_pos (show (0:Int) < 2 by decide) hd) (Int.pow_pos (m:=2) hD))
  have prod := Int.mul_le_mul h1 h2 hn (Int.le_trans hn h1)
  have hL : (piNum ^ 2 * u * v) * ((2 * p) ^ 2) = 4 * (piNum ^ 2 * u * v * p ^ 2) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    let e : Nat → Int := fun | 0 => piNum | 1 => u | 2 => v | _ => p
    exact ipEq e
      (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 2)) (.mul (.mul (.lit 2) (.var 3)) (.mul (.lit 2) (.var 3))))
      (.mul (.lit 4) (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 2)) (.mul (.var 3) (.var 3))))
      rfl
  have hR : (piNum ^ 2 * u * v) * ((a * b) ^ 2) = (piNum * u * a ^ 2) * (piNum * v * b ^ 2) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    let e : Nat → Int := fun | 0 => piNum | 1 => u | 2 => v | 3 => a | _ => b
    exact ipEq e
      (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 2)) (.mul (.mul (.var 3) (.var 4)) (.mul (.var 3) (.var 4))))
      (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 0) (.var 2)) (.mul (.var 4) (.var 4))))
      rfl
  have h4 : 4 * (piNum ^ 2 * u * v * p ^ 2) ≤ (2 * piDen * D ^ 2) * (2 * piDen * D ^ 2) := by
    have he : (2 * piDen * D ^ 2) * (2 * piDen * D ^ 2) = 4 * (piDen ^ 2 * D ^ 4) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      let e : Nat → Int := fun | 0 => piDen | _ => D
      exact ipEq e
        (.mul (.mul (.mul (.lit 2) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.mul (.lit 2) (.var 0)) (.mul (.var 1) (.var 1))))
        (.mul (.lit 4) (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1))))
        rfl
    rw [he]
    exact Int.mul_le_mul_of_nonneg_left h (by decide)
  have hc : (piNum ^ 2 * u * v) * ((2 * p) ^ 2) ≤ (piNum ^ 2 * u * v) * ((a * b) ^ 2) := by
    rw [hL, hR]; exact Int.le_trans h4 prod
  have hq := Int.le_of_mul_le_mul_left hc (Int.mul_pos (Int.mul_pos (Int.pow_pos hP) hu) hv)
  have hab := Int.mul_nonneg ha hb
  apply Int.le_of_not_gt
  intro hgt
  have hp : 0 < 2 * p - a * b := by omega
  have hs : 0 < 2 * p + a * b := by omega
  have hh := Int.mul_pos hp hs
  have hdiff : (2 * p - a * b) * (2 * p + a * b) = (2 * p) ^ 2 - (a * b) ^ 2 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    let e : Nat → Int := fun | 0 => p | 1 => a | _ => b
    exact ipEq e
      (.mul (.sub (.mul (.lit 2) (.var 0)) (.mul (.var 1) (.var 2))) (.add (.mul (.lit 2) (.var 0)) (.mul (.var 1) (.var 2))))
      (.sub (.mul (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))))
      rfl
  omega

/-- For z = a/b, the three denominator-cleared estimates used near zero. -/
theorem small_end (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) :
    (4*a ≤ b → 4*(32*a^2 + b^2) ≤ 32*b^2) ∧
    (b ≤ 4*a → 2*(32*a^2 + b^2) ≤ 3*(32*a^2)) ∧
    (b ≤ a → (3*a-b)*(32*a^2 + b^2) ≤ 3*a*(32*a^2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hh := Int.mul_nonneg (show 0 ≤ b - 4 * a by omega) (show 0 ≤ b + 4 * a by omega)
    have hbb := square_nonnegative b
    have h1 : 32 * b ^ 2 - 4 * (32 * a ^ 2 + b ^ 2) = 8 * ((b - 4 * a) * (b + 4 * a)) + 20 * (b * b) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      let e : Nat → Int := fun | 0 => a | _ => b
      exact ipEq e
        (.sub (.mul (.lit 32) (.mul (.var 1) (.var 1))) (.mul (.lit 4) (.add (.mul (.lit 32) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))))
        (.add (.mul (.lit 8) (.mul (.sub (.var 1) (.mul (.lit 4) (.var 0))) (.add (.var 1) (.mul (.lit 4) (.var 0))))) (.mul (.lit 20) (.mul (.var 1) (.var 1))))
        rfl
    have h2 : 0 ≤ 8 * ((b - 4 * a) * (b + 4 * a)) + 20 * (b * b) :=
      Int.add_nonneg (Int.mul_nonneg (by decide) hh) (Int.mul_nonneg (by decide) hbb)
    omega
  · intro h
    have hh := Int.mul_nonneg (show 0 ≤ 4 * a - b by omega) (show 0 ≤ 4 * a + b by omega)
    have h1 : 3 * (32 * a ^ 2) - 2 * (32 * a ^ 2 + b ^ 2) = 2 * ((4 * a - b) * (4 * a + b)) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      let e : Nat → Int := fun | 0 => a | _ => b
      exact ipEq e
        (.sub (.mul (.lit 3) (.mul (.lit 32) (.mul (.var 0) (.var 0)))) (.mul (.lit 2) (.add (.mul (.lit 32) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))))
        (.mul (.lit 2) (.mul (.sub (.mul (.lit 4) (.var 0)) (.var 1)) (.add (.mul (.lit 4) (.var 0)) (.var 1))))
        rfl
    have h2 : 0 ≤ 2 * ((4 * a - b) * (4 * a + b)) := Int.mul_nonneg (by decide) hh
    omega
  · intro h
    have hh := Int.mul_nonneg (show 0 ≤ a - b by omega) ha
    have hp := square_nonnegative a
    have hq := square_nonnegative b
    have h0 : 0 ≤ 32 * a ^ 2 - 3 * a * b + b ^ 2 := by
      have he : 32 * a ^ 2 - 3 * a * b + b ^ 2 = 29 * (a * a) + 3 * ((a - b) * a) + b * b := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
        let e : Nat → Int := fun | 0 => a | _ => b
        exact ipEq e
          (.add (.sub (.mul (.lit 32) (.mul (.var 0) (.var 0))) (.mul (.mul (.lit 3) (.var 0)) (.var 1))) (.mul (.var 1) (.var 1)))
          (.add (.add (.mul (.lit 29) (.mul (.var 0) (.var 0))) (.mul (.lit 3) (.mul (.sub (.var 0) (.var 1)) (.var 0)))) (.mul (.var 1) (.var 1)))
          rfl
      rw [he]
      exact Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) hp) (Int.mul_nonneg (by decide) hh)) hq
    have hx := Int.mul_nonneg (Int.le_of_lt hb) h0
    have hd : 3 * a * (32 * a ^ 2) - (3 * a - b) * (32 * a ^ 2 + b ^ 2) = b * (32 * a ^ 2 - 3 * a * b + b ^ 2) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      let e : Nat → Int := fun | 0 => a | _ => b
      exact ipEq e
        (.sub (.mul (.mul (.lit 3) (.var 0)) (.mul (.lit 32) (.mul (.var 0) (.var 0))))
              (.mul (.sub (.mul (.lit 3) (.var 0)) (.var 1)) (.add (.mul (.lit 32) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))))
        (.mul (.var 1) (.add (.sub (.mul (.lit 32) (.mul (.var 0) (.var 0))) (.mul (.mul (.lit 3) (.var 0)) (.var 1))) (.mul (.var 1) (.var 1))))
        rfl
    omega

/-- Homogenized Laguerre certificate, with t=x/y. -/
theorem quintic (x y : Int) :
    4 * (4*x^2 - 39*x*y + 33*y^2)^2 * (x+7*y) =
    28638 * (y-x)^2 * y^3 + 1365 * (y-2*x)*y^4
    - 2868 * (y^2-4*x*y+2*x^2)*y^3
    + 1199 * (3*y^3-18*x*y^2+18*x^2*y-4*x^3)*y^2
    - (240*y^5-2400*x*y^4+4800*x^2*y^3-3200*x^3*y^2+800*x^4*y-64*x^5) := by
  let e : Nat → Int := fun | 0 => x | _ => y
  have hsq : (4 * x ^ 2 - 39 * x * y + 33 * y ^ 2) ^ 2 =
      16 * x ^ 4 - 312 * x ^ 3 * y + 1785 * x ^ 2 * y ^ 2 - 2574 * x * y ^ 3 + 1089 * y ^ 4 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    exact ipEq e
      (.mul (.add (.sub (.mul (.lit 4) (.mul (.var 0) (.var 0))) (.mul (.mul (.lit 39) (.var 0)) (.var 1))) (.mul (.lit 33) (.mul (.var 1) (.var 1))))
            (.add (.sub (.mul (.lit 4) (.mul (.var 0) (.var 0))) (.mul (.mul (.lit 39) (.var 0)) (.var 1))) (.mul (.lit 33) (.mul (.var 1) (.var 1)))))
      (.add (.sub (.add (.sub (.mul (.lit 16) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)))
                              (.mul (.mul (.lit 312) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.var 1)))
                        (.mul (.mul (.lit 1785) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1))))
                  (.mul (.mul (.lit 2574) (.var 0)) (.mul (.mul (.var 1) (.var 1)) (.var 1))))
            (.mul (.lit 1089) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1))))
      rfl
  rw [hsq]
  have hL : 4 * (16 * x ^ 4 - 312 * x ^ 3 * y + 1785 * x ^ 2 * y ^ 2 - 2574 * x * y ^ 3 + 1089 * y ^ 4) * (x + 7 * y) =
      (64) * (x * (x * (x * (x * x)))) + (-800) * (x * (x * (x * (x * y)))) + (-1596) * (x * (x * (x * (y * y)))) + (39684) * (x * (x * (y * (y * y)))) + (-67716) * (x * (y * (y * (y * y)))) + (30492) * (y * (y * (y * (y * y)))) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    have h1 := ipEq e
      (.mul (.mul (.lit 4)
        (.add (.sub (.add (.sub (.mul (.lit 16) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)))
                                (.mul (.mul (.lit 312) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.var 1)))
                          (.mul (.mul (.lit 1785) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1))))
                    (.mul (.mul (.lit 2574) (.var 0)) (.mul (.mul (.var 1) (.var 1)) (.var 1))))
              (.mul (.lit 1089) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)))))
        (.add (.var 0) (.mul (.lit 7) (.var 1))))
      (.add (.add (.add (.add (.add
        (.mul (.lit 64) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 0))))))
        (.mul (.lit (-800)) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 1)))))))
        (.mul (.lit (-1596)) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.mul (.var 1) (.var 1)))))))
        (.mul (.lit 39684) (.mul (.var 0) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.var 1)))))))
        (.mul (.lit (-67716)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.var 1)))))))
        (.mul (.lit 30492) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.var 1)))))))
      rfl
    exact h1
  have hR : 28638 * (y-x)^2 * y^3 + 1365 * (y-2*x)*y^4
      - 2868 * (y^2-4*x*y+2*x^2)*y^3
      + 1199 * (3*y^3-18*x*y^2+18*x^2*y-4*x^3)*y^2
      - (240*y^5-2400*x*y^4+4800*x^2*y^3-3200*x^3*y^2+800*x^4*y-64*x^5) =
      (64) * (x * (x * (x * (x * x)))) + (-800) * (x * (x * (x * (x * y)))) + (-1596) * (x * (x * (x * (y * y)))) + (39684) * (x * (x * (y * (y * y)))) + (-67716) * (x * (y * (y * (y * y)))) + (30492) * (y * (y * (y * (y * y)))) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    have h1 := ipEq e
      (.sub (.add (.sub (.add
        (.mul (.mul (.lit 28638) (.mul (.sub (.var 1) (.var 0)) (.sub (.var 1) (.var 0)))) (.mul (.mul (.var 1) (.var 1)) (.var 1)))
        (.mul (.mul (.lit 1365) (.sub (.var 1) (.mul (.lit 2) (.var 0)))) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1))))
        (.mul (.mul (.lit 2868) (.add (.sub (.mul (.var 1) (.var 1)) (.mul (.mul (.lit 4) (.var 0)) (.var 1))) (.mul (.lit 2) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 1) (.var 1)) (.var 1))))
        (.mul (.mul (.lit 1199) (.sub (.add (.sub (.mul (.lit 3) (.mul (.mul (.var 1) (.var 1)) (.var 1)))
                                                  (.mul (.mul (.lit 18) (.var 0)) (.mul (.var 1) (.var 1))))
                                            (.mul (.mul (.lit 18) (.mul (.var 0) (.var 0))) (.var 1)))
                                      (.mul (.lit 4) (.mul (.mul (.var 0) (.var 0)) (.var 0))))) (.mul (.var 1) (.var 1))))
        (.sub (.add (.sub (.add (.sub
          (.mul (.lit 240) (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 1)))
          (.mul (.mul (.lit 2400) (.var 0)) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1))))
          (.mul (.mul (.lit 4800) (.mul (.var 0) (.var 0))) (.mul (.mul (.var 1) (.var 1)) (.var 1))))
          (.mul (.mul (.lit 3200) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.mul (.var 1) (.var 1))))
          (.mul (.mul (.lit 800) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))) (.var 1)))
          (.mul (.lit 64) (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)))))
      (.add (.add (.add (.add (.add
        (.mul (.lit 64) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 0))))))
        (.mul (.lit (-800)) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 1)))))))
        (.mul (.lit (-1596)) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.mul (.var 1) (.var 1)))))))
        (.mul (.lit 39684) (.mul (.var 0) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.var 1)))))))
        (.mul (.lit (-67716)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.var 1)))))))
        (.mul (.lit 30492) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.var 1)))))))
      rfl
    exact h1
  rw [hL, hR]

theorem quintic_pos (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ 4 * (4*x^2 - 39*x*y + 33*y^2)^2 * (x+7*y) :=
  Int.mul_nonneg (Int.mul_nonneg (by decide)
    (by rw [Int.pow_succ, Int.pow_one]; exact square_nonnegative _)) (by omega)

theorem power_budget (s : Nat) :
    512 * (2:Nat)^(3*s) * 2^s < 2^(128*(1+s)) := by
  change 2^9 * 2^(3*s) * 2^s < 2^(128*(1+s))
  rw [← Nat.pow_add, ← Nat.pow_add]
  have hlt : 9 + 3 * s + s < 128 * (1 + s) := by omega
  have hpow : ∀ a b : Nat, a < b → 2 ^ a < 2 ^ b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hab)
    have hd : 0 < d := by omega
    rw [Nat.pow_add]
    have h2 : 1 < 2 ^ d := by
      clear hab hlt
      induction d with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => decide
        | succ m =>
          have := ih (Nat.succ_pos m)
          rw [Nat.pow_succ]; omega
    have h1 : 0 < 2 ^ a := Nat.two_pow_pos a
    calc 2 ^ a = 2 ^ a * 1 := (Nat.mul_one _).symm
      _ < 2 ^ a * 2 ^ d := Nat.mul_lt_mul_of_pos_left h2 h1
  exact hpow _ _ hlt

/-- For each real coordinate of the local Gram matrix (and the trace),
averaging over two independent translates gives this square estimate.
The shift maps need only preserve the sum of that coordinate. -/
theorem independent_shifts (n r : Nat) (f w : Nat → Int) (T : Nat → Nat → Nat)
    (inv : ∀ i, i < r → sum n (fun x => f (T i x)) = sum n f) :
    (sum r w * sum n f)^2 ≤ (n:Int) *
      sum n (fun x => sum r (fun i => sum r (fun j =>
        (w i * f (T i x)) * (w j * f (T j x))))) := by
  let g (x : Nat) := sum r (fun i => w i * f (T i x))
  have hs : sum n g = sum r w * sum n f := by
    unfold g
    rw [sum_swap, ← sum_mul_right]
    apply sum_congr
    intro i hi
    rw [sum_mul_left, inv i hi]
  have h := trace_bound n g
  rw [hs] at h
  simp only [sum_mul_left, sum_mul_right]
  rw [Int.pow_succ, Int.pow_one]
  exact h

theorem gamma_left (m G T D : Int)
    (hrec : (m+1)*G - T ≤ G) (hdiv : T + 2*G = D) :
    (m+2)*G ≤ D := by
  rw [Int.add_mul, Int.one_mul] at hrec
  rw [Int.add_mul]
  omega

/-- Substitution L=M d in the sufficient condition after scaling. -/
theorem gamma_size (M L : Int) (hm : 1 ≤ M)
    (hs : 256*M ≤ L^2) : M+1 ≤ (L-2)*(L-1) := by
  have hh := square_nonnegative (L-3)
  have he : (L - 2) * (L - 1) = L * L - 3 * L + 2 := by
    let e : Nat → Int := fun _ => L
    exact ipEq e
      (.mul (.sub (.var 0) (.lit 2)) (.sub (.var 0) (.lit 1)))
      (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.lit 3) (.var 0))) (.lit 2))
      rfl
  have hl2 : L ^ 2 = L * L := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [hl2] at hs
  have hsq : (L - 3) * (L - 3) = L * L - 6 * L + 9 := by
    let e : Nat → Int := fun _ => L
    exact ipEq e
      (.mul (.sub (.var 0) (.lit 3)) (.sub (.var 0) (.lit 3)))
      (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.lit 6) (.var 0))) (.lit 9))
      rfl
  omega

/-- Denominator of d, and a sufficient threshold for M=2n. -/
def denom (s : Nat) := 8 * 4^s
def cutoff (s : Nat) := 16384 * 16^s * (s+1)

theorem scale_budget (s : Nat) : 256 * (s+1) * (denom s)^2 = cutoff s := by
  unfold denom cutoff
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm s 2, Nat.pow_mul]
  change 256 * (s+1) * (64 * 16^s) = 16384 * 16^s * (s+1)
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem sqrt_budget (s : Nat) : cutoff s ≤ (128 * 2^(3*s))^2 := by
  have h : s+1 ≤ 4^s := by
    induction s with
    | zero => decide
    | succ s ih => rw [Nat.pow_succ]; omega
  unfold cutoff
  have he : (128 * 2^(3*s))^2 = 16384 * 16^s * 4^s := by
    rw [Nat.mul_pow, ← Nat.pow_mul, show 3*s*2 = 6*s by omega, Nat.pow_mul]
    rw [Nat.mul_assoc 16384, ← Nat.mul_pow]
  rw [he]
  exact Nat.mul_le_mul_left _ h

end Landau
