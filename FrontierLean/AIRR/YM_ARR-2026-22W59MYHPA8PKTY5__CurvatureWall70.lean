-- Constructive Lean 4.36.0 port (TEP-BUILDER v2) of ARR-2026-22W59MYHPA8PKTY5 (src/lean/Basic.lean).
-- Tactic-only changes replace Classical.choice-emitting tactics (grind/omega-on-iff/simp) with pure-Init
-- IntPoly reflection (rfl, 0 Classical.choice); all theorem statements and types preserved verbatim.

namespace M4P70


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


private theorem star_sum_eq (p q : Nat) :
    6 * (p * q) + 6 * (p * p) + (4 * (p * q) + 6 * (p * p)) = 10 * (p * q) + 12 * (p * p) := by
  calc 6 * (p * q) + 6 * (p * p) + (4 * (p * q) + 6 * (p * p))
      = (6 * (p * q) + 4 * (p * q)) + (6 * (p * p) + 6 * (p * p)) := by
        rw [Nat.add_assoc, Nat.add_left_comm (6 * (p * p)), ← Nat.add_assoc]
    _ = (6 + 4) * (p * q) + (6 + 6) * (p * p) := by rw [Nat.add_mul, Nat.add_mul]
    _ = 10 * (p * q) + 12 * (p * p) := rfl

theorem star_iff (p q : Nat) :
    (4 * (p * q) + 6 * (p * p) < q * q ∧
      6 * (p * q) + 6 * (p * p) < q * q - (4 * (p * q) + 6 * (p * p))) ↔
    10 * (p * q) + 12 * (p * p) < q * q := by
  constructor
  · rintro ⟨_, h2⟩
    have h3 : 6 * (p * q) + 6 * (p * p) + (4 * (p * q) + 6 * (p * p)) < q * q := Nat.lt_sub_iff_add_lt.mp h2
    rwa [star_sum_eq] at h3
  · intro h
    have h3 : 6 * (p * q) + 6 * (p * p) + (4 * (p * q) + 6 * (p * p)) < q * q := by rwa [star_sum_eq]
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h3, Nat.lt_sub_iff_add_lt.mpr h3⟩

def iter {α : Type} (f : α → α) (x : α) : Nat → α
  | 0 => x
  | n + 1 => f (iter f x n)

theorem iter_bound {α : Type} (le : α → α → Prop) (trans : ∀ a b c, le a b → le b c → le a c)
    (f : α → α) (mono : ∀ a b, le a b → le (f a) (f b)) (s x : α) (h0 : le s x) (h1 : le s (f s)) :
    ∀ n, le s (iter f x n)
  | 0 => h0
  | n + 1 => trans _ _ _ h1 (mono _ _ (iter_bound le trans f mono s x h0 h1 n))

theorem central_sup (s t a : Int) : (s + a * t) ^ 2 ≤ (1 + a ^ 2) * (s ^ 2 + t ^ 2) := by
  have hp : ∀ z : Int, z ^ 2 = z * z := fun z => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [hp, hp, hp, hp]
  have h : (1 + a * a) * (s * s + t * t) - (s + a * t) * (s + a * t) = (a * s - t) * (a * s - t) :=
    ipEq (fun __idx => match __idx with | 0 => s | 1 => t | _ => a) (.sub (.mul (.add (.lit 1) (.mul (.var 2) (.var 2))) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (.mul (.add (.var 0) (.mul (.var 2) (.var 1))) (.add (.var 0) (.mul (.var 2) (.var 1))))) (.mul (.sub (.mul (.var 2) (.var 0)) (.var 1)) (.sub (.mul (.var 2) (.var 0)) (.var 1))) rfl
  have h2 : 0 ≤ (a * s - t) * (a * s - t) := by
    rcases Int.le_total 0 (a * s - t) with h0 | h0
    · exact Int.mul_nonneg h0 h0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h0 h0
  omega

def sums : List (Int × Int) → Int × Int × Int
  | [] => (0, 0, 0)
  | (x, y) :: t => (x + (sums t).1, y + (sums t).2.1, x * y + (sums t).2.2)

theorem sums_bounds (q : Int) (hq : 0 ≤ q) : ∀ l : List (Int × Int),
    (∀ e ∈ l, 0 ≤ e.1 ∧ e.1 ≤ q ∧ 0 ≤ e.2 ∧ e.2 ≤ q) →
    0 ≤ (sums l).1 ∧ 0 ≤ (sums l).2.1 ∧ 0 ≤ (sums l).2.2 ∧
    (sums l).2.2 ≤ q * (sums l).1 ∧ (sums l).2.2 ≤ q * (sums l).2.1 ∧
    q * ((sums l).1 + (sums l).2.1) - l.length * (q * q) ≤ (sums l).2.2
  | [], _ => by
    change 0 ≤ (0 : Int) ∧ 0 ≤ (0 : Int) ∧ 0 ≤ (0 : Int) ∧ 0 ≤ q * 0 ∧ 0 ≤ q * 0 ∧ q * (0 + 0) - 0 * (q * q) ≤ 0
    rw [Int.mul_zero, Int.add_zero, Int.mul_zero, Int.zero_mul, Int.sub_self]
    exact ⟨Int.le_refl 0, Int.le_refl 0, Int.le_refl 0, Int.le_refl 0, Int.le_refl 0, Int.le_refl 0⟩
  | (x, y) :: t, h => by
    have ih := sums_bounds q hq t (fun e he => h e (List.mem_cons_of_mem _ he))
    obtain ⟨hx0, hx1, hy0, hy1⟩ := h (x, y) (List.mem_cons_self ..)
    have a1 : 0 ≤ x * y := Int.mul_nonneg hx0 hy0
    have a2 : 0 ≤ x * (q - y) := Int.mul_nonneg hx0 (by omega)
    have a3 : 0 ≤ (q - x) * y := Int.mul_nonneg (by omega) hy0
    have a4 : 0 ≤ (q - x) * (q - y) := Int.mul_nonneg (by omega) (by omega)
    change 0 ≤ x + (sums t).1 ∧ 0 ≤ y + (sums t).2.1 ∧ 0 ≤ x * y + (sums t).2.2 ∧
      x * y + (sums t).2.2 ≤ q * (x + (sums t).1) ∧
      x * y + (sums t).2.2 ≤ q * (y + (sums t).2.1) ∧
      q * ((x + (sums t).1) + (y + (sums t).2.1)) - ((t.length + 1 : Nat) : Int) * (q * q) ≤ x * y + (sums t).2.2
    rw [Int.mul_sub, Int.mul_comm x q] at a2
    rw [Int.sub_mul] at a3
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_add]
    have ea4 : (q - x) * (q - y) = q * q - q * x - q * y + x * y :=
      ipEq (fun __idx => match __idx with | 0 => q | 1 => x | _ => y) (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 2))) (.add (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 2))) (.mul (.var 1) (.var 2))) rfl
    rw [ea4] at a4
    have hqst : q * (sums t).1 + q * (sums t).2.1 - (t.length : Int) * (q * q) ≤ (sums t).2.2 := by
      have := ih.2.2.2.2.2; rw [Int.mul_add] at this; exact this
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
    · have := ih.2.2.2.1; omega
    · have := ih.2.2.2.2.1; omega
    · rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega

theorem sums_le (q : Int) : ∀ l : List (Int × Int),
    (∀ e ∈ l, 0 ≤ e.1 ∧ e.1 ≤ q ∧ 0 ≤ e.2 ∧ e.2 ≤ q) →
    (sums l).1 ≤ l.length * q ∧ (sums l).2.1 ≤ l.length * q
  | [], _ => by
    change (0 : Int) ≤ 0 * q ∧ (0 : Int) ≤ 0 * q
    rw [Int.zero_mul]; exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | (x, y) :: t, h => by
    have ih := sums_le q t (fun e he => h e (List.mem_cons_of_mem _ he))
    obtain ⟨_, hx1, _, hy1⟩ := h (x, y) (List.mem_cons_self ..)
    change x + (sums t).1 ≤ ((t.length + 1 : Nat) : Int) * q ∧
      y + (sums t).2.1 ≤ ((t.length + 1 : Nat) : Int) * q
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    exact ⟨by omega, by omega⟩

theorem sq_nonneg' (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem spread_upper (p r L S T nP : Int) (hp : 0 ≤ p) (hr : 0 ≤ r) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (h1 : nP ≤ L * S) (h2 : nP ≤ L * T) :
    4 * p * (r * nP - p * (S * T)) ≤ r * r * (L * L) := by
  have key : ∀ A B : Int, 0 ≤ A → A ≤ B → nP ≤ L * A →
      4 * p * (r * nP - p * (A * B)) ≤ r * r * (L * L) := by
    intro A B hA hAB hP
    have e1 : 0 ≤ (p * r) * (L * A - nP) := Int.mul_nonneg (Int.mul_nonneg hp hr) (by omega)
    have e2 : 0 ≤ (p * p) * (A * (B - A)) :=
      Int.mul_nonneg (Int.mul_nonneg hp hp) (Int.mul_nonneg hA (by omega))
    have e3 := sq_nonneg' (r * L - 2 * p * A)
    have id : r * r * (L * L) - 4 * p * (r * nP - p * (A * B)) =
        4 * ((p * r) * (L * A - nP)) + 4 * ((p * p) * (A * (B - A))) + (r * L - 2 * p * A) * (r * L - 2 * p * A) :=
      ipEq (fun __idx => match __idx with | 0 => p | 1 => r | 2 => L | 3 => A | 4 => B | _ => nP) (.sub (.mul (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))) (.mul (.mul (.lit 4) (.var 0)) (.sub (.mul (.var 1) (.var 5)) (.mul (.var 0) (.mul (.var 3) (.var 4)))))) (.add (.add (.mul (.lit 4) (.mul (.mul (.var 0) (.var 1)) (.sub (.mul (.var 2) (.var 3)) (.var 5)))) (.mul (.lit 4) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 3) (.sub (.var 4) (.var 3)))))) (.mul (.sub (.mul (.var 1) (.var 2)) (.mul (.mul (.lit 2) (.var 0)) (.var 3))) (.sub (.mul (.var 1) (.var 2)) (.mul (.mul (.lit 2) (.var 0)) (.var 3))))) rfl
    omega
  rcases Int.le_total S T with h | h
  · exact key S T hS h h1
  · have := key T S hT h h2
    rwa [Int.mul_comm T S] at this

theorem spread_lower (p r L S T nP : Int) (hp : 0 ≤ p) (hr : 0 ≤ r) (hc : 3 * p ≤ 4 * r) (hL : 0 ≤ L)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hS1 : S ≤ L) (hT1 : T ≤ L)
    (h0 : 0 ≤ nP) (h1 : L * (S + T) - L * L ≤ nP) :
    4 * (p * (S * T) - r * nP) ≤ p * (L * L) := by
  have e1 : 0 ≤ p * ((S - T) * (S - T)) := Int.mul_nonneg hp (sq_nonneg' _)
  rcases Int.le_total (S + T) L with h | h
  · have e2 : 0 ≤ p * ((L - (S + T)) * (L + (S + T))) :=
      Int.mul_nonneg hp (Int.mul_nonneg (by omega) (by omega))
    have e3 : 0 ≤ r * nP := Int.mul_nonneg hr h0
    have id : p * (L * L) - 4 * (p * (S * T) - r * nP) =
        p * ((S - T) * (S - T)) + p * ((L - (S + T)) * (L + (S + T))) + 4 * (r * nP) :=
      ipEq (fun __idx => match __idx with | 0 => p | 1 => r | 2 => L | 3 => S | 4 => T | _ => nP) (.sub (.mul (.var 0) (.mul (.var 2) (.var 2))) (.mul (.lit 4) (.sub (.mul (.var 0) (.mul (.var 3) (.var 4))) (.mul (.var 1) (.var 5))))) (.add (.add (.mul (.var 0) (.mul (.sub (.var 3) (.var 4)) (.sub (.var 3) (.var 4)))) (.mul (.var 0) (.mul (.sub (.var 2) (.add (.var 3) (.var 4))) (.add (.var 2) (.add (.var 3) (.var 4)))))) (.mul (.lit 4) (.mul (.var 1) (.var 5)))) rfl
    omega
  · have e2 : 0 ≤ r * (nP - (L * (S + T) - L * L)) := Int.mul_nonneg hr (by omega)
    have e3 : 0 ≤ (S + T - L) * (L * (4 * r - 3 * p)) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg hL (by omega))
    have e4 : 0 ≤ (S + T - L) * (p * (2 * L - (S + T))) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg hp (by omega))
    have id : p * (L * L) - 4 * (p * (S * T) - r * nP) =
        p * ((S - T) * (S - T)) + 4 * (r * (nP - (L * (S + T) - L * L))) +
        (S + T - L) * (L * (4 * r - 3 * p)) + (S + T - L) * (p * (2 * L - (S + T))) :=
      ipEq (fun __idx => match __idx with | 0 => p | 1 => r | 2 => L | 3 => S | 4 => T | _ => nP) (.sub (.mul (.var 0) (.mul (.var 2) (.var 2))) (.mul (.lit 4) (.sub (.mul (.var 0) (.mul (.var 3) (.var 4))) (.mul (.var 1) (.var 5))))) (.add (.add (.add (.mul (.var 0) (.mul (.sub (.var 3) (.var 4)) (.sub (.var 3) (.var 4)))) (.mul (.lit 4) (.mul (.var 1) (.sub (.var 5) (.sub (.mul (.var 2) (.add (.var 3) (.var 4))) (.mul (.var 2) (.var 2))))))) (.mul (.sub (.add (.var 3) (.var 4)) (.var 2)) (.mul (.var 2) (.sub (.mul (.lit 4) (.var 1)) (.mul (.lit 3) (.var 0)))))) (.mul (.sub (.add (.var 3) (.var 4)) (.var 2)) (.mul (.var 0) (.sub (.mul (.lit 2) (.var 2)) (.add (.var 3) (.var 4)))))) rfl
    omega

theorem frob_spread (p r a b : Int) : 4 * p * (r * (a * b) - p * (a * a)) ≤ r * r * (b * b) := by
  have e := sq_nonneg' (r * b - 2 * p * a)
  have id : r * r * (b * b) - 4 * p * (r * (a * b) - p * (a * a)) = (r * b - 2 * p * a) * (r * b - 2 * p * a) :=
    ipEq (fun __idx => match __idx with | 0 => p | 1 => r | 2 => a | _ => b) (.sub (.mul (.mul (.var 1) (.var 1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.lit 4) (.var 0)) (.sub (.mul (.var 1) (.mul (.var 2) (.var 3))) (.mul (.var 0) (.mul (.var 2) (.var 2)))))) (.mul (.sub (.mul (.var 1) (.var 3)) (.mul (.mul (.lit 2) (.var 0)) (.var 2))) (.sub (.mul (.var 1) (.var 3)) (.mul (.mul (.lit 2) (.var 0)) (.var 2)))) rfl
  omega

theorem list_spread (p r q : Int) (hp : 0 ≤ p) (hr : 0 ≤ r) (hc : 3 * p ≤ 4 * r) (hq : 0 ≤ q)
    (l : List (Int × Int)) (h : ∀ e ∈ l, 0 ≤ e.1 ∧ e.1 ≤ q ∧ 0 ≤ e.2 ∧ e.2 ≤ q) :
    4 * p * (r * (l.length * (sums l).2.2) - p * ((sums l).1 * (sums l).2.1))
        ≤ r * r * ((l.length * q) * (l.length * q)) ∧
    4 * (p * ((sums l).1 * (sums l).2.1) - r * (l.length * (sums l).2.2))
        ≤ p * ((l.length * q) * (l.length * q)) := by
  obtain ⟨s0, t0, p0, p1, p2, p3⟩ := sums_bounds q hq l h
  obtain ⟨hS, hT⟩ := sums_le q l h
  have key : ∀ (n S T P : Int), 0 ≤ n → 0 ≤ S → 0 ≤ T → 0 ≤ P →
      P ≤ q * S → P ≤ q * T → q * (S + T) - n * (q * q) ≤ P → S ≤ n * q → T ≤ n * q →
      4 * p * (r * (n * P) - p * (S * T)) ≤ r * r * ((n * q) * (n * q)) ∧
      4 * (p * (S * T) - r * (n * P)) ≤ p * ((n * q) * (n * q)) := by
    intro n S T P hn hs0 ht0 hp0 hp1 hp2 hp3 hSn hTn
    have hu1 : n * P ≤ (n * q) * S := by
      have u1 := Int.mul_nonneg hn (Int.sub_nonneg_of_le hp1)
      have id : (n * q) * S - n * P = n * (q * S - P) :=
        ipEq (fun __idx => match __idx with | 0 => n | 1 => q | 2 => S | _ => P) (.sub (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.var 3))) (.mul (.var 0) (.sub (.mul (.var 1) (.var 2)) (.var 3))) rfl
      omega
    have hu2 : n * P ≤ (n * q) * T := by
      have u2 := Int.mul_nonneg hn (Int.sub_nonneg_of_le hp2)
      have id : (n * q) * T - n * P = n * (q * T - P) :=
        ipEq (fun __idx => match __idx with | 0 => n | 1 => q | 2 => T | _ => P) (.sub (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.var 3))) (.mul (.var 0) (.sub (.mul (.var 1) (.var 2)) (.var 3))) rfl
      omega
    have hu3 : (n * q) * (S + T) - (n * q) * (n * q) ≤ n * P := by
      have u3 := Int.mul_nonneg hn (Int.sub_nonneg_of_le hp3)
      have id : n * P - ((n * q) * (S + T) - (n * q) * (n * q)) = n * (P - (q * (S + T) - n * (q * q))) :=
        ipEq (fun __idx => match __idx with | 0 => n | 1 => q | 2 => S | 3 => T | _ => P) (.sub (.mul (.var 0) (.var 4)) (.sub (.mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))) (.mul (.var 0) (.sub (.var 4) (.sub (.mul (.var 1) (.add (.var 2) (.var 3))) (.mul (.var 0) (.mul (.var 1) (.var 1)))))) rfl
      omega
    constructor
    · exact spread_upper p r _ _ _ _ hp hr hs0 ht0 hu1 hu2
    · exact spread_lower p r _ _ _ _ hp hr hc (Int.mul_nonneg hn hq) hs0 ht0 hSn hTn (Int.mul_nonneg hn hp0) hu3
  exact key l.length (sums l).1 (sums l).2.1 (sums l).2.2 (Int.natCast_nonneg _) s0 t0 p0 p1 p2 p3 hS hT

theorem exists_max_ratio (x X : Nat → Int) (hX : ∀ i, 0 < X i) :
    ∀ n : Nat, ∃ i, i ≤ n ∧ ∀ j, j ≤ n → x j * X i ≤ x i * X j
  | 0 => ⟨0, Nat.le_refl 0, fun j hj => by
      have : j = 0 := by omega
      subst this; exact Int.le_refl _⟩
  | n + 1 => by
    obtain ⟨i, hi, h⟩ := exists_max_ratio x X hX n
    rcases Int.le_total (x (n + 1) * X i) (x i * X (n + 1)) with c | c
    · refine ⟨i, by omega, fun j hj => ?_⟩
      rcases Nat.lt_or_ge n j with g | g
      · have : j = n + 1 := by omega
        subst this; exact c
      · exact h j g
    · refine ⟨n + 1, Nat.le_refl _, fun j hj => ?_⟩
      rcases Nat.lt_or_ge n j with g | g
      · have : j = n + 1 := by omega
        subst this; exact Int.le_refl _
      · have e1 := Int.mul_le_mul_of_nonneg_right (h j g) (Int.le_of_lt (hX (n + 1)))
        have e2 := Int.mul_le_mul_of_nonneg_right c (Int.le_of_lt (hX j))
        apply Int.le_of_mul_le_mul_right _ (hX i)
        have l1 : (x j * X i) * X (n + 1) = (x j * X (n + 1)) * X i := Int.mul_right_comm _ _ _
        have r1 : (x i * X j) * X (n + 1) = (x i * X (n + 1)) * X j := Int.mul_right_comm _ _ _
        have r2 : (x (n + 1) * X i) * X j = (x (n + 1) * X j) * X i := Int.mul_right_comm _ _ _
        rw [l1, r1] at e1
        rw [r2] at e2
        exact Int.le_trans e1 e2

theorem super_bound (n : Nat) (D x X : Nat → Int) (F : (Nat → Int) → Nat → Int) (hX : ∀ i, 0 < X i)
    (sub : ∀ i, i ≤ n → (∀ j, j ≤ n → x j * X i ≤ x i * X j) → X i ≤ x i → F x i * X i ≤ x i * F X i)
    (h1 : ∀ i, i ≤ n → D i * x i ≤ F x i) (h2 : ∀ i, i ≤ n → F X i < D i * X i) :
    ∀ i, i ≤ n → x i ≤ X i := by
  obtain ⟨m, hm, h⟩ := exists_max_ratio x X hX n
  rcases Int.lt_or_le (X m) (x m) with c | c
  · exfalso
    have p : 0 < x m := Int.lt_trans (hX m) c
    have e1 := Int.mul_le_mul_of_nonneg_right (h1 m hm) (Int.le_of_lt (hX m))
    have e2 := sub m hm h (Int.le_of_lt c)
    have e3 := Int.mul_lt_mul_of_pos_left (h2 m hm) p
    have idL : (D m * x m) * X m = x m * (D m * X m) := by
      rw [Int.mul_comm (D m) (x m), Int.mul_assoc]
    rw [idL] at e1
    have hlt := Int.lt_of_le_of_lt (Int.le_trans e1 e2) e3
    exact Int.lt_irrefl _ hlt
  · intro i hi
    have e1 := h i hi
    have e2 := Int.mul_le_mul_of_nonneg_right c (Int.le_of_lt (hX i))
    rw [Int.mul_comm (X m) (X i)] at e2
    apply Int.le_of_mul_le_mul_right _ (hX m)
    exact Int.le_trans e1 e2

def sumTo (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n + 1 => sumTo f n + f (n + 1)

theorem sumTo_scale (o x X : Nat → Int) (a b : Int) (ho : ∀ j, 0 ≤ o j) :
    ∀ n : Nat, (∀ j, j ≤ n → x j * a ≤ b * X j) →
      sumTo (fun j => o j * x j) n * a ≤ b * sumTo (fun j => o j * X j) n
  | 0, h => by
    have e := Int.mul_le_mul_of_nonneg_left (h 0 (Nat.le_refl 0)) (ho 0)
    change (o 0 * x 0) * a ≤ b * (o 0 * X 0)
    rw [Int.mul_assoc, Int.mul_left_comm b (o 0) (X 0)]
    exact e
  | n + 1, h => by
    have ih := sumTo_scale o x X a b ho n (fun j hj => h j (by omega))
    have e := Int.mul_le_mul_of_nonneg_left (h (n + 1) (Nat.le_refl _)) (ho (n + 1))
    change (sumTo (fun j => o j * x j) n + o (n + 1) * x (n + 1)) * a ≤
      b * (sumTo (fun j => o j * X j) n + o (n + 1) * X (n + 1))
    rw [Int.add_mul, Int.mul_add, Int.mul_assoc (o (n + 1)), Int.mul_left_comm b (o (n + 1)) (X (n + 1))]
    exact Int.add_le_add ih e

theorem mmatrix_bound (n : Nat) (D b x X : Nat → Int) (O : Nat → Nat → Int) (hX : ∀ i, 0 < X i)
    (hO : ∀ i j, 0 ≤ O i j) (hb : ∀ i, 0 ≤ b i)
    (h1 : ∀ i, i ≤ n → D i * x i ≤ sumTo (fun j => O i j * x j) n + b i)
    (h2 : ∀ i, i ≤ n → sumTo (fun j => O i j * X j) n + b i < D i * X i) :
    ∀ i, i ≤ n → x i ≤ X i := by
  apply super_bound n D x X (fun y i => sumTo (fun j => O i j * y j) n + b i) hX _ h1 h2
  intro i _ h c
  have e1 := sumTo_scale (O i) x X (X i) (x i) (hO i) n h
  have e2 := Int.mul_le_mul_of_nonneg_left c (hb i)
  rw [Int.add_mul, Int.mul_add, Int.mul_comm (x i) (b i)]
  exact Int.add_le_add e1 e2

theorem mmatrix_needs_nonneg :
    ∃ D O b x X : Int, 0 < X ∧ 0 ≤ O ∧ D * x ≤ O * x + b ∧ O * X + b < D * X ∧ X < x :=
  ⟨1, 2, -3, 5, 2, by decide⟩

theorem split_cube (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) : 27 * (a * a * b) ≤ 4 * ((a + b) * (a + b) * (a + b)) := by
  have e := Int.mul_nonneg (sq_nonneg' (a - 2 * b)) (show 0 ≤ 4 * a + b by omega)
  have id : 4 * ((a + b) * (a + b) * (a + b)) - 27 * (a * a * b) = ((a - 2 * b) * (a - 2 * b)) * (4 * a + b) :=
    ipEq (fun __idx => match __idx with | 0 => a | _ => b) (.sub (.mul (.lit 4) (.mul (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.add (.var 0) (.var 1)))) (.mul (.lit 27) (.mul (.mul (.var 0) (.var 0)) (.var 1)))) (.mul (.mul (.sub (.var 0) (.mul (.lit 2) (.var 1))) (.sub (.var 0) (.mul (.lit 2) (.var 1)))) (.add (.mul (.lit 4) (.var 0)) (.var 1))) rfl
  omega

structure Row where
  D : Nat
  O : List (Nat × Nat)
  B : Nat

structure LinSys where
  rows : List Row
  X : List Nat

def dot (X : List Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (j, v) :: t => v * X.getD j 0 + dot X t

def Row.ok (X : List Nat) (r : Row) (x : Nat) : Bool :=
  Nat.blt (dot X r.O + r.B * 10 ^ 8) (r.D * x) && r.O.all (fun e => Nat.blt e.1 X.length)

def okAll (X : List Nat) : List Row → List Nat → Bool
  | [], [] => true
  | r :: rs, x :: xs => r.ok X x && okAll X rs xs
  | _, _ => false

def LinSys.ok (s : LinSys) : Bool := okAll s.X s.rows s.X

inductive Sym
  | u | ud | ed | e | hd
  deriving DecidableEq

open Sym

def cancel : List Sym → List Sym
  | ud :: u :: t => cancel t
  | a :: t => a :: cancel t
  | [] => []

def bpow : Nat → List Sym
  | 0 => []
  | n + 1 => u :: hd :: bpow n

def term (m j : Nat) : List Sym := e :: ud :: (bpow j ++ (u :: ed :: bpow (m - 1 - j)))

def target (m j : Nat) : List Sym :=
  if j = 0 then e :: ed :: bpow (m - 1) else e :: hd :: (bpow (j - 1) ++ (u :: ed :: bpow (m - 1 - j)))

def arcs (k a : Nat) : Nat :=
  ((List.range k).map fun i => ((List.range k).filter fun j =>
    Nat.blt i j && ((if i = 0 then j else k - (j - i)) == a)).length).foldl (· + ·) 0

end M4P70
