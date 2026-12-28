-- Constructive Lean 4.36.0 port (TEP-BUILDER v2) of ARR-2026-6P3ND99XHZ8X7VZB (versions/v2/src/lean/Vortex.lean).
-- Tactic-only changes replace Classical.choice-emitting tactics (grind/by_cases/simp) with pure-Init
-- IntPoly reflection (rfl) and Int.le_total/Decidable; all theorem statements and types preserved verbatim.

import Init

/-
Lluis Eriksson. Algebra for the planar type-I variational problem.
The list Cauchy inequality below is adapted from FamilyLean.Spectral.NeumannPolyaWin
(ARR-2026-4GVGBJCGVH83D9YE, MIT, commit 789e59fe351c48c879b914071f3484dce6317267),
itself adapted from QuantumInfo.ASMWProductRefute2 (ARR-2026-2Y1DWGTNGJ8VBBPR).
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Vortex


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


def sum1 : List Int -> Int
  | [] => 0
  | x :: xs => x + sum1 xs

def sum2 : List Int -> Int
  | [] => 0
  | x :: xs => x * x + sum2 xs

theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := by omega
    rw [← Int.neg_mul_neg a a]
    exact Int.mul_nonneg hneg hneg

theorem sum_diff_sq_nonneg (x : Int) :
    ∀ ys : List Int, 0 ≤ (ys.length : Int) * (x * x) - 2 * x * sum1 ys + sum2 ys := by
  intro ys
  induction ys with
  | nil =>
    change 0 ≤ (0 : Int) * (x * x) - 2 * x * 0 + 0
    rw [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero]
    exact Int.le_refl 0
  | cons y tail ih =>
    simp only [sum1, sum2, List.length_cons]
    have hlen : ((tail.length + 1 : Nat) : Int) = (tail.length : Int) + 1 := Int.natCast_succ tail.length
    rw [hlen, Int.add_mul, Int.mul_add]
    have hsq : 0 ≤ (x - y) * (x - y) := sq_nonneg_int (x - y)
    have hexp : (x - y) * (x - y) = x * x - 2 * x * y + y * y :=
      ipEq (fun __idx => match __idx with | 0 => x | _ => y) (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.mul (.lit 2) (.var 0)) (.var 1))) (.mul (.var 1) (.var 1))) rfl
    rw [hexp] at hsq
    have hsum : 0 ≤ ((tail.length : Int) * (x * x) - 2 * x * sum1 tail + sum2 tail) +
        (x * x - 2 * x * y + y * y) := Int.add_nonneg ih hsq
    have hm : (1 : Int) * (x * x) = x * x := Int.one_mul _
    rw [hm]; omega

theorem cauchy_schwarz_list :
    ∀ xs : List Int, sum1 xs * sum1 xs ≤ (xs.length : Int) * sum2 xs := by
  intro xs
  induction xs with
  | nil =>
    change 0 * 0 ≤ (0 : Int) * 0
    exact Int.le_refl 0
  | cons x tail ih =>
    simp only [sum1, sum2, List.length_cons]
    have hlen : ((tail.length + 1 : Nat) : Int) = (tail.length : Int) + 1 := Int.natCast_succ tail.length
    rw [hlen, Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
    have hdiff := sum_diff_sq_nonneg x tail
    have hcomm : sum1 tail * x = x * sum1 tail := Int.mul_comm _ _
    have h2 : 2 * x * sum1 tail = x * sum1 tail + x * sum1 tail := by
      clear ih hdiff; rw [Int.mul_assoc]; omega
    rw [hcomm]; rw [h2] at hdiff
    rw [Int.one_mul, Int.one_mul]
    have hnn1 : 0 ≤ (tail.length : Int) * sum2 tail - sum1 tail * sum1 tail := Int.sub_nonneg.mpr ih
    have hnn := Int.add_nonneg hnn1 hdiff
    omega

def loss : List (List Int) → Int
  | [] => 0
  | xs :: more => ((xs.length : Int) * sum2 xs - sum1 xs * sum1 xs) + loss more

theorem projection_nonneg : ∀ blocks : List (List Int), 0 ≤ loss blocks
  | [] => Int.le_refl _
  | xs :: more => Int.add_nonneg (Int.sub_nonneg.mpr (cauchy_schwarz_list xs))
      (projection_nonneg more)

theorem envelope_identity (x t y : Int) :
    t*(x*x+y*y) - x*(t*t+y*y) = (x-t)*(t*(x-t)+(t-y)*(t+y)) :=
  ipEq (fun __idx => match __idx with | 0 => x | 1 => t | _ => y) (.sub (.mul (.var 1) (.add (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))) (.mul (.sub (.var 0) (.var 1)) (.add (.mul (.var 1) (.sub (.var 0) (.var 1))) (.mul (.sub (.var 1) (.var 2)) (.add (.var 1) (.var 2))))) rfl

theorem active (x t y : Int) (hy : 0 ≤ y) (htp : 0 < t) (ht : y ≤ t) (hx : t ≤ x) :
    x*(t*t+y*y) ≤ t*(x*x+y*y) ∧
    (t*(x*x+y*y) = x*(t*t+y*y) → x = t) := by
  have hp : 0 ≤ (t-y)*(t+y) := Int.mul_nonneg (by omega) (by omega)
  have hn : 0 ≤ t*(x-t) := Int.mul_nonneg (by omega) (by omega)
  have hd := envelope_identity x t y
  have h := Int.mul_nonneg (show 0 ≤ x-t by omega) (Int.add_nonneg hn hp)
  constructor
  · omega
  · intro he
    cases Int.lt_or_eq_of_le hx with
    | inr hxt => exact hxt.symm
    | inl hlt =>
      have ht' := Int.mul_pos htp (show 0 < x-t by omega)
      have hpos := Int.mul_pos (show 0 < x-t by omega)
        (show 0 < t*(x-t)+(t-y)*(t+y) by omega)
      omega

theorem slack (x y : Int) : 2*x*y ≤ x*x+y*y := by
  have h := sq_nonneg_int (x-y)
  have e : (x-y)*(x-y) = x*x+y*y-2*x*y :=
    ipEq (fun __idx => match __idx with | 0 => x | _ => y) (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.mul (.lit 2) (.var 0)) (.var 1))) rfl
  omega

theorem transfer_multiplier {ι : Type} (v p b g : ι → Int)
    (hv : ∀ i, 0 ≤ v i) (hb : ∀ i, 0 ≤ b i)
    (hflat : ∀ i, v i = 0 → b i = 0) (occupied : ∃ i, 0 < v i)
    (transfer : ∀ i j, 0 < v i → p i + b i - g i ≤ p j + b j - g j) :
    ∃ c : Int, ∀ j, g j + c ≤ p j + b j ∧
     (0 < v j → g j + c = p j + b j) ∧ b j = max (g j + c - p j) 0 := by
  obtain ⟨i, hi⟩ := occupied
  refine ⟨p i + b i - g i, ?_⟩
  intro j
  have hj := transfer i j hi
  have hjb := hb j
  have hjv := hv j
  cases Int.lt_or_eq_of_le hjv with
  | inl pos =>
    have rev := transfer j i pos
    refine ⟨by omega, fun _ => by omega, by omega⟩
  | inr hz =>
    have flat := hflat j hz.symm
    refine ⟨by omega, fun hpos => by omega, by omega⟩

theorem dual_envelope (X Y B : Int) (hb : 0 ≤ B) :
    2*B*(X-Y)-B*B ≤ max (X-Y) 0 * max (X-Y) 0 ∧
    (2*B*(X-Y)-B*B = max (X-Y) 0 * max (X-Y) 0 ↔ B = max (X-Y) 0) := by
  cases Int.le_total Y X with
  | inl h =>
    have hm : max (X-Y) 0 = X-Y := by omega
    rw [hm]
    have he : (X-Y)*(X-Y) - (2*B*(X-Y)-B*B) = (X-Y-B)*(X-Y-B) :=
      ipEq (fun __idx => match __idx with | 0 => X | 1 => Y | _ => B) (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.mul (.lit 2) (.var 2)) (.sub (.var 0) (.var 1))) (.mul (.var 2) (.var 2)))) (.mul (.sub (.sub (.var 0) (.var 1)) (.var 2)) (.sub (.sub (.var 0) (.var 1)) (.var 2))) rfl
    have hs := sq_nonneg_int (X-Y-B)
    constructor
    · omega
    · constructor
      · intro eq
        have h0 : (X-Y-B)*(X-Y-B) = 0 := by omega
        have hz := Int.mul_eq_zero.mp h0
        cases hz with | inl h' => omega | inr h' => omega
      · intro eq
        rw [eq]
        exact ipEq (fun __idx => match __idx with | 0 => X | _ => Y) (.sub (.mul (.mul (.lit 2) (.sub (.var 0) (.var 1))) (.sub (.var 0) (.var 1))) (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))) (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) rfl
  | inr h =>
    have hm : max (X-Y) 0 = 0 := by omega
    rw [hm, Int.zero_mul]
    cases Int.lt_or_eq_of_le hb with
    | inr h0 =>
      subst h0
      constructor
      · change 2 * 0 * (X - Y) - 0 * 0 ≤ 0; rw [Int.mul_zero, Int.zero_mul]; exact Int.le_refl 0
      · constructor
        · intro _; rfl
        · intro _; change 2 * 0 * (X - Y) - 0 * 0 = 0; rw [Int.mul_zero, Int.zero_mul]; rfl
    | inl hposB =>
      cases Int.lt_or_eq_of_le h with
      | inr hXY =>
        subst hXY
        have hs : 0 < B * B := Int.mul_pos hposB hposB
        have hz : 2 * B * (X - X) = 0 := by rw [Int.sub_self, Int.mul_zero]
        constructor
        · omega
        · constructor <;> intro hc <;> omega
      | inl hlt =>
        have hpos := Int.mul_pos (show 0 < 2*B by omega) (show 0 < Y-X by omega)
        have hs := sq_nonneg_int B
        have he : 2*B*(Y-X) = -(2*B*(X-Y)) :=
          ipEq (fun __idx => match __idx with | 0 => X | 1 => Y | _ => B) (.mul (.mul (.lit 2) (.var 2)) (.sub (.var 1) (.var 0))) (.neg (.mul (.mul (.lit 2) (.var 2)) (.sub (.var 0) (.var 1)))) rfl
        constructor
        · omega
        · constructor <;> intro hc <;> omega

theorem contact_obstruction (q l z p curvature : Int)
    (hlt : l < q) (hz : 0 < z) (hp : 0 < p)
    (he : curvature = l*z*p - q*z*p) : curvature < 0 := by
  have h := Int.mul_pos (Int.mul_pos (show 0 < q-l by omega) hz) hp
  have e : (q-l)*z*p = q*z*p-l*z*p :=
    ipEq (fun __idx => match __idx with | 0 => q | 1 => l | 2 => z | _ => p) (.mul (.mul (.sub (.var 0) (.var 1)) (.var 2)) (.var 3)) (.sub (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.mul (.mul (.var 1) (.var 2)) (.var 3))) rfl
  omega

theorem trial_clearance (n r t : Int) (hn : 1 ≤ n) (hr : 0 ≤ r) (ht : r ≤ t)
    (htp : 0 < t) :
    8*r*t*t < (t+r)*(8*n*t*t-2*r*t+r*r) := by
  have e : (t+r)*(8*n*t*t-2*r*t+r*r) - 8*r*t*t =
      (t+r)*(8*(n-1)*t*t + (t-r)*(t-r)) + (7*(t-r)+6*r)*t*t :=
    ipEq (fun __idx => match __idx with | 0 => n | 1 => r | _ => t) (.sub (.mul (.add (.var 2) (.var 1)) (.add (.sub (.mul (.mul (.mul (.lit 8) (.var 0)) (.var 2)) (.var 2)) (.mul (.mul (.lit 2) (.var 1)) (.var 2))) (.mul (.var 1) (.var 1)))) (.mul (.mul (.mul (.lit 8) (.var 1)) (.var 2)) (.var 2))) (.add (.mul (.add (.var 2) (.var 1)) (.add (.mul (.mul (.mul (.lit 8) (.sub (.var 0) (.lit 1))) (.var 2)) (.var 2)) (.mul (.sub (.var 2) (.var 1)) (.sub (.var 2) (.var 1))))) (.mul (.mul (.add (.mul (.lit 7) (.sub (.var 2) (.var 1))) (.mul (.lit 6) (.var 1))) (.var 2)) (.var 2))) rfl
  have h := Int.mul_nonneg (show 0 ≤ t+r by omega)
    (Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ 8*(n-1) by omega)
      (show 0 ≤ t by omega)) (show 0 ≤ t by omega)) (sq_nonneg_int (t-r)))
  have hp := Int.mul_pos (Int.mul_pos (show 0 < 7*(t-r)+6*r by omega) htp) htp
  omega

theorem lattice (z w p q : Int) (hz : z ≤ w) (hp : p ≤ q) (h : 0 ≤ p) :
    z*q*q + w*p*p ≤ z*p*p + w*q*q := by
  have he : z*p*p + w*q*q - (z*q*q + w*p*p) = (w-z)*(q-p)*(q+p) :=
    ipEq (fun __idx => match __idx with | 0 => z | 1 => w | 2 => p | _ => q) (.sub (.add (.mul (.mul (.var 0) (.var 2)) (.var 2)) (.mul (.mul (.var 1) (.var 3)) (.var 3))) (.add (.mul (.mul (.var 0) (.var 3)) (.var 3)) (.mul (.mul (.var 1) (.var 2)) (.var 2)))) (.mul (.mul (.sub (.var 1) (.var 0)) (.sub (.var 3) (.var 2))) (.add (.var 3) (.var 2))) rfl
  have hnn := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ w-z by omega)
     (show 0 ≤ q-p by omega)) (show 0 ≤ q+p by omega)
  omega

theorem scale_strict (n m x y : Int) (hn : 0 < n) (hm : n < m)
    (hy : 0 ≤ y) (ha : n*y < x) :
    n * (max (x-m*y) 0 * max (x-m*y) 0) < m * ((x-n*y)*(x-n*y)) := by
  have hmy := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hm) hy
  have hb : max (x-m*y) 0 ≤ x-n*y := by omega
  have hc : 0 ≤ max (x-m*y) 0 := by omega
  have hd : 0 < x-n*y := by omega
  have he := Int.le_trans (Int.mul_le_mul_of_nonneg_right hb hc)
    (Int.mul_le_mul_of_nonneg_left hb (Int.le_of_lt hd))
  exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hn))
    (Int.mul_lt_mul_of_pos_right hm (Int.mul_pos hd hd))

theorem interface_square (E B Q Z T : Int)
    (hb : 0 ≤ B) (hq : B ≤ Q) (hz : 0 ≤ Z) (ht : 2*Z ≤ T) :
    Q*B*Z*T ≤ 16*E*E - 8*B*Z*E + 4*B*Q*Z*(T-Z) := by
  have he : 16*E*E - 8*B*Z*E + 4*B*Q*Z*(T-Z) - Q*B*Z*T =
      (4*E-B*Z)*(4*E-B*Z) + B*Z*(3*Q*(T-2*Z)+(2*Q-B)*Z) :=
    ipEq (fun __idx => match __idx with | 0 => E | 1 => B | 2 => Q | 3 => Z | _ => T) (.sub (.add (.sub (.mul (.mul (.lit 16) (.var 0)) (.var 0)) (.mul (.mul (.mul (.lit 8) (.var 1)) (.var 3)) (.var 0))) (.mul (.mul (.mul (.mul (.lit 4) (.var 1)) (.var 2)) (.var 3)) (.sub (.var 4) (.var 3)))) (.mul (.mul (.mul (.var 2) (.var 1)) (.var 3)) (.var 4))) (.add (.mul (.sub (.mul (.lit 4) (.var 0)) (.mul (.var 1) (.var 3))) (.sub (.mul (.lit 4) (.var 0)) (.mul (.var 1) (.var 3)))) (.mul (.mul (.var 1) (.var 3)) (.add (.mul (.mul (.lit 3) (.var 2)) (.sub (.var 4) (.mul (.lit 2) (.var 3)))) (.mul (.sub (.mul (.lit 2) (.var 2)) (.var 1)) (.var 3))))) rfl
  have h := Int.add_nonneg (sq_nonneg_int (4*E-B*Z))
    (Int.mul_nonneg (Int.mul_nonneg hb hz) (Int.add_nonneg
      (Int.mul_nonneg (show 0 ≤ 3*Q by omega) (show 0 ≤ T-2*Z by omega))
      (Int.mul_nonneg (show 0 ≤ 2*Q-B by omega) hz)))
  omega

theorem optimize (n r t u v : Int) (h : n*v*v = 2*u*(u+v)) :
    0 ≤ (2*r*r+n*t*t)*v*v - 2*u*v*t*(2*r+t) := by
  have he : (2*r*r+n*t*t)*v*v - 2*u*v*t*(2*r+t) =
      2*((r*v-u*t)*(r*v-u*t)) + t*t*(n*v*v-2*u*(u+v)) :=
    ipEq (fun __idx => match __idx with | 0 => n | 1 => r | 2 => t | 3 => u | _ => v) (.sub (.mul (.mul (.add (.mul (.mul (.lit 2) (.var 1)) (.var 1)) (.mul (.mul (.var 0) (.var 2)) (.var 2))) (.var 4)) (.var 4)) (.mul (.mul (.mul (.mul (.lit 2) (.var 3)) (.var 4)) (.var 2)) (.add (.mul (.lit 2) (.var 1)) (.var 2)))) (.add (.mul (.lit 2) (.mul (.sub (.mul (.var 1) (.var 4)) (.mul (.var 3) (.var 2))) (.sub (.mul (.var 1) (.var 4)) (.mul (.var 3) (.var 2))))) (.mul (.mul (.var 2) (.var 2)) (.sub (.mul (.mul (.var 0) (.var 4)) (.var 4)) (.mul (.mul (.lit 2) (.var 3)) (.add (.var 3) (.var 4)))))) rfl
  rw [he, h, Int.sub_self, Int.mul_zero, Int.add_zero]
  exact Int.mul_nonneg (by decide) (sq_nonneg_int _)

theorem binding_pair (a b ea eb ec : Int) (ha : 0 < a) (hb : 0 < b)
    (h1 : a*ec < (a+b)*ea) (h2 : b*ec < (a+b)*eb) : ec < ea+eb := by
  have ht : (a+b)*ec < (a+b)*(ea+eb) := by
    rw [Int.mul_add, Int.add_mul a b ec]
    omega
  exact Int.lt_of_mul_lt_mul_left ht (by omega)

def mass : List Nat → Nat
  | [] => 0
  | x :: xs => x + mass xs

def cost (e : Nat → Int) : List Nat → Int
  | [] => 0
  | x :: xs => e x + cost e xs

theorem binding_many (e : Nat → Int)
    (hd : ∀ i j : Nat, 0 < i → i < j → (i:Int)*e j < (j:Int)*e i)
    (a b : Nat) (tail : List Nat) (ha : 0 < a) (hb : 0 < b)
    (ht : ∀ i ∈ tail, 0 < i) :
    e (mass (a :: b :: tail)) < cost e (a :: b :: tail) := by
  have step (i j : Nat) (hi : 0 < i) (hj : 0 < j) : e (i+j) < e i + e j := by
    apply binding_pair (i:Int) (j:Int) _ _ _ (by omega) (by omega)
    · rw [← Int.natCast_add]
      exact hd i (i+j) hi (by omega)
    · rw [← Int.natCast_add]
      exact hd j (i+j) hj (by omega)
  induction tail generalizing a b with
  | nil =>
    change e (a + (b + 0)) < e a + (e b + 0)
    rw [Nat.add_zero, Int.add_zero]
    exact step a b ha hb
  | cons c cs ih =>
    have hc : 0 < c := ht c (List.mem_cons_self ..)
    have hcs := ih b c hb hc (fun i h => ht i (List.mem_cons_of_mem _ h))
    have hm : 0 < mass (b :: c :: cs) := by
      change 0 < b + mass (c :: cs); omega
    exact Int.lt_trans (step a _ ha hm) (Int.add_lt_add_left hcs _)

theorem rate_example (i j : Nat) (_hi : 0 < i) (hij : i < j) :
    (i:Int)*((j:Int)+1) < (j:Int)*((i:Int)+1) := by
  rw [Int.mul_add, Int.mul_add, Int.mul_comm (i:Int) (j:Int), Int.mul_one, Int.mul_one]
  omega

end Vortex
