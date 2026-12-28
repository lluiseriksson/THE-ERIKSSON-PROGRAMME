-- Constructive Lean 4.36.0 port (TEP-BUILDER v2) of ARR-2026-75PRN1ZXW49NYSV9 (src/lean/Vortex.lean).
-- Tactic-only changes replace Classical.choice-emitting tactics (grind/omega-on-or) with a pure-Init
-- multivariate Int polynomial reflection solver (rfl, 0 Classical.choice); all theorem statements verbatim.

import Init

/- Algebra for the Ginzburg--Landau index estimate, with denominators cleared.
   The sign lemma sq_nonneg is adapted from FamilyLean.Spectral.JacobiLogSobolev,
   ARR-2026-4FD5K9V7EH9JSSJJ, commit 1446910e41e038de3273d87c2be3082c35f283d6 (MIT). -/
namespace Vortex
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192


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


private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total x 0 with
  | inl hle =>
    have h1 : 0 ≤ -x := by omega
    rw [← Int.neg_mul_neg x x]
    exact Int.mul_nonneg h1 h1
  | inr hge => exact Int.mul_nonneg hge hge

def residual (u v d t : Int) : Int :=
  (7*t*t - 9*t*d + 3*d*d)*v*v + (12*t*t - 30*t*d + 18*d*d)*u*v +
  (6*t*t - 25*t*d + 27*d*d)*u*u

theorem profileIdentity (u v d t : Int) :
    residual u v d t =
    -(u*u + 2*u*v)*t*t - (4*u*v + 2*(v+3*u)*(v+3*u))*t*d
    + 3*(v+3*u)*(v+3*u)*d*d + 7*(v+u)*(v+u)*(t-d)*t := by
  unfold residual
  exact ipEq (fun __idx => match __idx with | 0 => u | 1 => v | 2 => d | _ => t) (.add (.add (.mul (.mul (.add (.sub (.mul (.mul (.lit 7) (.var 3)) (.var 3)) (.mul (.mul (.lit 9) (.var 3)) (.var 2))) (.mul (.mul (.lit 3) (.var 2)) (.var 2))) (.var 1)) (.var 1)) (.mul (.mul (.add (.sub (.mul (.mul (.lit 12) (.var 3)) (.var 3)) (.mul (.mul (.lit 30) (.var 3)) (.var 2))) (.mul (.mul (.lit 18) (.var 2)) (.var 2))) (.var 0)) (.var 1))) (.mul (.mul (.add (.sub (.mul (.mul (.lit 6) (.var 3)) (.var 3)) (.mul (.mul (.lit 25) (.var 3)) (.var 2))) (.mul (.mul (.lit 27) (.var 2)) (.var 2))) (.var 0)) (.var 0))) (.add (.add (.sub (.mul (.mul (.neg (.add (.mul (.var 0) (.var 0)) (.mul (.mul (.lit 2) (.var 0)) (.var 1)))) (.var 3)) (.var 3)) (.mul (.mul (.add (.mul (.mul (.lit 4) (.var 0)) (.var 1)) (.mul (.mul (.lit 2) (.add (.var 1) (.mul (.lit 3) (.var 0)))) (.add (.var 1) (.mul (.lit 3) (.var 0))))) (.var 3)) (.var 2))) (.mul (.mul (.mul (.mul (.lit 3) (.add (.var 1) (.mul (.lit 3) (.var 0)))) (.add (.var 1) (.mul (.lit 3) (.var 0)))) (.var 2)) (.var 2))) (.mul (.mul (.mul (.mul (.lit 7) (.add (.var 1) (.var 0))) (.add (.var 1) (.var 0))) (.sub (.var 3) (.var 2))) (.var 3))) rfl

theorem barrier (u v d t : Int) (hu : 0 ≤ u) (hv : 0 < v) (hd : d ≤ t)
    (ht : 0 < t) : 0 < residual u v d t := by
  have uv := Int.mul_nonneg hu (Int.le_of_lt hv)
  have a := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ t-d by omega)
    (show 0 ≤ 2*t-d by omega)) (sq_nonneg v)
  have b := Int.mul_nonneg (sq_nonneg (6*d-5*t)) uv
  have c := Int.mul_nonneg (sq_nonneg (54*d-25*t)) (sq_nonneg u)
  have e := Int.mul_nonneg (sq_nonneg (10*v-3*u)) (sq_nonneg t)
  have f := Int.mul_nonneg uv (sq_nonneg t)
  have g := Int.mul_nonneg (sq_nonneg u) (sq_nonneg t)
  have j := Int.mul_pos (Int.mul_pos hv hv) (Int.mul_pos ht ht)
  have id : 108 * residual u v d t =
      324*((t-d)*(2*t-d)*(v*v)) + 54*((6*d-5*t)*(6*d-5*t)*(u*v))
      + (54*d-25*t)*(54*d-25*t)*(u*u) + (10*v-3*u)*(10*v-3*u)*(t*t)
      + 6*(u*v*(t*t)) + 14*(u*u*(t*t)) + 8*(v*v*(t*t)) := by
    unfold residual
    exact ipEq (fun __idx => match __idx with | 0 => u | 1 => v | 2 => d | _ => t) (.mul (.lit 108) (.add (.add (.mul (.mul (.add (.sub (.mul (.mul (.lit 7) (.var 3)) (.var 3)) (.mul (.mul (.lit 9) (.var 3)) (.var 2))) (.mul (.mul (.lit 3) (.var 2)) (.var 2))) (.var 1)) (.var 1)) (.mul (.mul (.add (.sub (.mul (.mul (.lit 12) (.var 3)) (.var 3)) (.mul (.mul (.lit 30) (.var 3)) (.var 2))) (.mul (.mul (.lit 18) (.var 2)) (.var 2))) (.var 0)) (.var 1))) (.mul (.mul (.add (.sub (.mul (.mul (.lit 6) (.var 3)) (.var 3)) (.mul (.mul (.lit 25) (.var 3)) (.var 2))) (.mul (.mul (.lit 27) (.var 2)) (.var 2))) (.var 0)) (.var 0)))) (.add (.add (.add (.add (.add (.add (.mul (.lit 324) (.mul (.mul (.sub (.var 3) (.var 2)) (.sub (.mul (.lit 2) (.var 3)) (.var 2))) (.mul (.var 1) (.var 1)))) (.mul (.lit 54) (.mul (.mul (.sub (.mul (.lit 6) (.var 2)) (.mul (.lit 5) (.var 3))) (.sub (.mul (.lit 6) (.var 2)) (.mul (.lit 5) (.var 3)))) (.mul (.var 0) (.var 1))))) (.mul (.mul (.sub (.mul (.lit 54) (.var 2)) (.mul (.lit 25) (.var 3))) (.sub (.mul (.lit 54) (.var 2)) (.mul (.lit 25) (.var 3)))) (.mul (.var 0) (.var 0)))) (.mul (.mul (.sub (.mul (.lit 10) (.var 1)) (.mul (.lit 3) (.var 0))) (.sub (.mul (.lit 10) (.var 1)) (.mul (.lit 3) (.var 0)))) (.mul (.var 3) (.var 3)))) (.mul (.lit 6) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 3) (.var 3))))) (.mul (.lit 14) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 3) (.var 3))))) (.mul (.lit 8) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 3) (.var 3))))) rfl
  omega

def form (a b c x y : Int) := a*x*x + 2*b*x*y + c*y*y

theorem bubble (g a b c x y s t : Int) :
    let D := (g+a)*(g+c)-b*b
    let u := (g+c)*(a*x+b*y)-b*(b*x+c*y)
    let v := (g+a)*(b*x+c*y)-b*(a*x+b*y)
    D*D*(g*(s*s+t*t) + form a b c (x+s) (y+t)) =
      D*g*form (a*c-b*b+g*a) (g*b) (a*c-b*b+g*c) x y
        + form (g+a) b (g+c) (D*s+u) (D*t+v) := by
  dsimp only [form]
  exact ipEq (fun __idx => match __idx with | 0 => g | 1 => a | 2 => b | 3 => c | 4 => x | 5 => y | 6 => s | _ => t) (.mul (.mul (.sub (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 3))) (.mul (.var 2) (.var 2))) (.sub (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 3))) (.mul (.var 2) (.var 2)))) (.add (.mul (.var 0) (.add (.mul (.var 6) (.var 6)) (.mul (.var 7) (.var 7)))) (.add (.add (.mul (.mul (.var 1) (.add (.var 4) (.var 6))) (.add (.var 4) (.var 6))) (.mul (.mul (.mul (.lit 2) (.var 2)) (.add (.var 4) (.var 6))) (.add (.var 5) (.var 7)))) (.mul (.mul (.var 3) (.add (.var 5) (.var 7))) (.add (.var 5) (.var 7)))))) (.add (.mul (.mul (.sub (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 3))) (.mul (.var 2) (.var 2))) (.var 0)) (.add (.add (.mul (.mul (.add (.sub (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 2))) (.mul (.var 0) (.var 1))) (.var 4)) (.var 4)) (.mul (.mul (.mul (.lit 2) (.mul (.var 0) (.var 2))) (.var 4)) (.var 5))) (.mul (.mul (.add (.sub (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 2))) (.mul (.var 0) (.var 3))) (.var 5)) (.var 5)))) (.add (.add (.mul (.mul (.add (.var 0) (.var 1)) (.add (.mul (.sub (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 3))) (.mul (.var 2) (.var 2))) (.var 6)) (.sub (.mul (.add (.var 0) (.var 3)) (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5)))) (.mul (.var 2) (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5))))))) (.add (.mul (.sub (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 3))) (.mul (.var 2) (.var 2))) (.var 6)) (.sub (.mul (.add (.var 0) (.var 3)) (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5)))) (.mul (.var 2) (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5))))))) (.mul (.mul (.mul (.lit 2) (.var 2)) (.add (.mul (.sub (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 3))) (.mul (.var 2) (.var 2))) (.var 6)) (.sub (.mul (.add (.var 0) (.var 3)) (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5)))) (.mul (.var 2) (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5))))))) (.add (.mul (.sub (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 3))) (.mul (.var 2) (.var 2))) (.var 7)) (.sub (.mul (.add (.var 0) (.var 1)) (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))) (.mul (.var 2) (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5)))))))) (.mul (.mul (.add (.var 0) (.var 3)) (.add (.mul (.sub (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 3))) (.mul (.var 2) (.var 2))) (.var 7)) (.sub (.mul (.add (.var 0) (.var 1)) (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))) (.mul (.var 2) (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5))))))) (.add (.mul (.sub (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 3))) (.mul (.var 2) (.var 2))) (.var 7)) (.sub (.mul (.add (.var 0) (.var 1)) (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))) (.mul (.var 2) (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5))))))))) rfl

theorem pivot (p q r l h k x y u v : Int) :
    let D := p*r-q*q
    let a := l*u+h*v
    let b := h*u+k*v
    D*D*(form p q r x y + 2*(x*a+y*b)) =
      form p q r (D*x+r*a-q*b) (D*y+p*b-q*a)
        - D*form (l*l*r-2*l*h*q+h*h*p) (l*h*r-(l*k+h*h)*q+h*k*p)
          (h*h*r-2*h*k*q+k*k*p) u v := by
  have step1 : ∀ (a b : Int), (p*r-q*q)*(p*r-q*q)*(form p q r x y + 2*(x*a+y*b)) =
      form p q r ((p*r-q*q)*x+r*a-q*b) ((p*r-q*q)*y+p*b-q*a) - (p*r-q*q)*(r*a*a - 2*q*a*b + p*b*b) := by
    intro a b
    unfold form
    exact ipEq (fun __idx => match __idx with | 0 => p | 1 => q | 2 => r | 3 => x | 4 => y | 5 => a | _ => b) (.mul (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 1))) (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 1)))) (.add (.add (.add (.mul (.mul (.var 0) (.var 3)) (.var 3)) (.mul (.mul (.mul (.lit 2) (.var 1)) (.var 3)) (.var 4))) (.mul (.mul (.var 2) (.var 4)) (.var 4))) (.mul (.lit 2) (.add (.mul (.var 3) (.var 5)) (.mul (.var 4) (.var 6)))))) (.sub (.add (.add (.mul (.mul (.var 0) (.sub (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 1))) (.var 3)) (.mul (.var 2) (.var 5))) (.mul (.var 1) (.var 6)))) (.sub (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 1))) (.var 3)) (.mul (.var 2) (.var 5))) (.mul (.var 1) (.var 6)))) (.mul (.mul (.mul (.lit 2) (.var 1)) (.sub (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 1))) (.var 3)) (.mul (.var 2) (.var 5))) (.mul (.var 1) (.var 6)))) (.sub (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 1))) (.var 4)) (.mul (.var 0) (.var 6))) (.mul (.var 1) (.var 5))))) (.mul (.mul (.var 2) (.sub (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 1))) (.var 4)) (.mul (.var 0) (.var 6))) (.mul (.var 1) (.var 5)))) (.sub (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 1))) (.var 4)) (.mul (.var 0) (.var 6))) (.mul (.var 1) (.var 5))))) (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 1))) (.add (.sub (.mul (.mul (.var 2) (.var 5)) (.var 5)) (.mul (.mul (.mul (.lit 2) (.var 1)) (.var 5)) (.var 6))) (.mul (.mul (.var 0) (.var 6)) (.var 6))))) rfl
  have step2 : r*(l*u+h*v)*(l*u+h*v) - 2*q*(l*u+h*v)*(h*u+k*v) + p*(h*u+k*v)*(h*u+k*v) =
      form (l*l*r-2*l*h*q+h*h*p) (l*h*r-(l*k+h*h)*q+h*k*p) (h*h*r-2*h*k*q+k*k*p) u v := by
    unfold form
    exact ipEq (fun __idx => match __idx with | 0 => p | 1 => q | 2 => r | 3 => l | 4 => h | 5 => k | 6 => u | _ => v) (.add (.sub (.mul (.mul (.var 2) (.add (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 7)))) (.add (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 7)))) (.mul (.mul (.mul (.lit 2) (.var 1)) (.add (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 7)))) (.add (.mul (.var 4) (.var 6)) (.mul (.var 5) (.var 7))))) (.mul (.mul (.var 0) (.add (.mul (.var 4) (.var 6)) (.mul (.var 5) (.var 7)))) (.add (.mul (.var 4) (.var 6)) (.mul (.var 5) (.var 7))))) (.add (.add (.mul (.mul (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.var 2)) (.mul (.mul (.mul (.lit 2) (.var 3)) (.var 4)) (.var 1))) (.mul (.mul (.var 4) (.var 4)) (.var 0))) (.var 6)) (.var 6)) (.mul (.mul (.mul (.lit 2) (.add (.sub (.mul (.mul (.var 3) (.var 4)) (.var 2)) (.mul (.add (.mul (.var 3) (.var 5)) (.mul (.var 4) (.var 4))) (.var 1))) (.mul (.mul (.var 4) (.var 5)) (.var 0)))) (.var 6)) (.var 7))) (.mul (.mul (.add (.sub (.mul (.mul (.var 4) (.var 4)) (.var 2)) (.mul (.mul (.mul (.lit 2) (.var 4)) (.var 5)) (.var 1))) (.mul (.mul (.var 5) (.var 5)) (.var 0))) (.var 7)) (.var 7))) rfl
  dsimp only
  rw [step1 (l*u+h*v) (h*u+k*v), step2]

theorem dominance (a b c x y : Int)
    (ha : b ≤ a) (ha' : -b ≤ a) (hc : b ≤ c) (hc' : -b ≤ c) :
    0 ≤ form a b c x y := by
  unfold form
  cases Int.le_total 0 b with
  | inl hb =>
    have s := Int.mul_nonneg hb (sq_nonneg (x+y))
    have l := Int.mul_nonneg (show 0 ≤ a-b by omega) (sq_nonneg x)
    have r := Int.mul_nonneg (show 0 ≤ c-b by omega) (sq_nonneg y)
    have id : a*x*x + 2*b*x*y + c*y*y = b*((x+y)*(x+y)) + (a-b)*(x*x) + (c-b)*(y*y) :=
      ipEq (fun __idx => match __idx with | 0 => a | 1 => b | 2 => c | 3 => x | _ => y) (.add (.add (.mul (.mul (.var 0) (.var 3)) (.var 3)) (.mul (.mul (.mul (.lit 2) (.var 1)) (.var 3)) (.var 4))) (.mul (.mul (.var 2) (.var 4)) (.var 4))) (.add (.add (.mul (.var 1) (.mul (.add (.var 3) (.var 4)) (.add (.var 3) (.var 4)))) (.mul (.sub (.var 0) (.var 1)) (.mul (.var 3) (.var 3)))) (.mul (.sub (.var 2) (.var 1)) (.mul (.var 4) (.var 4)))) rfl
    rw [id]; exact Int.add_nonneg (Int.add_nonneg s l) r
  | inr hb =>
    have s := Int.mul_nonneg (show 0 ≤ -b by omega) (sq_nonneg (x-y))
    have l := Int.mul_nonneg (show 0 ≤ a+b by omega) (sq_nonneg x)
    have r := Int.mul_nonneg (show 0 ≤ c+b by omega) (sq_nonneg y)
    have id : a*x*x + 2*b*x*y + c*y*y = (-b)*((x-y)*(x-y)) + (a+b)*(x*x) + (c+b)*(y*y) :=
      ipEq (fun __idx => match __idx with | 0 => a | 1 => b | 2 => c | 3 => x | _ => y) (.add (.add (.mul (.mul (.var 0) (.var 3)) (.var 3)) (.mul (.mul (.mul (.lit 2) (.var 1)) (.var 3)) (.var 4))) (.mul (.mul (.var 2) (.var 4)) (.var 4))) (.add (.add (.mul (.neg (.var 1)) (.mul (.sub (.var 3) (.var 4)) (.sub (.var 3) (.var 4)))) (.mul (.add (.var 0) (.var 1)) (.mul (.var 3) (.var 3)))) (.mul (.add (.var 2) (.var 1)) (.mul (.var 4) (.var 4)))) rfl
    rw [id]; exact Int.add_nonneg (Int.add_nonneg s l) r

def rounded (d s a : Int) := a / d + s

theorem directedRound (a b c d x y : Int) (hd : 0 < d) :
    d * form (rounded d (-2) a) (b/d) (rounded d (-2) c) x y ≤ form a b c x y ∧
    form a b c x y ≤ d * form (rounded d 2 a) (b/d) (rounded d 2 c) x y := by
  have rem (z : Int) : 0 ≤ z-d*(z/d) ∧ z-d*(z/d) < d := by
    have e := Int.emod_add_mul_ediv z d
    have l := Int.emod_nonneg z (by omega : d ≠ 0)
    have r := Int.emod_lt_of_pos z hd
    exact ⟨by omega, by omega⟩
  have ra := rem a
  have rb := rem b
  have rc := rem c
  have lo := dominance (a-d*(a/d)+2*d) (b-d*(b/d)) (c-d*(c/d)+2*d) x y
    (by omega) (by omega) (by omega) (by omega)
  have hi := dominance (d*(a/d)-a+2*d) (d*(b/d)-b) (d*(c/d)-c+2*d) x y
    (by omega) (by omega) (by omega) (by omega)
  unfold form at lo hi ⊢
  unfold rounded
  have hid_lo : ∀ aq bq cq : Int,
      (a*x*x + 2*b*x*y + c*y*y) - d*((aq + -2)*x*x + 2*bq*x*y + (cq + -2)*y*y) =
      (a-d*aq+2*d)*x*x + 2*(b-d*bq)*x*y + (c-d*cq+2*d)*y*y := fun aq bq cq =>
    ipEq (fun __idx => match __idx with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => x | 5 => y | 6 => aq | 7 => bq | _ => cq) (.sub (.add (.add (.mul (.mul (.var 0) (.var 4)) (.var 4)) (.mul (.mul (.mul (.lit 2) (.var 1)) (.var 4)) (.var 5))) (.mul (.mul (.var 2) (.var 5)) (.var 5))) (.mul (.var 3) (.add (.add (.mul (.mul (.add (.var 6) (.neg (.lit 2))) (.var 4)) (.var 4)) (.mul (.mul (.mul (.lit 2) (.var 7)) (.var 4)) (.var 5))) (.mul (.mul (.add (.var 8) (.neg (.lit 2))) (.var 5)) (.var 5))))) (.add (.add (.mul (.mul (.add (.sub (.var 0) (.mul (.var 3) (.var 6))) (.mul (.lit 2) (.var 3))) (.var 4)) (.var 4)) (.mul (.mul (.mul (.lit 2) (.sub (.var 1) (.mul (.var 3) (.var 7)))) (.var 4)) (.var 5))) (.mul (.mul (.add (.sub (.var 2) (.mul (.var 3) (.var 8))) (.mul (.lit 2) (.var 3))) (.var 5)) (.var 5))) rfl
  have hid_hi : ∀ aq bq cq : Int,
      d*((aq + 2)*x*x + 2*bq*x*y + (cq + 2)*y*y) - (a*x*x + 2*b*x*y + c*y*y) =
      (d*aq-a+2*d)*x*x + 2*(d*bq-b)*x*y + (d*cq-c+2*d)*y*y := fun aq bq cq =>
    ipEq (fun __idx => match __idx with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => x | 5 => y | 6 => aq | 7 => bq | _ => cq) (.sub (.mul (.var 3) (.add (.add (.mul (.mul (.add (.var 6) (.lit 2)) (.var 4)) (.var 4)) (.mul (.mul (.mul (.lit 2) (.var 7)) (.var 4)) (.var 5))) (.mul (.mul (.add (.var 8) (.lit 2)) (.var 5)) (.var 5)))) (.add (.add (.mul (.mul (.var 0) (.var 4)) (.var 4)) (.mul (.mul (.mul (.lit 2) (.var 1)) (.var 4)) (.var 5))) (.mul (.mul (.var 2) (.var 5)) (.var 5)))) (.add (.add (.mul (.mul (.add (.sub (.mul (.var 3) (.var 6)) (.var 0)) (.mul (.lit 2) (.var 3))) (.var 4)) (.var 4)) (.mul (.mul (.mul (.lit 2) (.sub (.mul (.var 3) (.var 7)) (.var 1))) (.var 4)) (.var 5))) (.mul (.mul (.add (.sub (.mul (.var 3) (.var 8)) (.var 2)) (.mul (.lit 2) (.var 3))) (.var 5)) (.var 5))) rfl
  constructor
  · have id := hid_lo (a / d) (b / d) (c / d)
    omega
  · have id := hid_hi (a / d) (b / d) (c / d)
    omega

theorem phaseSplit (w z a x y : Int) :
    (w+z)*(a*x*x + w*y*y + z*(x-y)*(x-y)) =
      ((w+z)*a+w*z)*x*x + ((w+z)*y-z*x)*((w+z)*y-z*x) :=
  ipEq (fun __idx => match __idx with | 0 => w | 1 => z | 2 => a | 3 => x | _ => y) (.mul (.add (.var 0) (.var 1)) (.add (.add (.mul (.mul (.var 2) (.var 3)) (.var 3)) (.mul (.mul (.var 0) (.var 4)) (.var 4))) (.mul (.mul (.var 1) (.sub (.var 3) (.var 4))) (.sub (.var 3) (.var 4))))) (.add (.mul (.mul (.add (.mul (.add (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.var 1))) (.var 3)) (.var 3)) (.mul (.sub (.mul (.add (.var 0) (.var 1)) (.var 4)) (.mul (.var 1) (.var 3))) (.sub (.mul (.add (.var 0) (.var 1)) (.var 4)) (.mul (.var 1) (.var 3))))) rfl

theorem exterior (n m : Int) (hn : 22 ≤ n) (hm : 10 ≤ m) :
    4*n*n*m*m < (m*m-13)*(m*m-13+2*(3*n*n-13)) := by
  have a := Int.mul_nonneg (show 0 ≤ m-10 by omega) (show 0 ≤ m+10 by omega)
  have b := Int.mul_nonneg (show 0 ≤ n-22 by omega) (show 0 ≤ n+22 by omega)
  have ida : m*m - 100 = (m-10)*(m+10) := ipEq (fun _ => m) (.sub (.mul (.var 0) (.var 0)) (.lit 100)) (.mul (.sub (.var 0) (.lit 10)) (.add (.var 0) (.lit 10))) rfl
  have a' : 100 ≤ m*m := by omega
  have idb : n*n - 484 = (n-22)*(n+22) := ipEq (fun _ => n) (.sub (.mul (.var 0) (.var 0)) (.lit 484)) (.mul (.sub (.var 0) (.lit 22)) (.add (.var 0) (.lit 22))) rfl
  have b' : 484 ≤ n*n := by omega
  have c := Int.mul_nonneg (show 0 ≤ m*m-39 by omega) (sq_nonneg n)
  have e := Int.mul_pos (show 0 < m*m-13 by omega) (show 0 < m*m-39 by omega)
  have id : (m*m-13)*(m*m-13+2*(3*n*n-13)) - 4*n*n*m*m = 2*((m*m-39)*(n*n)) + (m*m-13)*(m*m-39) :=
    ipEq (fun __idx => match __idx with | 0 => n | _ => m) (.sub (.mul (.sub (.mul (.var 1) (.var 1)) (.lit 13)) (.add (.sub (.mul (.var 1) (.var 1)) (.lit 13)) (.mul (.lit 2) (.sub (.mul (.mul (.lit 3) (.var 0)) (.var 0)) (.lit 13))))) (.mul (.mul (.mul (.mul (.lit 4) (.var 0)) (.var 0)) (.var 1)) (.var 1))) (.add (.mul (.lit 2) (.mul (.sub (.mul (.var 1) (.var 1)) (.lit 39)) (.mul (.var 0) (.var 0)))) (.mul (.sub (.mul (.var 1) (.var 1)) (.lit 13)) (.sub (.mul (.var 1) (.var 1)) (.lit 39)))) rfl
  omega

def cap (n : Int) : Int :=
  248081101*n*n + 301440000/64*n*n + 150720000*17*n + 301440000*34

theorem largeDegree (n : Int) (hn : 80 ≤ n) :
    1000*cap n < 951*301440000*n*n ∧ 951*n*n < 1000*n*(n-1) := by
  have he := Int.mul_nonneg (show 0 ≤ n-80 by omega) (show 0 ≤ n by omega)
  have id1 : n*n - 80*n = (n-80)*n := ipEq (fun _ => n) (.sub (.mul (.var 0) (.var 0)) (.mul (.lit 80) (.var 0))) (.mul (.sub (.var 0) (.lit 80)) (.var 0)) rfl
  have hh : 80*n ≤ n*n := by omega
  unfold cap
  rw [show (301440000 : Int)/64 = 4710000 by decide]
  constructor
  · have id2 : 951*301440000*n*n - 1000*(248081101*n*n + 4710000*n*n + 150720000*17*n + 301440000*34) =
        33878339000*(n*n) - 2562240000000*n - 10248960000000 :=
      ipEq (fun _ => n) (.sub (.mul (.mul (.mul (.lit 951) (.lit 301440000)) (.var 0)) (.var 0)) (.mul (.lit 1000) (.add (.add (.add (.mul (.mul (.lit 248081101) (.var 0)) (.var 0)) (.mul (.mul (.lit 4710000) (.var 0)) (.var 0))) (.mul (.mul (.lit 150720000) (.lit 17)) (.var 0))) (.mul (.lit 301440000) (.lit 34))))) (.sub (.sub (.mul (.lit 33878339000) (.mul (.var 0) (.var 0))) (.mul (.lit 2562240000000) (.var 0))) (.lit 10248960000000)) rfl
    omega
  · have id3 : 1000*n*(n-1) - 951*n*n = 49*(n*n) - 1000*n :=
      ipEq (fun _ => n) (.sub (.mul (.mul (.lit 1000) (.var 0)) (.sub (.var 0) (.lit 1))) (.mul (.mul (.lit 951) (.var 0)) (.var 0))) (.sub (.mul (.lit 49) (.mul (.var 0) (.var 0))) (.mul (.lit 1000) (.var 0))) rfl
    omega

end Vortex
