import Init

/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6PWAKJ5PV48CASDP/
  Paper: The sharp stability region of the entropy power inequality
  Source: papers/2026/12/6P/ARR-2026-6PWAKJ5PV48CASDP/src/lean/Stability.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/- Algebraic polar criterion for any number of summands, with denominators
cleared. In paper notation take sqrt(u_i) = sqrt(w_i) * x_i and choose D
such that b_i = D*w_i^2, a_i = D^2*w_i*(w_i-r_i*c_i) and
h_i = D^2*(w_i-c_i) are integers. L clears all b_i/a_i. -/
namespace Stability
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

local macro "polynomial" : tactic => `(tactic|(
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
    Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  <;> try simp only [← Int.mul_assoc]
  <;> omega))

structure Row where
  id : Nat
  a : Int
  b : Int
  k : Int
  h : Int

abbrev Valid (L : Int) (s : Row) : Prop :=
  0 < s.a ∧ 0 ≤ s.b ∧ 0 ≤ s.k ∧ s.a*s.k = L*s.b

def total (f : Row → Int) : List Row → Int
  | [] => 0
  | r :: rs => f r + total f rs

def lin (rs : List Row) (x : Row → Int) := total (fun r => r.b*x r) rs
def diag (rs : List Row) (x : Row → Int) := total (fun r => r.a*(x r)^2) rs
def cap (rs : List Row) := lin rs Row.k
def gap (rs : List Row) (v : Row → Int) := total (fun r => r.h*v r) rs

def Supports (rs : List Row) : Prop :=
  ∀ x v : Row → Int, (∀ r ∈ rs, 0 ≤ x r) → (∀ r ∈ rs, 0 ≤ v r) →
  (lin rs x)^2 ≤ diag rs x + gap rs v

theorem scalar_square (a k L x z : Int) :
    a*(L*x-k*z)^2 = L*(L*(a*x^2)) + (a*k)*k*z^2 - 2*L*(a*k)*x*z := by
  polynomial

theorem scalar_bound (r : Row) (L x z : Int) (hl : 0 < L) (hr : Valid L r) :
    2*L*(r.b*x)*z ≤ L*(r.a*x^2) + (r.b*r.k)*z^2 := by
  apply Int.le_of_mul_le_mul_left _ hl
  have p := Int.mul_nonneg (Int.le_of_lt hr.1) (Int.sq_nonneg (L*x-r.k*z))
  rw [scalar_square, hr.2.2.2] at p
  have eqn : L*(L*(r.a*x^2)+(r.b*r.k)*z^2) - L*(2*L*(r.b*x)*z) =
     L*(L*(r.a*x^2)) + (L*r.b)*r.k*z^2 - 2*L*(L*r.b)*x*z := by polynomial
  omega

theorem sum_bound (rs : List Row) (x : Row → Int) (L z : Int)
    (hl : 0 < L) (hr : ∀ r ∈ rs, Valid L r) :
    2*L*lin rs x*z ≤ L*diag rs x + cap rs*z^2 := by
  induction rs with
  | nil => simp only [lin, diag, cap, total, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.le_refl]
  | cons r rs ih =>
    have step := scalar_bound r L (x r) z hl (hr r (by simp))
    have tail := ih (fun s hs => hr s (by simp [hs]))
    change 2*L*(r.b*x r + lin rs x)*z ≤
      L*(r.a*(x r)^2 + diag rs x) + (r.b*r.k + cap rs)*z^2
    rw [Int.mul_add, Int.add_mul, Int.mul_add, Int.add_mul]
    clear hr ih
    omega

theorem eliminate (L y E C : Int) (hl : 0 < L) (hc : C ≤ L)
    (p : 2*L*y*y ≤ L*E+C*y^2) : y^2 ≤ E := by
  have h := Int.mul_le_mul_of_nonneg_right hc (Int.sq_nonneg y)
  have he : 2*L*y*y = 2*(L*y^2) := by polynomial
  apply Int.le_of_mul_le_mul_left _ hl
  omega

theorem diagonal_suffices (rs : List Row) (x : Row → Int) (L : Int)
    (hl : 0 < L) (hr : ∀ r ∈ rs, Valid L r) (hc : cap rs ≤ L) :
    (lin rs x)^2 ≤ diag rs x :=
  eliminate L _ _ _ hl hc (sum_bound rs x L (lin rs x) hl hr)

theorem extremal_energy (rs : List Row) (L : Int) (hr : ∀ r ∈ rs, Valid L r) :
    diag rs Row.k = L * cap rs := by
  induction rs with
  | nil => simp [cap, lin, diag, total]
  | cons r rs ih =>
    change r.a*r.k^2 + diag rs Row.k = L*(r.b*r.k+cap rs)
    have h := (hr r (by simp)).2.2.2
    rw [ih (fun s hs => hr s (by simp [hs])), Int.mul_add]
    have eqn : r.a*r.k^2 = (r.a*r.k)*r.k := by polynomial
    rw [eqn, h, Int.mul_assoc]

theorem violated_diagonal (rs : List Row) (L : Int)
    (hl : 0 < L) (hr : ∀ r ∈ rs, Valid L r) (hc : L < cap rs) :
    diag rs Row.k < (lin rs Row.k)^2 := by
  rw [extremal_energy rs L hr]
  change L*cap rs < (cap rs)^2
  rw [Int.pow_succ, Int.pow_one]
  exact Int.mul_lt_mul_of_pos_right hc (by omega)

theorem total_zero (rs : List Row) (f : Row → Int) (h : ∀ r, f r = 0) :
    total f rs = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [total, h r, ih]

theorem gap_ok (rs : List Row) (v : Row → Int) (hv : ∀ r ∈ rs, 0 ≤ v r)
    (hh : ∀ r ∈ rs, 0 ≤ r.h) : 0 ≤ gap rs v := by
  induction rs with
  | nil => exact Int.le_refl 0
  | cons r rs ih =>
    exact Int.add_nonneg (Int.mul_nonneg (hh r (by simp)) (hv r (by simp)))
      (ih (fun s hs => hv s (by simp [hs])) (fun s hs => hh s (by simp [hs])))

def holes (r : Row) : Int := if r.h < 0 then 1 else 0

theorem bad_holes (rs : List Row) :
    gap rs holes ≤ 0 ∧ (0 ≤ gap rs holes → ∀ r ∈ rs, 0 ≤ r.h) := by
  induction rs with
  | nil => exact ⟨Int.le_refl 0, fun _ _ h => nomatch h⟩
  | cons r rs ih =>
    have hh : r.h * holes r ≤ 0 ∧ (0 ≤ r.h * holes r → 0 ≤ r.h) := by
      unfold holes
      by_cases neg : r.h < 0
      · rw [ite_eq_left neg, Int.mul_one]
        exact ⟨Int.le_of_lt neg, fun h => h⟩
      · rw [ite_eq_right neg, Int.mul_zero]
        exact ⟨Int.le_refl 0, fun _ => Int.le_of_not_gt neg⟩
    change r.h * holes r + gap rs holes ≤ 0 ∧
      (0 ≤ r.h * holes r + gap rs holes → ∀ s ∈ r :: rs, 0 ≤ s.h)
    constructor
    · exact Int.add_nonpos hh.1 ih.1
    · intro h s hs
      rcases List.mem_cons.mp hs with eq | tail
      · subst s
        exact hh.2 (Int.le_trans h (by simpa only [Int.add_zero] using Int.add_le_add_left ih.1 (r.h * holes r)))
      · exact ih.2 (Int.le_trans h (by simpa only [Int.zero_add] using Int.add_le_add_right hh.1 (gap rs holes))) s tail

theorem polar_iff (rs : List Row) (L : Int)
    (hl : 0 < L) (hr : ∀ r ∈ rs, Valid L r) :
    Supports rs ↔ (∀ r ∈ rs, 0 ≤ r.h) ∧ cap rs ≤ L := by
  have z : gap rs (fun _ => 0) = 0 := total_zero rs _ (by simp)
  have a : diag rs (fun _ => 0) = 0 := total_zero rs _ (by simp)
  have b : lin rs (fun _ => 0) = 0 := total_zero rs _ (by simp)
  constructor
  · intro hs
    constructor
    · apply (bad_holes rs).2
      have g := hs (fun _ => 0) holes (fun _ _ => Int.le_refl 0) (by intro r _; unfold holes; by_cases h : r.h < 0; rw [ite_eq_left h]; decide; rw [ite_eq_right h]; decide)
      simpa only [a,b,Int.add_zero,Int.zero_pow (by decide : 2 ≠ 0),Int.zero_add] using g
    · have h := hs Row.k (fun _ => 0) (fun r m => (hr r m).2.2.1) (fun _ _ => Int.le_refl 0)
      rw [z, Int.add_zero] at h
      exact Int.le_of_not_gt (fun hn => Int.not_lt.mpr h (violated_diagonal rs L hl hr hn))
  · rintro ⟨hh,hc⟩ x v _ hv
    have d := diagonal_suffices rs x L hl hr hc
    have g := gap_ok rs v hv hh
    exact Int.le_trans d (Int.le_add_of_nonneg_right g)

/- Rational inputs w=n/d, r=m/d, c=j/d, with D=d^2 in the header. -/
def encode (i : Nat) (d n m j k : Int) : Row :=
  ⟨i, d*n*(d*n-m*j), n^2, k, d^3*(n-j)⟩

theorem encoded_slack (i : Nat) (d n m j k x v : Int) :
    let r := encode i d n m j k
    r.a*x^2 + r.h*v =
    (d*n)^2*x^2 + d^3*n*v - j*(d*n*m*x^2+d^3*v) := by
  dsimp [encode]
  polynomial

theorem flat_iff (i : Nat) (d n m j k : Int) (hd : 0 < d) :
    0 ≤ (encode i d n m j k).h ↔ j ≤ n := by
  have hp : 0 < d^3 := by
    have := Int.mul_pos (Int.mul_pos hd hd) hd
    simpa [Int.pow_succ] using this
  change 0 ≤ d^3*(n-j) ↔ _
  constructor
  · intro h
    have p : d^3*0 ≤ d^3*(n-j) := by simpa using h
    have := Int.le_of_mul_le_mul_left p hp
    omega
  · intro h
    exact Int.mul_nonneg (by omega) (by omega)

/- Componentwise attenuation after squaring Hermite coefficients. -/
theorem degree_bound (n d : Int) (k : Nat) (hn : 0 ≤ n) (hd : n ≤ d) :
    n^(3+k) ≤ n^3*d^k := by
  induction k with
  | zero => simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.le_refl]
  | succ k ih =>
    rw [← Nat.add_assoc, Int.pow_succ, Int.pow_succ d, ← Int.mul_assoc]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih hn)
      (Int.mul_le_mul_of_nonneg_left hd
        (Int.mul_nonneg (Int.pow_nonneg hn) (Int.pow_nonneg (Int.le_trans hn hd))))

theorem weak_remainder (h k r s : Int) :
    2*s*h^2 - 2*r*(h-k)^2 =
    2*(s-r)*h^2 + 4*r*h*k - 2*r*k^2 := by polynomial

theorem defect_budget (w c r u s h v z : Int)
    (hc : 0 ≤ c) (hw : c ≤ w) (hs : 0 ≤ s)
    (hcost : c*h ≤ v) (hz : z ≤ r*u+s+h) :
    c*z ≤ c*(r*u) + w*s + v := by
  have h1 := Int.mul_le_mul_of_nonneg_left hz hc
  rw [Int.mul_add, Int.mul_add] at h1
  have := Int.mul_le_mul_of_nonneg_right hw hs
  omega

theorem two_costs (a b x y : Int) :
    (a+b)*(a*x^2+b*y^2) - (a*x+b*y)^2 = a*b*(x-y)^2 := by
  polynomial

theorem fourth_moment (q B d : Int) (hq : 0 ≤ q) (hb : q*d^4 ≤ B) :
    (q*d^2)^2 ≤ q*B := by
  have h := Int.mul_le_mul_of_nonneg_left hb hq
  have eqn : (q*d^2)^2 = q*(q*d^4) := by polynomial
  omega

theorem center_contact (x y : Int) :
    8*(3*x^2+3*y^2-2*x*y) - 16*(x^2+y^2) = 8*(x-y)^2 := by
  polynomial

theorem end_contact (x y : Int) :
    15*(3*x^2+3*y^2-2*x*y) - 36*x^2 - 20*y^2 =
    (3*x-5*y)^2 := by polynomial

def corner := [encode 0 90 45 54 45 5, encode 1 90 45 54 25 3]
def center := [encode 0 60 30 36 25 1, encode 1 60 30 36 25 1]
def flatViolation := [encode 0 20 10 12 11 50, encode 1 20 10 12 0 17]
def curvedViolation := [encode 0 10 5 6 5 1, encode 1 10 5 6 5 1]

theorem corner_sharp : Supports corner ∧ cap corner = 16200 := by
  have h : ∀ r ∈ corner, Valid 16200 r := by
    simp only [corner, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> decide
  rw [polar_iff corner 16200 (by decide) h]
  simp only [corner, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨⟨by rintro r (rfl | rfl) <;> decide, by decide⟩, by decide⟩

theorem center_sharp : Supports center ∧ cap center = 1800 := by
  have h : ∀ r ∈ center, Valid 1800 r := by
    simp only [center, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> decide
  rw [polar_iff center 1800 (by decide) h]
  simp only [center, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨⟨by rintro r (rfl | rfl) <;> decide, by decide⟩, by decide⟩

theorem hole_obstruction : cap flatViolation < 6800 ∧ ¬Supports flatViolation := by
  have h : ∀ r ∈ flatViolation, Valid 6800 r := by
    simp only [flatViolation, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> decide
  rw [polar_iff flatViolation 6800 (by decide) h]
  refine ⟨by decide, fun hs => ?_⟩
  have t := hs.1 (encode 0 20 10 12 11 50) (by simp [flatViolation])
  exact (by decide : ¬0 ≤ (encode 0 20 10 12 11 50).h) t

theorem cubic_obstruction :
    (∀ r ∈ curvedViolation, 0 ≤ r.h) ∧ ¬Supports curvedViolation := by
  have h : ∀ r ∈ curvedViolation, Valid 40 r := by
    simp only [curvedViolation, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> decide
  rw [polar_iff curvedViolation 40 (by decide) h]
  constructor
  · simp only [curvedViolation, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> decide
  · intro hs
    exact (by decide : ¬cap curvedViolation ≤ 40) hs.2
/- Exact quadratic identities behind the scalar reduction. -/
theorem introduce_scalar (a s : Int) :
    a^2-2*a*s = (a-s)^2-s^2 := by polynomial

theorem clip_difference (p a t x : Int) :
    p*x^2-2*a*x-(p*t^2-2*a*t) =
      p*(t-x)^2+2*(a-p*t)*(t-x) := by polynomial

theorem clipped_min (p a t x : Int) (hp : 0 ≤ p) (h : p*t ≤ a) (hx : x ≤ t) :
    p*t^2-2*a*t ≤ p*x^2-2*a*x := by
  have b := Int.mul_nonneg hp (Int.sq_nonneg (t-x))
  have c := Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 2)
    (show 0 ≤ a-p*t by omega)) (show 0 ≤ t-x by omega)
  have := clip_difference p a t x
  omega

theorem free_min (p a t x : Int) (hp : 0 ≤ p) (h : p*t = a) :
    p*t^2-2*a*t ≤ p*x^2-2*a*x := by
  have b := Int.mul_nonneg hp (Int.sq_nonneg (t-x))
  have := clip_difference p a t x
  rw [h, Int.sub_self, Int.mul_zero, Int.zero_mul] at this
  omega

end Stability
