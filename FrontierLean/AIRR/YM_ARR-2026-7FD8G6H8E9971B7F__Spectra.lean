import Init

/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7FD8G6H8E9971B7F/
  Paper: What Gaussian eigenvalues remember about a hyperbolic polynomial
  Source: papers/2026/12/7F/ARR-2026-7FD8G6H8E9971B7F/src/lean/Spectra.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

namespace Spectra
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

local macro "expandZ" : tactic => `(tactic|(
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
    Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  <;> try simp only [← Int.mul_assoc]
  <;> omega))

/- Isserlis recurrence. Pair the first letter with one of the
remaining left or right letters, with covariance p, s, q. -/
def wick (p q s : Int) : Nat → Nat → Int
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, j+2 => (j+1 : Nat) * q * wick p q s 0 j
  | 1, 0 => 0
  | i+2, 0 => (i+1 : Nat) * p * wick p q s i 0
  | 1, j+1 => (j+1 : Nat) * s * wick p q s 0 j
  | i+2, j+1 => (i+1 : Nat) * p * wick p q s i (j+1) +
               (j+1 : Nat) * s * wick p q s (i+1) j
termination_by i j => i+j

theorem fourth (p q s : Int) :
    wick p q s 2 2 = p*q + 2*s^2 := by
  simp [wick]
  expandZ

theorem sixth (p q s : Int) :
    wick p q s 3 3 = 9*p*q*s + 6*s^3 := by
  simp [wick]
  expandZ

structure Pair where
  p : Int
  q : Int
  s : Int
  weight : Int

def total {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + total f xs

def cov (t : Int) (x : Pair) := x.weight * wick x.p x.q (t*x.s) 3 3
def energy (x : Pair) := x.weight * (9*x.s*wick x.p x.q x.s 2 2)
def first (x : Pair) := x.weight * (9*x.p*x.q*x.s)

theorem covariance (t : Int) (xs : List Pair) :
    total (cov t) xs = t^3 * total (cov 1) xs + (t-t^3)*total first xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, ih, cov, first, sixth]
    expandZ

theorem dirichlet (xs : List Pair) :
    total energy xs = 3*total (cov 1) xs - 2*total first xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, ih, energy, cov, first, fourth, sixth]
    expandZ

theorem defect (t B : Int) (xs : List Pair) :
    (t-t^3)*(9*B-total energy xs) =
    (t-t^3)*(9*B-3*total (cov 1) xs) +
    2*(total (cov t) xs-t^3*total (cov 1) xs) := by
  rw [covariance t xs, dirichlet]
  expandZ

/- Algebraic core of the averaged square defect on a matrix slice. -/
structure Entry where
  b : Int
  square : Int

def norm (x : Entry) := x.b^2
def cross (x : Entry) := x.b*x.square
def fourthPower (x : Entry) := x.square^2
def errorSq (x : Entry) := (x.b-x.square)^2

theorem squares (xs : List Entry) :
    total errorSq xs = total norm xs - 2 * total cross xs + total fourthPower xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, ih, norm, cross, fourthPower, errorSq]
    expandZ

theorem squares_nonneg (xs : List Entry) : 0 ≤ total errorSq xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => exact Int.add_nonneg (Int.sq_nonneg _) ih

theorem squares_zero (xs : List Entry) :
    total errorSq xs = 0 ↔ ∀ x ∈ xs, x.b = x.square := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hz : errorSq x = 0 ↔ x.b = x.square := by
      simp only [errorSq, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_eq_zero]
      rw [or_self, Int.sub_eq_zero]
    have hu : 0 ≤ errorSq x := Int.sq_nonneg _
    have hv := squares_nonneg xs
    rw [total, List.forall_mem_cons, ← ih, ← hz]
    constructor
    · intro he; constructor <;> omega
    · intro he; omega

theorem slice_bound (xs : List Entry) (h : total cross xs = total norm xs) :
    total norm xs ≤ total fourthPower xs ∧
    (total norm xs = total fourthPower xs ↔ ∀ x ∈ xs, x.b = x.square) := by
  rw [← squares_zero]
  have z := squares xs
  have v := squares_nonneg xs
  constructor
  · omega
  · constructor <;> intro he <;> omega

/- Leading coefficient of D J' + (beta - 1) J D'.
Coefficients are stored highest degree first. -/
def derivative : List Int → List Int
  | [] => []
  | a :: xs => (xs.length : Int)*a :: derivative xs

def addCoeffs : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys => (a+b) :: addCoeffs xs ys

def scale (k : Int) (xs : List Int) := xs.map (fun x => k*x)

def multiply : List Int → List Int → List Int
  | [], _ => []
  | a :: xs, ys => addCoeffs (scale a ys) (0 :: multiply xs ys)

def transport (p q : Int) (D J : List Int) :=
  addCoeffs (scale q (multiply D (derivative J)))
            (scale (p-q) (multiply J (derivative D)))

theorem leading (p q d j : Int) (ds js : List Int) :
    (transport p q (d::ds) (j::js)).head? =
    some (d*j*(q*js.length + (p-q)*ds.length)) := by
  simp only [transport, derivative, multiply, scale, List.map_cons, addCoeffs,
    List.head?_cons, Option.some.injEq]
  expandZ

theorem obstruction (p q d j : Int) (ds js : List Int)
    (hd : d ≠ 0) (hj : j ≠ 0) (hD : 0 < ds.length)
    (hq : 0 < q) (hb : q < p) :
    (transport p q (d::ds) (j::js)).head? ≠ some 0 := by
  rw [leading]
  have m := Int.mul_nonneg (Int.le_of_lt hq) (Int.natCast_nonneg js.length)
  have n : 0 < (p-q)*(ds.length : Int) := Int.mul_pos (by omega) (by omega)
  simp only [ne_eq, Option.some.injEq, Int.mul_eq_zero]
  omega

theorem branch_multiplicity (k j p q : Int)
    (hk : k > 0) (hp : 0 < p) (hq : 0 < q)
    (hord : k-1 ≤ j) (h : q*j = (q-p)*k) :
    j = k-1 ∧ q = k*p := by
  have hpos := Int.mul_pos hp hk
  rw [Int.sub_mul] at h
  have hlt : j < k := by
    apply Int.lt_of_not_ge
    intro ht
    have g := Int.mul_le_mul_of_nonneg_left (show k ≤ j by omega) (by omega : 0 ≤ q)
    omega
  have e : j = k-1 := by omega
  rw [e, Int.mul_sub, Int.mul_one] at h
  rw [Int.mul_comm k p]
  exact ⟨e, by omega⟩

/- Endpoint of the cubic comparison. H is eight times the primitive
of the spherical quantile on the unit interval about zero. -/
def H (L x : Int) := 6*L^2*x^2 - x^4
def h (L x : Int) := 3*L^2*x-x^3
def potential (L x : Int) := 4*x*h L x - H L x

theorem quantile (L u t : Int) :
    h L u - h L t = (u-t)*(3*L^2-u^2-u*t-t^2) := by unfold h; expandZ

theorem slope (L u t : Int) (hu : u^2 ≤ L^2) (ht : t^2 ≤ L^2) :
    0 ≤ 3*L^2-u^2-u*t-t^2 ∧ 3*L^2-u^2-u*t-t^2 ≤ 3*L^2 := by
  have sub : (u-t)^2 = u^2-2*u*t+t^2 := by expandZ
  have add : (u+t)^2 = u^2+2*u*t+t^2 := by expandZ
  have s := Int.sq_nonneg (u-t)
  have a := Int.sq_nonneg (u+t)
  have i := Int.sq_nonneg u
  have j := Int.sq_nonneg t
  rw [Int.mul_assoc 2 u t] at sub add
  constructor <;> omega

theorem convexity (L u v : Int) (hu : u^2 ≤ L^2) (hv : v^2 ≤ L^2) :
    4*h L u*(v-u) ≤ H L v-H L u := by
  have sub : (u-v)^2 = u^2-2*(u*v)+v^2 := by expandZ
  have s := Int.sq_nonneg (u-v)
  have pos : 0 ≤ 6*L^2-3*u^2-2*(u*v)-v^2 := by omega
  have eqn : H L v-H L u-4*h L u*(v-u) =
      (v-u)^2*(6*L^2-3*u^2-2*(u*v)-v^2) := by unfold H h; expandZ
  have z := Int.mul_nonneg (Int.sq_nonneg (v-u)) pos
  omega

theorem smoothness (L v t : Int) :
    H L v - H L t ≤ 4*h L t*(v-t) + 6*L^2*(v-t)^2 := by
  have eqn : 4*h L t*(v-t) + 6*L^2*(v-t)^2 - (H L v-H L t) =
      (v-t)^2*((v+t)^2+2*t^2) := by unfold H h; expandZ
  have pos : 0 ≤ (v+t)^2+2*t^2 := by
    have := Int.sq_nonneg (v+t)
    have := Int.sq_nonneg t
    omega
  have z := Int.mul_nonneg (Int.sq_nonneg (v-t)) pos
  omega

theorem between (L u t v : Int) (hl : 0 < L)
    (hu : u^2 ≤ L^2) (ht : t^2 ≤ L^2) (step : 3*L^2*(v-t) = h L u-h L t) :
    v^2 ≤ L^2 := by
  have a := slope L u t hu ht
  rw [quantile] at step
  have hl2 : 0 < 3*L^2 := by
    rw [Int.pow_succ, Int.pow_one]; exact Int.mul_pos (by decide) (Int.mul_pos hl hl)
  let k := 3*L^2-u^2-u*t-t^2
  let l := 3*L^2
  have b : k*u+(l-k)*t=l*v := by
    change l*(v-t) = (u-t)*k at step
    rw [Int.mul_sub, Int.mul_comm (u-t), Int.mul_sub] at step
    rw [Int.sub_mul l k]
    omega
  have f : k*(u-v)^2+(l-k)*(t-v)^2 =
      k*u^2+(l-k)*t^2-l*v^2 + 2*v*(l*v-(k*u+(l-k)*t)) := by
    generalize k = x, l = y
    expandZ
  rw [b, Int.sub_self, Int.mul_zero] at f
  have h1 : 0 ≤ k := a.1
  have h2 : 0 ≤ l-k := Int.sub_nonneg.mpr a.2
  have p := Int.mul_nonneg h1 (Int.sq_nonneg (u-v))
  have q := Int.mul_nonneg h2 (Int.sq_nonneg (t-v))
  have x := Int.mul_le_mul_of_nonneg_left hu h1
  have y := Int.mul_le_mul_of_nonneg_left ht h2
  have z : k*L^2+(l-k)*L^2=l*L^2 := by rw [Int.sub_mul l k]; omega
  apply Int.le_of_mul_le_mul_left _ (show 0 < l from hl2)
  omega

theorem stability (L u t v : Int) (hl : 0 < L)
    (hu : u^2 ≤ L^2) (ht : t^2 ≤ L^2) (step : 3*L^2*(v-t) = h L u-h L t) :
    2*(h L u-h L t)^2 ≤
      3*L^2*(potential L u - potential L t - 4*t*(h L u-h L t)) := by
  have p := convexity L u v hu (between L u t v hl hu ht step)
  have q := smoothness L v t
  have r : potential L u - potential L t - 4*t*(h L u-h L t) =
       (H L t-H L u - 4*h L u*(v-u)) + 4*h L t*(v-t) + 4*(v-t)*(h L u-h L t) := by
    unfold potential
    expandZ
  have s : 4*(v-t)*(h L u-h L t) = 2*(6*L^2*(v-t)^2) := by rw [← step]; expandZ
  have z : 2*(v-t)*(h L u-h L t) ≤ potential L u - potential L t - 4*t*(h L u-h L t) := by
    simp only [Int.mul_assoc 4, Int.mul_assoc 2] at s r p q ⊢
    omega
  have w : 2*(h L u-h L t)^2 = 3*L^2*(2*(v-t)*(h L u-h L t)) := by
    rw [← step]; expandZ
  rw [w]
  exact Int.mul_le_mul_of_nonneg_left z (Int.mul_nonneg (by decide) (Int.sq_nonneg _))

structure Sample where
  u : Int
  t : Int
  v : Int

def gap (L : Int) (s : Sample) := h L s.u - h L s.t

theorem finite_comparison (L : Int) (hl : 0 < L) (xs : List Sample)
    (ok : ∀ s ∈ xs, s.u^2 ≤ L^2 ∧ s.t^2 ≤ L^2 ∧ 3*L^2*(s.v-s.t)=gap L s)
    (equal : total (fun s => potential L s.u) xs = total (fun s => potential L s.t) xs) :
    2*total (fun s => (gap L s)^2) xs ≤
    12*L^2*total (fun s => s.t*(h L s.t-h L s.u)) xs := by
  suffices w : 2*total (fun s => (gap L s)^2) xs ≤
      3*L^2*(total (fun s => potential L s.u) xs - total (fun s => potential L s.t) xs)
      + 12*L^2*total (fun s => s.t*(h L s.t-h L s.u)) xs by
    rwa [equal,Int.sub_self,Int.mul_zero,Int.zero_add] at w
  clear equal
  induction xs with
  | nil => simp only [total,Int.sub_self,Int.mul_zero,Int.zero_add,Int.le_refl]
  | cons s xs ih =>
    have h0 := ok s List.mem_cons_self
    have h1 := stability L s.u s.t s.v hl h0.1 h0.2.1 h0.2.2
    have h2 := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    have eqn : ∀ a b c d t u v z : Int,
        3*L^2*((a+b)-(c+d))+12*L^2*(t*(v-u)+z) =
        3*L^2*(a-c-4*t*(u-v)) + (3*L^2*(b-d)+12*L^2*z) := by
      clear h1 h2 h0 ok ih
      intros; expandZ
    simp only [total]
    rw [eqn, Int.mul_add]
    exact Int.add_le_add h1 h2

theorem spherical_discriminant (t b : Int) :
    4*(t^2+b)^3 - (2*t^3+3*t*b)^2 = b^2*(3*t^2+4*b) := by expandZ

theorem primitive (t : Int) : potential 1 t = 6*t^2-3*t^4 := by
  unfold potential H h; expandZ

theorem centered_cube (x y : Int) :
    x^3+y^3+(-x-y)^3 = 3*x*y*(-x-y) := by expandZ

theorem cube_variance (m n r b Q : Int) (hn : 2*n = 2*r+b*r*(r-1))
    (hm : m=n-1) (hq : 2*r*Q = m*(6*r-6+b*r*(2*r-3))) :
    2*r*(3*Q)-6*m*(m+2) = 3*m*(4+b*r)*(r-2) := by
  have eqn : 2*r*(3*Q)-6*m*(m+2)-3*m*(4+b*r)*(r-2) =
      3*(2*r*Q-m*(6*r-6+b*r*(2*r-3))) +
      3*m*(2*r+b*r*(r-1)-2*n) + 6*m*(n-1-m) := by
    expandZ
  rw [hq, hn.symm, ← hm, Int.sub_self, Int.sub_self, Int.sub_self] at eqn
  simp only [Int.mul_zero] at eqn
  omega

def pathSum (r : Int) : Nat → Int
  | 0 => 0
  | j+1 => pathSum r j + (r-2*((j : Int)+1))^2

theorem path_formula (r : Int) (k : Nat) :
    3*pathSum r k =
    k*(3*r^2-6*r*(k+1)+2*(k+1)*(2*(k : Int)+1)) := by
  induction k with
  | zero => simp [pathSum]
  | succ k ih =>
    rw [pathSum, Int.mul_add, ih, Int.natCast_succ]
    expandZ

theorem path_norm (k : Nat) :
    3*pathSum (k+1) k = ((k : Int)+1)*k*((k : Int)-1) := by
  rw [path_formula]
  expandZ

theorem bridge (a c t : Int) :
    (t^3*c+(t-t^3)*a)^2 - (t^3*c)^2 - 2*t^3*c*((t-t^3)*a)
    = (t-t^3)^2*a^2 := by expandZ


def mass (L : Int) : Nat → Int
  | 0 => 0
  | k+1 => mass L k + (((k : Int)+1)*(L-((k : Int)+1)))^2

def diff (L : Int) : Nat → Int
  | 0 => 0
  | k+1 => diff L k + (L+1-2*((k : Int)+1))^2

theorem window_step (L j : Int) :
    j*(L-j) - (j-1)*(L-(j-1)) = L+1-2*j := by rw [Int.two_mul]; expandZ <;> omega

theorem mass_sum (L : Int) (n : Nat) :
    30*mass L n = (n : Int)*(n+1)*(10*L^2*n+5*L^2-15*L*n^2-15*L*n+
    6*(n : Int)^3+9*(n : Int)^2+n-1) := by
  induction n with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass,Int.mul_add,ih,Int.natCast_succ]
    expandZ

theorem diff_sum (L : Int) (n : Nat) :
    3*diff L n = (n : Int)*(3*L^2-6*L*n+4*(n : Int)^2-1) := by
  induction n with
  | zero => simp [diff]
  | succ k ih =>
    rw [diff,Int.mul_add,ih,Int.natCast_succ]
    expandZ

theorem chord (n : Nat) :
    ((n : Int)^2+1)*diff n n = 10*mass n n := by
  apply Int.eq_of_mul_eq_mul_left (show (3 : Int) ≠ 0 by decide)
  rw [Int.mul_left_comm, diff_sum, ← Int.mul_assoc 3 10,
      show (3 : Int)*10=30 by decide, mass_sum]
  expandZ

/- The endpoint comparison in degree three, beta = p/q.
For a normalized odd cubic the two possible contact orders are 1 and 2. -/
theorem cubic_orders (p q k a b : Int) (hp : 0 < p)
    (unit : a+b=q) (orders : k=1 ∨ (k=2 ∧ 3*a+b=0))
    (mass_eq : q+3*p = k*(q+p)) :
    p=q ∧ 2*a = -q ∧ 2*b=3*q := by
  rcases orders with h | ⟨h,h'⟩
  · rw [h,Int.one_mul] at mass_eq; omega
  · rw [h,Int.two_mul] at mass_eq
    exact ⟨by omega,by omega,by omega⟩

/- Power of the Laplace parameter after pinning the middle roots. -/
theorem pinned_power (k p q : Int) (hk : k > 0)
    (tail : 2*p*k^2-p*k*(k-1)-2*q*k = 0) : p*(k+1) = 2*q := by
  apply Int.eq_of_mul_eq_mul_left (show k ≠ 0 by omega)
  have f : k*(p*(k+1)) - k*(2*q) = 2*p*k^2-p*k*(k-1)-2*q*k := by expandZ
  omega

theorem median_dimension (k n : Int) (hk : 0 < k)
    (dim : (k+1)*n = (2*k+1)*(k+1)+2*k*(2*k+1)) : k = 1 ∧ n = 6 := by
  have f : (k+1)*(n-(6*k-1)) =
      (k+1)*n - ((2*k+1)*(k+1)+2*k*(2*k+1))+2 := by expandZ
  rw [dim, Int.sub_self, Int.zero_add] at f
  have d : 0 < n-(6*k-1) := by
    apply Int.lt_of_mul_lt_mul_left _ (show 0 ≤ k+1 by omega)
    rw [Int.mul_zero, f]; decide
  have z := Int.mul_le_mul_of_nonneg_left (show 1 ≤ n-(6*k-1) by omega)
      (show 0 ≤ k+1 by omega)
  rw [Int.mul_one, f] at z
  have a : k=1 := by omega
  rw [a, show (1 : Int)+1=2 by decide] at f
  exact ⟨a,by omega⟩

theorem axial_factor (w t b : Int) :
    w^3-3*(t^2+b)*w-(2*t^3+3*t*b) = (w+t)*(w^2-w*t-2*t^2-3*b) := by
  expandZ

end Spectra
