/-
  Upgraded to immutable v3 (TEP-BUILDER v2 Sprint 12) from AIRR.SCIENCE:
  https://airr.science/papers/ARR-2026-6P3ND99XHZ8X7VZB/
  Paper: Global minimality and rigidity of planar type-I vortices in every degree
  Source: papers/2026/12/6P/ARR-2026-6P3ND99XHZ8X7VZB/versions/v3/src/package/lean/Vortex.lean (2026-12-30)
  Review: Triple-provider accept (GPT-6.3-Astra 9.3/10, Gemini Helium 9.4/10, Opus 8.8/10)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice, 26 theorems)
-/

/-
Lluis Eriksson. Algebra for the planar type-I variational problem.
The list Cauchy inequality below is adapted from FamilyLean.Spectral.NeumannPolyaWin
(ARR-2026-4GVGBJCGVH83D9YE, MIT, commit 789e59fe351c48c879b914071f3484dce6317267),
itself adapted from QuantumInfo.ASMWProductRefute2 (ARR-2026-2Y1DWGTNGJ8VBBPR).
-/
import Init

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
namespace Vortex

/-- Move a numeral factor out of a sorted monomial. -/
theorem pull (a b : Int) (n : Nat) [OfNat Int n] :
    a * (b * no_index (OfNat.ofNat n : Int)) = (a * b) * (OfNat.ofNat n : Int) :=
  (Int.mul_assoc _ _ _).symm

/-- Integer polynomial identities by distributing, sorting monomials and `omega`.
    Unlike `grind`, this route does not use `Classical.choice`. -/
macro "int_ring" : tactic => `(tactic|
  (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
     Int.mul_comm, Int.mul_left_comm, Int.mul_neg, Int.neg_mul, Int.one_mul, Int.mul_one] <;>
   (try simp only [pull]) <;> omega))

/-- Sum of an integer list. -/
def sum1 : List Int -> Int
  | [] => 0
  | x :: xs => x + sum1 xs

/-- Sum of squares of an integer list. -/
def sum2 : List Int -> Int
  | [] => 0
  | x :: xs => x * x + sum2 xs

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

/-- Total projection defect for an arbitrary collection of level bins. -/
def loss : List (List Int) → Int
  | [] => 0
  | xs :: more => ((xs.length : Int) * sum2 xs - sum1 xs * sum1 xs) + loss more

theorem projection_nonneg : ∀ blocks : List (List Int), 0 ≤ loss blocks
  | [] => Int.le_refl _
  | xs :: more => Int.add_nonneg (Int.sub_nonneg.mpr (cauchy_schwarz_list xs))
      (projection_nonneg more)

/-- X + y²/X minus t + y²/t on the increasing branch, times X t. -/
theorem envelope_identity (x t y : Int) :
    t*(x*x+y*y) - x*(t*t+y*y) = (x-t)*(t*(x-t)+(t-y)*(t+y)) := by
  int_ring

/-- Cleared sharp lower envelope, including strictness in X on the active branch. -/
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
    by_cases eq : x = t
    · exact eq
    · have ht' := Int.mul_pos htp (show 0 < x-t by omega)
      have hpos := Int.mul_pos (show 0 < x-t by omega)
        (show 0 < t*(x-t)+(t-y)*(t+y) by omega)
      omega

theorem slack (x y : Int) : 2*x*y ≤ x*x+y*y := by
  have h := sq_nonneg_int (x-y)
  have e : (x-y)*(x-y) = x*x+y*y-2*x*y := by int_ring
  omega

/-- Atomic form of the multiplier argument. An admissible transfer removes mass
from an occupied site i and adds it at any site j. The primitive g has already
been subtracted from the marginal costs in the transfer inequality. -/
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
  by_cases pos : 0 < v j
  · have rev := transfer j i pos
    exact ⟨by omega, fun _ => by omega, by omega⟩
  · have flat := hflat j (by omega)
    exact ⟨by omega, fun h => absurd h pos, by omega⟩

/-- Duality gap at an arbitrary nonnegative slope parameter B,
    after clearing the denominator 2 s z. Here X = s v and Y = z p.
    The inequality is tight at B = max (X-Y) 0. -/
theorem dual_envelope (X Y B : Int) (hb : 0 ≤ B) :
    2*B*(X-Y)-B*B ≤ max (X-Y) 0 * max (X-Y) 0 ∧
    (2*B*(X-Y)-B*B = max (X-Y) 0 * max (X-Y) 0 ↔ B = max (X-Y) 0) := by
  by_cases h : Y ≤ X
  · have hm : max (X-Y) 0 = X-Y := by omega
    rw [hm]
    have he : (X-Y)*(X-Y) - (2*B*(X-Y)-B*B) = (X-Y-B)*(X-Y-B) := by int_ring
    have hs := sq_nonneg_int (X-Y-B)
    constructor
    · omega
    · constructor
      · intro eq
        have h0 : (X-Y-B)*(X-Y-B) = 0 := by omega
        have hz := Int.mul_eq_zero.mp h0
        omega
      · intro eq
        rw [eq]
        int_ring
  · have hm : max (X-Y) 0 = 0 := by omega
    rw [hm, Int.zero_mul]
    by_cases h0 : B = 0
    · subst B
      rw [Int.mul_zero, Int.zero_mul, Int.mul_zero, Int.sub_zero]
      exact ⟨Int.le_refl 0, fun _ => rfl, fun _ => rfl⟩
    · have hpos := Int.mul_pos (show 0 < 2*B by omega) (show 0 < Y-X by omega)
      have hs := sq_nonneg_int B
      have he : 2*B*(Y-X) = -(2*B*(X-Y)) := by int_ring
      exact ⟨by omega, fun h => absurd h (by omega), fun h => absurd h h0⟩

/-- On taking the active side limit, 2 s d'' = -(1-λ) z p.
    l/q = λ. Scale the left hand side by q. -/
theorem contact_obstruction (q l z p curvature : Int)
    (hlt : l < q) (hz : 0 < z) (hp : 0 < p)
    (he : curvature = l*z*p - q*z*p) : curvature < 0 := by
  have h := Int.mul_pos (Int.mul_pos (show 0 < q-l by omega) hz) hp
  have e : (q-l)*z*p = q*z*p-l*z*p := by int_ring
  omega

/-- Rational trial with z=(1+s)/2 and 8p=8n-2s+s². -/
theorem trial_clearance (n r t : Int) (hn : 1 ≤ n) (hr : 0 ≤ r) (ht : r ≤ t)
    (htp : 0 < t) :
    8*r*t*t < (t+r)*(8*n*t*t-2*r*t+r*r) := by
  have e : (t+r)*(8*n*t*t-2*r*t+r*r) - 8*r*t*t =
      (t+r)*(8*(n-1)*t*t + (t-r)*(t-r)) + (7*(t-r)+6*r)*t*t := by int_ring
  have h := Int.mul_nonneg (show 0 ≤ t+r by omega)
    (Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ 8*(n-1) by omega)
      (show 0 ≤ t by omega)) (show 0 ≤ t by omega)) (sq_nonneg_int (t-r)))
  have hp := Int.mul_pos (Int.mul_pos (show 0 < 7*(t-r)+6*r by omega) htp) htp
  omega

/-- Defect in the two-point lattice sorting of the angular term. -/
theorem lattice (z w p q : Int) (hz : z ≤ w) (hp : p ≤ q) (h : 0 ≤ p) :
    z*q*q + w*p*p ≤ z*p*p + w*q*q := by
  have he : z*p*p + w*q*q - (z*q*q + w*p*p) = (w-z)*(q-p)*(q+p) := by int_ring
  have hnn := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ w-z by omega)
     (show 0 ≤ q-p by omega)) (show 0 ≤ q+p by omega)
  omega

/-- Decrease of the scaled active penalty for every enlargement m/n > 1.
    The positive part is taken *after* scaling the flux. -/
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

/-- The surface estimate after normalizing e/a = E/(Q T), 1-a = B/Q, z = Z/T. -/
theorem interface_square (E B Q Z T : Int)
    (hb : 0 ≤ B) (hq : B ≤ Q) (hz : 0 ≤ Z) (ht : 2*Z ≤ T) :
    Q*B*Z*T ≤ 16*E*E - 8*B*Z*E + 4*B*Q*Z*(T-Z) := by
  have he : 16*E*E - 8*B*Z*E + 4*B*Q*Z*(T-Z) - Q*B*Z*T =
      (4*E-B*Z)*(4*E-B*Z) + B*Z*(3*Q*(T-2*Z)+(2*Q-B)*Z) := by int_ring
  have h := Int.add_nonneg (sq_nonneg_int (4*E-B*Z))
    (Int.mul_nonneg (Int.mul_nonneg hb hz) (Int.add_nonneg
      (Int.mul_nonneg (show 0 ≤ 3*Q by omega) (show 0 ≤ T-2*Z by omega))
      (Int.mul_nonneg (show 0 ≤ 2*Q-B by omega) hz)))
  omega

/-- k=r/t and minimizer u/v for (2 k²+n)/(2 k+1), n v² = 2 u(u+v). -/
theorem optimize (n r t u v : Int) (h : n*v*v = 2*u*(u+v)) :
    0 ≤ (2*r*r+n*t*t)*v*v - 2*u*v*t*(2*r+t) := by
  have he : (2*r*r+n*t*t)*v*v - 2*u*v*t*(2*r+t) =
      2*((r*v-u*t)*(r*v-u*t)) + t*t*(n*v*v-2*u*(u+v)) := by int_ring
  rw [he, h, Int.sub_self, Int.mul_zero, Int.add_zero]
  exact Int.mul_nonneg (by decide) (sq_nonneg_int _)

/-- Binding after clearing a common energy denominator. -/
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
    simp only [mass, cost, Nat.add_zero, Int.add_zero]
    exact step a b ha hb
  | cons c cs ih =>
    have hc : 0 < c := ht c (by simp)
    have hcs := ih b c hb hc (fun i h => ht i (List.mem_cons_of_mem _ h))
    have hm : 0 < mass (b :: c :: cs) := by simp only [mass]; omega
    exact Int.lt_trans (step a _ ha hm) (Int.add_lt_add_left hcs _)

/-- Example with a genuine strict rate function, in addition to the universal theorem. -/
theorem rate_example (i j : Nat) (_hi : 0 < i) (hij : i < j) :
    (i:Int)*((j:Int)+1) < (j:Int)*((i:Int)+1) := by
  rw [Int.mul_add, Int.mul_add, Int.mul_comm (i:Int) (j:Int), Int.mul_one, Int.mul_one]
  omega

/-! ### Additions in version 3 -/

/-- The full square completion behind the improved lower bound, after the same
normalization as `interface_square`: h/a = E/(Q T), 1-a = B/Q, z = Z/T.
The retained term is nonnegative up to z = 4/(4+(1-a)), which is at least 4/5. -/
theorem interface_sharp (E B Q Z T : Int) :
    B*Z*(4*Q*T-(4*Q+B)*Z) ≤ 16*E*E - 8*B*Z*E + 4*B*Q*Z*(T-Z) := by
  have he : 16*E*E - 8*B*Z*E + 4*B*Q*Z*(T-Z) - B*Z*(4*Q*T-(4*Q+B)*Z) =
      (4*E-B*Z)*(4*E-B*Z) := by int_ring
  have h := sq_nonneg_int (4*E-B*Z)
  omega

/-- The retained density is nonnegative through z = 4/5. -/
theorem retained_nonneg (B Q Z T : Int) (hb : 0 ≤ B) (hq : B ≤ Q)
    (hz : 0 ≤ Z) (ht : 5*Z ≤ 4*T) : 0 ≤ B*Z*(4*Q*T-(4*Q+B)*Z) := by
  have he : 4*Q*T-(4*Q+B)*Z = Q*(4*T-5*Z)+(Q-B)*Z := by int_ring
  rw [he]
  exact Int.mul_nonneg (Int.mul_nonneg hb hz) (Int.add_nonneg
    (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) hz))

/-- 27(4+b)^2 < (1+b)(8-b)^3 for b = B/Q in [0,1]: this gives the constant 1/6. -/
theorem sixth_constant (B Q : Int) (hb : 0 ≤ B) (hq : B ≤ Q) (hQ : 0 < Q) :
    27*(Q*Q)*((4*Q+B)*(4*Q+B)) < (Q+B)*((8*Q-B)*((8*Q-B)*(8*Q-B))) := by
  have he : (Q+B)*((8*Q-B)*((8*Q-B)*(8*Q-B))) - 27*(Q*Q)*((4*Q+B)*(4*Q+B)) =
      11*(Q*Q*(Q*Q)) + (Q-B)*(69*(Q*Q*Q)+151*(B*(Q*Q))+22*(B*Q*(Q-B))+B*B*B) := by int_ring
  have q0 : 0 ≤ Q := by omega
  have h1 := Int.mul_pos (Int.mul_pos hQ hQ) (Int.mul_pos hQ hQ)
  have h2 := Int.mul_nonneg (Int.mul_nonneg q0 q0) q0
  have h3 := Int.mul_nonneg hb (Int.mul_nonneg q0 q0)
  have h4 := Int.mul_nonneg (Int.mul_nonneg hb q0) (show 0 ≤ Q-B by omega)
  have h5 := Int.mul_nonneg (Int.mul_nonneg hb hb) hb
  have h6 := Int.mul_nonneg (show 0 ≤ Q-B by omega)
    (show 0 ≤ 69*(Q*Q*Q)+151*(B*(Q*Q))+22*(B*Q*(Q-B))+B*B*B by omega)
  omega

/-- (5-a)^2 ≤ 16(2-a) for a = A/Q in [0,1]: the asymptotic constant is at least √2/3. -/
theorem asymptotic_constant (A Q : Int) (ha : 0 ≤ A) (hq : A ≤ Q) :
    (5*Q-A)*(5*Q-A) ≤ 16*Q*(2*Q-A) := by
  have he : 16*Q*(2*Q-A) - (5*Q-A)*(5*Q-A) = (Q-A)*(7*Q+A) := by int_ring
  have h := Int.mul_nonneg (show 0 ≤ Q-A by omega) (show 0 ≤ 7*Q+A by omega)
  omega

/-- Terminal flux `l` of a power trial, cleared by 2k(2k+1)^2. The left side is the
    cost at `l`, the right side the cost at the optimal l = k-2bk^2/(2k+1). -/
theorem terminal_flux (n k l b : Int) :
    2*k*(2*k+1)*b*(2*k*k+n) - 4*b*b*(k*k*k*k) ≤
      2*k*(2*k+1)*b*(2*k*l+n) + (2*k+1)*(2*k+1)*((k-l)*(k-l)) ∧
    (2*k*(2*k+1)*b*(2*k*k+n) - 4*b*b*(k*k*k*k) =
      2*k*(2*k+1)*b*(2*k*l+n) + (2*k+1)*(2*k+1)*((k-l)*(k-l)) ↔
      (2*k+1)*(k-l) = 2*b*k*k) := by
  have he : 2*k*(2*k+1)*b*(2*k*l+n) + (2*k+1)*(2*k+1)*((k-l)*(k-l)) -
      (2*k*(2*k+1)*b*(2*k*k+n) - 4*b*b*(k*k*k*k)) =
      ((2*k+1)*(k-l)-2*b*k*k)*((2*k+1)*(k-l)-2*b*k*k) := by int_ring
  have h := sq_nonneg_int ((2*k+1)*(k-l)-2*b*k*k)
  refine ⟨by omega, ?_, ?_⟩
  · intro e
    have h0 : ((2*k+1)*(k-l)-2*b*k*k)*((2*k+1)*(k-l)-2*b*k*k) = 0 := by omega
    have := Int.mul_eq_zero.mp h0
    omega
  · intro e
    have h0 : (2*k+1)*(k-l)-2*b*k*k = 0 := by omega
    rw [h0] at he
    omega

/-- Touching of ordered scalar or flux profiles of different degrees. If a positive
    multiple of x^2-y^2 is nonnegative while 0 ≤ x ≤ y, the two values agree. -/
theorem touching (c x y : Int) (hc : 0 < c) (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : 0 ≤ c*(x*x-y*y)) : x = y := by
  by_cases e : x = y
  · exact e
  · have hp := Int.mul_pos hc (Int.mul_pos (show 0 < y-x by omega) (show 0 < y+x by omega))
    have he : c*((y-x)*(y+x)) = -(c*(x*x-y*y)) := by int_ring
    omega

/-- Contact sign for a general potential with W'' = w/q < 1/2:
    q (2 s d'') = (2w-q) z p. -/
theorem contact_potential (q w z p curvature : Int) (hw : 2*w < q)
    (hz : 0 < z) (hp : 0 < p) (he : curvature = 2*w*z*p - q*z*p) : curvature < 0 :=
  contact_obstruction q (2*w) z p curvature hw hz hp he

end Vortex
