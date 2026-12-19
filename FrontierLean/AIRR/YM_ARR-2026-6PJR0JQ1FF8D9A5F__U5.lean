import Init
/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6PJR0JQ1FF8D9A5F/
  Paper: Wilson loops, information curvature and Petz horizons: A gauge-curvature dichotomy for continuous SU(N) at fixed spacing
  Source: papers/2026/12/6P/ARR-2026-6PJR0JQ1FF8D9A5F/src/lean/U5.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

set_option warningAsError true
set_option maxHeartbeats 1500000
namespace U5

-- Counts and entropies, after a common change of units.
def lanes : Nat → Nat
  | 0 => 0
  | n+1 => lanes n + (n+1)

theorem doubledLanes (n : Nat) : 2 * lanes n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lanes, Nat.mul_add, ih, Nat.add_mul, Nat.one_mul, Nat.mul_succ n (n+1)]
    omega

theorem charge (n i j : Nat) (hi : i < n) (hj : j < n)
    (h : (i+1) % n = (j+1) % n) : i = j := by
  by_cases a : i+1 = n
  · rw [a, Nat.mod_self] at h
    by_cases b : j+1 = n
    · omega
    · rw [Nat.mod_eq_of_lt (by omega : j+1 < n)] at h
      omega
  · rw [Nat.mod_eq_of_lt (by omega : i+1 < n)] at h
    by_cases b : j+1 = n
    · rw [b, Nat.mod_self] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega : j+1 < n)] at h
      omega

theorem entropyMI (b w s u v : Nat) (single : s=b+2*w)
    (adj : u=b+2*w) (opp : v=b+4*w) :
    2*s-u=b+2*w ∧ 2*s-v=b := by constructor <;> omega

theorem casimirBudget (n c m e scale : Nat) (hc : 2*n*c+scale=n*n*scale)
    (he : e=m*c) : 2*n*e+m*scale=m*(n*n*scale) := by
  rw [← hc, he, Nat.mul_add, Nat.mul_left_comm]

-- The imbalance across parity is a lower bound on adjacent transport.
theorem parityCost (a b outflow inflow other r s : Nat)
    (balance : outflow + b = 2*a + inflow) :
    (2*a-b)*r ≤ (outflow+inflow)*r+other*s := by
  have h := Nat.mul_le_mul_right r (show 2*a-b ≤ outflow+inflow by omega)
  omega

theorem parityPlan (a b : Nat) (h : b ≤ a) :
    (a-b)+b=a ∧ a+(a-b)=2*a-b ∧ (2*a+b)-(2*a-b)=2*b := by
  constructor
  · omega
  · constructor <;> omega

-- For the opposite pair cancel common mass. Endpoint 2 has supply b,
-- endpoint 0 demand b. Every other move out of 2 or into 0 costs r.
theorem oppositeCost (b direct left right extra r s : Nat)
    (supply : direct+left=b) (demand : direct+right=b) (metric : s ≤ 2*r) :
    b*s ≤ direct*s+(left+right)*r+extra := by
  have t := Nat.mul_le_mul_left left metric
  rw [Nat.mul_left_comm left 2] at t
  have e : right = left := by omega
  rw [e, ← supply, Nat.add_mul, Nat.add_mul]
  omega

theorem uniformRow (n h : Nat) :
    2*(1+(n+1)+2*h)+1 = 2*n+5+4*h ∧
    (2*n+5+4*h)-(2*(n+2+2*h)-1)=2 := by constructor <;> omega

theorem curvatureShift (a b u : Nat) (hb : 0 < b) (hu : 0 < u) :
    (2*b)*(2*a+b) < (2*b)*(2*(a+u)+b) :=
  Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

-- At common eigenvalue denominator, arithmetic minus harmonic.
theorem harmonicGap (x y : Nat) :
    (x+y+y)*(x+y+y)=4*(x+y)*y+x*x := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm y x, Nat.mul_assoc]
  omega

-- n=m+1. D/B is the relative harmonic defect.
def D (m : Nat) := (m+1)*m*m
def B (m : Nat) := (m+1)*(m+1)*m+2

theorem defectGap (m : Nat) : B m = D m + (m+1)*m+2 := by
  unfold B D
  rw [Nat.mul_succ (m+1) m, Nat.add_mul]

theorem horizonStrict (m : Nat) : 3*D m < 4*B m ∧ B m < 4*B m-3*D m := by
  rw [defectGap]
  constructor <;> omega

theorem horizonTest (m p q : Nat) :
    (p+q)*(4*B m-3*D m) ≤ q*(4*B m) ↔
      p*(4*B m-3*D m) ≤ q*(3*D m) := by
  have h := (horizonStrict m).1
  have e := Nat.mul_sub q (4*B m) (3*D m)
  have := Nat.mul_le_mul_left q (show 3*D m ≤ 4*B m by omega)
  rw [Nat.add_mul, e]
  constructor <;> intro step <;> omega

theorem threshold (m : Nat) :
    4*B m-3*D m ≤ 3*D m ↔ 3 ≤ m := by
  cases m with
  | zero => decide
  | succ a =>
    cases a with
    | zero => decide
    | succ b =>
      cases b with
      | zero => decide
      | succ k =>
        rw [defectGap]
        unfold D
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        constructor <;> omega

theorem ranks :
    3*D 1*3=4*B 1-3*D 1 ∧ 3*D 2*11=9*(4*B 2-3*D 2) ∧
    3*D 3*23=27*(4*B 3-3*D 3) := by decide

theorem centerLoss (p q x : Nat) (hx : 0 < x)
    (h : p*x ≤ q*(x-x)) : p=0 := by
  rw [Nat.sub_self, Nat.mul_zero] at h
  by_cases hp : p=0
  · exact hp
  · have := Nat.mul_pos (show 0 < p by omega) hx
    omega

-- Unit weight after clearing t=P/Q and z=d^2.
theorem positiveBranch (z p q : Nat) (hz : 4 ≤ z)
    (ht : 5*q ≤ 6*p) (hq : 0 < q) :
    4*q*q+2*(z*p*q) < 3*(z*p*p)+4*p*q := by
  have a := Nat.mul_le_mul_left (z*p) ht
  have b := Nat.mul_le_mul_right q (Nat.mul_le_mul_right p hz)
  have c := Nat.mul_le_mul_right q ht
  have d := Nat.mul_pos hq hq
  rw [Nat.mul_left_comm (z*p) 5, Nat.mul_left_comm (z*p) 6] at a
  rw [Nat.mul_assoc 4] at b
  rw [Nat.mul_assoc 5, Nat.mul_assoc 6] at c
  rw [Nat.mul_assoc 4, Nat.mul_assoc 4]
  omega

theorem negativeBranch (z p q r : Nat) (hq : 0 < q) (hp : p ≤ q)
    (hr : 3*p=2*q+r) (small : z*r+4*p < 4*q) :
    3*(z*p*p)+4*p*q < 4*q*q+2*(z*p*q) := by
  have s := Nat.mul_lt_mul_of_pos_right small hq
  rw [Nat.add_mul, Nat.mul_assoc z r] at s
  have a := Nat.mul_le_mul_left (z*r) hp
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm r p] at a
  have b := congrArg (fun x => z*p*x) hr
  change z*p*(3*p)=z*p*(2*q+r) at b
  rw [Nat.mul_left_comm (z*p) 3, Nat.mul_add, Nat.mul_left_comm (z*p) 2,
      Nat.mul_assoc z p r] at b
  omega

theorem tailBound (n : Nat) (hn : 3 ≤ n) :
    n*n*(n-3) + 4*(4*n^4+(n-3)) < 4*(6*n^4+(n-3)) := by
  have m := Nat.mul_le_mul_left (n*n) (show n-3 ≤ n*n from
    Nat.le_trans (Nat.sub_le n 3) (by
      have := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
      omega))
  have p := Nat.pow_pos (n := 4) (show 0 < n by omega)
  rw [show n^4=n*n*(n*n) by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]] at p ⊢
  omega

-- A small interface for nonnegative real losses. No division or subtraction.
structure Cone (R : Type) [Add R] [Mul R] [OfNat R 1] [LE R] : Prop where
  refl : ∀ a : R, a ≤ a
  trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  add : ∀ {a b c d : R}, a ≤ b → c ≤ d → a+c ≤ b+d
  mul : ∀ (k : R) {a b : R}, a ≤ b → k*a ≤ k*b
  assoc : ∀ a b c : R, (a*b)*c=a*(b*c)
  dist : ∀ a b c : R, (a+b)*c=a*c+b*c
  unit : ∀ a : R, 1*a=a
  comm : ∀ a b : R, a*b=b*a
  plus : ∀ a b : R, a+b=b+a

variable {R : Type} [Add R] [Mul R] [OfNat R 1] [LE R]

-- Index n denotes n+1 losses. The first loss in the list is the top loss.
def geom (k : R) : Nat → R
  | 0 => 1
  | n+1 => 1 + k*geom k n

def total (d : Nat → R) : Nat → R
  | 0 => d 0
  | n+1 => total d n + d (n+1)

theorem telescope (C : Cone R) (k : R) (d : Nat → R) (n : Nat)
    (h : ∀ i, i < n → k*d (i+1) ≤ d i) :
    geom k n*d n ≤ total d n := by
  induction n with
  | zero => rw [geom, total, C.unit]; exact C.refl _
  | succ n ih =>
    have step := C.mul (geom k n) (h n (by omega))
    have head := C.trans step (ih (fun i hi => h i (by omega)))
    rw [geom, total, C.dist, C.unit, C.comm k, C.assoc]
    have a := C.add (C.refl (d (n+1))) head
    exact C.trans a (by rw [show d (n+1) + total d n = total d n + d (n+1) from C.plus _ _]; exact C.refl _)

theorem horizon (C : Cone R) (k c : R) (d : Nat → R) (n : Nat)
    (h : ∀ i, i < n → k*d (i+1) ≤ d i) (floor : c*total d n ≤ d n) :
    (geom k n*c)*total d n ≤ total d n := by
  rw [C.assoc]
  exact C.trans (C.mul _ floor) (telescope C k d n h)
end U5
