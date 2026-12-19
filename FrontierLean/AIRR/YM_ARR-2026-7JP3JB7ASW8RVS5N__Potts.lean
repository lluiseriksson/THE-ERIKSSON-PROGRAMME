import Init

/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7JP3JB7ASW8RVS5N/
  Paper: The sharp cost of extra updates in the Potts model
  Source: papers/2026/12/7J/ARR-2026-7JP3JB7ASW8RVS5N/src/lean/Potts.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/- Integer certificates and deterministic inequalities in the Potts paper.
   Every ratio in this file is represented by cross multiplication. -/
namespace Potts

def sum3 (f : Nat → Nat) := f 0 + f 1 + f 2

def edge (s i j : Nat) := if i = j then s else 1

def weight (s a b c x y z : Nat) :=
  edge s x a * edge s x b * edge s y b * edge s y c *
  edge s z c * edge s z a * edge 2 x y * edge 2 x z

structure Row where
  w : Nat
  d : Nat
  lk : Nat

def row (s a b c : Nat) : Row :=
  let f := weight s a b c
  let l := fun i => sum3 fun x => sum3 fun j => f x i j
  let k := fun i => sum3 fun x => sum3 fun j => f x j i
  ⟨sum3 l, sum3 (fun i => sum3 fun x => f x i i), sum3 fun i => l i * k i⟩

structure Stats where
  z : Nat
  old : Nat
  fresh : Nat
  den : Nat

def insert (v : Stats) (n : Nat) (r : Row) : Stats :=
  ⟨v.z + n*r.w, v.old + n*r.d, v.fresh*r.w + v.den*n*r.lk, v.den*r.w⟩

def data (s : Nat) : Stats :=
  let a := insert ⟨0,0,0,1⟩ 1 (row s 0 0 0)
  let b := insert a 2 (row s 0 0 1)
  let c := insert b 4 (row s 0 1 1)
  insert c 2 (row s 0 1 2)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem before_crossing : (data 101).fresh < (data 101).old * (data 101).den := by
  decide +kernel

theorem after_crossing : (data 102).old * (data 102).den < (data 102).fresh := by
  decide +kernel

theorem path_bundle :
    4^2 + 2 = 2 * (2*4+1) ∧ (4^2+2)^7 = 128 * (2*4+1)^7 := by
  decide +kernel

abbrev sample := data 128

theorem static_channel :
    sample.z < 3*sample.old ∧ 0 < sample.z ∧
    17609486020150 * (3*sample.old - sample.z) =
    17596447749403 * (2*sample.z) := by
  decide +kernel

theorem block_channel :
    0 < sample.den ∧ sample.fresh < sample.den*sample.z ∧
    101094739178882562876534565934044630248992457579500 *
      (3*sample.fresh - sample.z*sample.den) =
    101019888077859570402658279261940435122041336434963 *
      (2*sample.z*sample.den) := by
  decide +kernel

theorem block_rise :
    6 * (2 * sample.z * sample.den) + 10^9 * (3 * sample.old * sample.den)
    < 10^9 * (3 * sample.fresh) := by
  decide +kernel

theorem tv_margin :
    (3 * 2^256 + 5 * 10^9) * (sample.z * sample.den)
        + 10^9 * 2^256 * (sample.old * sample.den) <
    10^9 * 2^256 * sample.fresh := by
  decide +kernel

theorem single_margin :
    47 * 2^360 * 10^9 < 3 * 2^394 := by
  decide +kernel

/- A detected negative coefficient forces the next row to be nonpositive.
   a,c are positive parts and b,d magnitudes of negative parts. -/
theorem row_propagation (a b c d : Nat) (hb : 0 < b)
    (h : a ≤ b) (cross : c*b ≤ a*d) : c ≤ d := by
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [Nat.mul_comm b c]
  exact Nat.le_trans cross (Nat.mul_le_mul_right d h)

def poly : List Nat → Nat → Nat
  | [], _ => 0
  | a::v, x => a + x * poly v x

theorem poly_bound (v : List Nat) (x : Nat) (hx : 0 < x) :
    poly v x ≤ v.sum * x ^ v.length := by
  induction v with
  | nil => simp [poly]
  | cons a v ih =>
    rw [poly, List.sum_cons, List.length_cons, Nat.add_mul]
    apply Nat.add_le_add (Nat.le_mul_of_pos_right a (Nat.pow_pos hx))
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ x]
    exact Nat.mul_le_mul_left x ih

theorem leading_dominates (v : List Nat) (x n : Nat)
    (h : v.sum < x) (hn : 0 < n) :
    poly v x < n * x ^ (v.length + 1) := by
  have hx : 0 < x := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have g := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (n := v.length) hx)
  rw [Nat.mul_comm x, ← Nat.pow_succ] at g
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (poly_bound v x hx) g)
    (by rw [Nat.mul_comm n]; exact Nat.le_mul_of_pos_right _ hn)

theorem potts_leading (h u : Nat) (v : List Nat) (x : Nat) (big : v.sum < x) :
    poly v x < ((h+1)*(u+1)^2*(u+2)^4) * x ^ (v.length+1) := by
  exact leading_dominates v x _ big
    (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _)))
      (Nat.pow_pos (Nat.succ_pos _)))

/- Bounds on the covariance of two response vectors at small size. -/
theorem edge_tilt_cross (p q d : Nat) (m : Nat) (h : p+q ≤ m+d) :
    d*p+d*q ≤ d*m+d*d := by
  rw [← Nat.mul_add, ← Nat.mul_add]
  exact Nat.mul_le_mul_left d h

theorem edge_tilt_square (v : List Nat) :
    (v.map (fun d => d*d)).sum ≤ v.sum*v.sum := by
  induction v with
  | nil => simp
  | cons a v ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mul, Nat.mul_add a, Nat.mul_add v.sum]
    omega

theorem tail_dot (xs ys : List Nat) (k : Nat) (he : xs.length = ys.length)
    (h : ∀ y ∈ ys, y ≤ k) :
    (List.zipWith Nat.mul xs ys).sum ≤ xs.sum*k := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at he
      simp only [List.zipWith, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left x (h y (by simp)))
        (ih ys he (fun z hz => h z (by simp [hz])))

theorem response_dot (a b c d : Nat) (xs ys : List Nat)
    (he : xs.length = ys.length) (hx : a = b + xs.sum)
    (hy : ∀ y ∈ ys, y ≤ c) :
    (List.zipWith Nat.mul xs ys).sum ≤ a*c+b*d := by
  rw [hx, Nat.add_mul]
  have := tail_dot xs ys c he hy
  omega

/- Products of colour symmetric channels, in numerator units.
   A row has entry d on the diagonal and o elsewhere. -/
def diag (h d o e p : Nat) := d*e+(h+1)*o*p
def off (h d o e p : Nat) := d*p+o*e+h*o*p

theorem contrast (h d o e p : Nat) :
    diag h d o e p + d*p+o*e = off h d o e p + d*e+o*p := by
  unfold diag off
  rw [Nat.succ_mul, Nat.add_mul]
  omega

theorem normalized (h d o e p : Nat) :
    diag h d o e p + (h+1)*off h d o e p =
    (d+(h+1)*o)*(e+(h+1)*p) := by
  simp only [diag, off, Nat.succ_mul, Nat.mul_add,
    Nat.mul_left_comm, Nat.mul_comm]
  omega

theorem channel_gain (h d o e p : Nat) (hd : o ≤ d) (he : p ≤ e) :
    diag h d o e p - off h d o e p = (d-o)*(e-p) := by
  have k := contrast h d o e p
  have h₁ := Nat.mul_le_mul_left d he
  have h₂ := Nat.mul_le_mul_left o he
  have h₃ := Nat.mul_le_mul_right (e-p) hd
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub]
  rw [Nat.mul_sub, Nat.mul_sub] at h₃
  omega

theorem power_separation (a b r k : Nat) (gap : a < b) (hr : 0 < r)
    (hk : k ≠ 0) : (r*a)^k < (r*b)^k :=
  Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left gap hr) hk

theorem steps_bound (f : Nat → Nat) (n b : Nat)
    (h : ∀ i, i < n → f (i+1) ≤ f i + b) : f n ≤ f 0 + n*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u := ih (fun i hi => h i (by omega))
    have v := h n (Nat.lt_succ_self _)
    rw [Nat.succ_mul]
    omega

theorem strict_step (f : Nat → Nat) (n b : Nat)
    (h : f 0 + n*b < f n) : ∃ i, i < n ∧ f i + b < f (i+1) := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    by_cases v : f n + b < f (n+1)
    · exact ⟨n, Nat.lt_succ_self _, v⟩
    · rw [Nat.succ_mul] at h
      obtain ⟨i, hi, hg⟩ := ih (by omega)
      exact ⟨i, by omega, hg⟩

theorem robust_reversal (short long a b err margin : Nat)
    (u : short ≤ a + err) (v : b ≤ long + err)
    (h : a + 2*err + margin < b) : short + margin < long := by
  omega

theorem minorization_power (a k : Nat) (h : 1 < a) :
    2^k * (a-1)^(a*k) ≤ a^(a*k) := by
  have base : 2*(a-1)^a ≤ a^a := by
    -- The stronger binomial estimate below is needed at n = a.
    have bin : ∀ n : Nat, (a-1)^(n+1) + (n+1)*(a-1)^n ≤ a^(n+1) := by
      intro n
      induction n with
      | zero => simp; omega
      | succ n ih =>
        have v := Nat.mul_le_mul_right a ih
        rw [Nat.add_mul, Nat.mul_assoc (n+1)] at v
        have eq : ∀ x : Nat, x * a = x * (a-1) + x := by
          intro x
          rw [Nat.mul_sub, Nat.mul_one]
          have := Nat.le_mul_of_pos_right x (show 0 < a by omega)
          omega
        rw [Nat.pow_succ _ (n+1), Nat.pow_succ a (n+1), Nat.succ_mul]
        rw [eq ((a-1)^(n+1))] at v
        have w := Nat.mul_le_mul_left (n+1)
          (Nat.mul_le_mul_left ((a-1)^n) (Nat.sub_le a 1))
        rw [← Nat.pow_succ, Nat.succ_eq_add_one] at w
        omega
    have t := bin (a-1)
    rw [Nat.sub_add_cancel (show 1 ≤ a by omega)] at t
    have j : (a-1)^a ≤ a*(a-1)^(a-1) := by
      have l := Nat.mul_le_mul_right ((a-1)^(a-1)) (Nat.sub_le a 1)
      rw [Nat.mul_comm (a-1), ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ a by omega)] at l
      exact l
    omega
  rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left base k

/- A separate enumeration retains the initial green constraint. For each
   terminal colour, z is mass at initial green, old is joint mass and
   fresh/den is joint mass across the block refresh. -/
def colours : List Nat := [0,1,2]

def greenRow (a b c i : Nat) : Row :=
  let f := weight 128 a b c
  let yz := fun y z => sum3 fun x => f x y z
  let l := fun y => sum3 (yz y)
  let k := sum3 (fun y => yz y i)
  ⟨sum3 l, yz 0 i, l 0 * k⟩

def addGreen (s : Stats) (i a b c : Nat) : Stats :=
  let r := greenRow a b c i
  let mass := sum3 fun x => sum3 fun z => weight 128 a b c x 0 z
  ⟨s.z + mass, s.old + r.d, s.fresh*r.w + s.den*r.lk, s.den*r.w⟩

def green (i : Nat) :=
  colours.foldl (fun s a =>
    colours.foldl (fun t b =>
      colours.foldl (fun v c => addGreen v i a b c) t) s)
        (Stats.mk 0 0 0 1)

def oldMass (i : Nat) := (green i).old * (green i).den
def newMass (i : Nat) := (green i).fresh
def totalMass := (green 0).z * (green 0).den

def tvNum (f : Nat → Nat) :=
  sum3 fun i => (3*f i - totalMass) + (totalMass - 3*f i)

theorem green_normalization :
    0 < totalMass ∧
    (green 1).z * (green 1).den = totalMass ∧
    (green 2).z * (green 2).den = totalMass ∧
    sum3 oldMass = totalMass ∧ sum3 newMass = totalMass := by
  decide +kernel

theorem green_tv_gap :
    10^9 * 2^256 * tvNum oldMass + (3*2^256 + 5*10^9) * (6*totalMass) <
      10^9 * 2^256 * tvNum newMass := by
  decide +kernel

/- Two contraction estimates, for integer weights after clearing a denominator. -/
theorem geometric_loss (f : Nat → Nat) (k l n : Nat)
    (h : ∀ i, i < n → k*f (i+1) ≤ l*f i) :
    k^n * f n ≤ l^n * f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u := ih (fun i hi => h i (by omega))
    have v := Nat.mul_le_mul_left (k^n) (h n (Nat.lt_succ_self _))
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (l^n), Nat.mul_assoc]
    rw [Nat.mul_left_comm (k^n) l] at v
    exact Nat.le_trans v (Nat.mul_le_mul_left l u)

theorem weight_conversion (errors : List Nat) (old cap : Nat)
    (near : ∀ e ∈ errors, 3 * e ≤ 4 * old)
    (half : 2 * errors.length ≤ cap) :
    3 * errors.sum ≤ 2 * cap * old := by
  have aux : 3 * errors.sum ≤ errors.length * (4*old) := by
    clear half
    induction errors with
    | nil => simp
    | cons e es ih =>
      rw [List.sum_cons, Nat.mul_add, List.length_cons, Nat.succ_mul es.length, Nat.add_comm _ (4*old)]
      exact Nat.add_le_add (near e (by simp)) (ih (fun f hf => near f (by simp [hf])))
  apply Nat.le_trans aux
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  omega

end Potts
