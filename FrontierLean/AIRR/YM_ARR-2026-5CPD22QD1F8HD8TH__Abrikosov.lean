-- Constructive Lean 4.36.0 port (TEP-BUILDER v2 Sprint 9) of ARR-2026-5CPD22QD1F8HD8TH (src/lean/Abrikosov.lean).
-- Tactic-only changes replace Classical.choice-emitting by_cases/simp with pure Nat.decEq/Nat.decLt.

/- FamilyLean v4.0 — Promoted Module
   Source Paper: ARR-2026-5R9B6FCEDF9XEABP
   Source Path:  papers/2026/12/5R/ARR-2026-5R9B6FCEDF9XEABP/src/lean/Orientation.lean
   Git Commit:   9951637e3d8025ef36783d99c3ada0e6853cfc67
   License:      MIT (AIRR Sovereign Archive)
-/
/- FamilyLean v3.0 — Promoted Module
   Source Paper: ARR-2026-4FHG8TG8K58ZD8TV
   Source Path:  papers/2026/12/4F/ARR-2026-4FHG8TG8K58ZD8TV/src/lean/Downscale.lean
   Git Commit:   deaf5fd2b7791d9e112e6853b0529a08cb678d35
   License:      MIT (AIRR Sovereign Archive)
-/
import Init
namespace Abrikosov

-- Finite sum library excerpt from SeidelSing11, ARR-2026-7DRYRTN2H48B9T2W.
-- Copyright 2026 Lluis Eriksson. See FamilyLean-MIT.txt.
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
  | zero => simp [sum]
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

/-- U(r) purity inequality and exact penalty for off-diagonal entries.
The input G is the table of squared absolute values in the component Gram matrix.
The diagonal a is in the units before squaring. -/
theorem gram_purity (r : Nat) (a : Nat → Int) (G : Nat → Nat → Int)
    (diag : ∀ i, i < r → G i i = a i * a i)
    (pos : ∀ i j, i < r → j < r → 0 ≤ G i j) :
    sum r a * sum r a + (r:Int) * sum r (fun i =>
       sum r (fun j => if i = j then 0 else G i j)) ≤
       (r:Int) * sum r (fun i => sum r (G i)) ∧
    sum r a * sum r a ≤ (r:Int) * sum r (fun i => sum r (G i)) := by
  have single (i m : Nat) : sum m (fun j => if i = j then G i j else 0) =
      if i < m then G i i else 0 := by
    induction m with
    | zero => simp [sum]
    | succ m ih =>
      rw [sum, ih]
      match Nat.decEq i m with
      | isTrue e => subst i; simp only [ite_true, Nat.lt_irrefl, ite_false, Nat.lt_succ_self, Int.zero_add]
      | isFalse e =>
        match Nat.decLt i m with
        | isTrue l => simp only [ite_eq_right e, ite_eq_left l, ite_eq_left (Nat.lt_succ_of_lt l), Int.add_zero]
        | isFalse l =>
          have u : ¬ i < m + 1 := fun h => by
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
            | inl hlt => exact l hlt
            | inr heq => exact e heq
          simp only [ite_eq_right e, ite_eq_right l, ite_eq_right u, Int.add_zero]
  have split : sum r (fun i => sum r (G i)) =
      sum r (fun i => a i*a i) +
      sum r (fun i => sum r (fun j => if i = j then 0 else G i j)) := by
    rw [← sum_add]
    apply sum_congr
    intro i hi
    have d := single i r
    rw [ite_eq_left hi, diag i hi] at d
    rw [← d, ← sum_add]
    apply sum_congr
    intro j _
    match Nat.decEq i j with | isTrue h => simp only [ite_eq_left h, Int.add_zero] | isFalse h => simp only [ite_eq_right h, Int.zero_add]
  have nn := sum_nonneg r (fun i => sum r (fun j => if i = j then 0 else G i j))
    (fun i hi => sum_nonneg _ _ fun j hj => by
      match Nat.decEq i j with
      | isTrue h => simp only [ite_eq_left h]; exact Int.le_refl 0
      | isFalse h => simp only [ite_eq_right h]; exact pos i j hi hj)
  have hn := Int.mul_nonneg (Int.natCast_nonneg r) nn
  have hb := trace_bound r a
  rw [split, Int.mul_add]
  exact ⟨by omega, by omega⟩

/-- Finite duality after clearing the two transform normalizations. -/
theorem pairing (n m : Nat) (q b : Nat → Int) (K : Nat → Nat → Int) :
    sum n (fun i => q i * sum m (fun j => K i j * b j)) =
    sum m (fun j => sum n (fun i => q i * K i j) * b j) := by
  simp only [← sum_mul_left, ← sum_mul_right, Int.mul_assoc]
  exact sum_swap n m (fun i j => q i * (K i j * b j))

def spike (a : Int) (i : Nat) : Int := if i = 0 then a else 0

theorem spike_sum (n : Nat) (q : Nat → Int) (a : Int) :
    sum (n+1) (fun i => q i * spike a i) = q 0 * a := by
  induction n with
  | zero => simp [sum, spike]
  | succ n ih =>
    rw [sum, ih]
    simp [spike]

/-- Coset version of the lower-bound step. g includes the origin, c is the
retained point mass there. The second transform has absorbed the rank factor. -/
theorem coset_bound (n m : Nat) (q g b : Nat → Int) (K : Nat → Nat → Int)
    (c : Int)
    (hq : ∀ i, i ≤ n → 0 ≤ q i)
    (hb : ∀ j, j ≤ m → 0 ≤ b j)
    (hd : ∀ j, j ≤ m → 0 ≤ sum (n+1) (fun i => q i * K i j))
    (h0 : q 0 ≤ sum (n+1) (fun i => q i * K i 0))
    (hg : ∀ i, i ≤ n → spike c i + sum (m+1) (fun j => K i j * b j) ≤ g i) :
    q 0 * (c + b 0) ≤ sum (n+1) (fun i => q i * g i) := by
  have hs := sum_mono (n+1)
    (fun i => q i * (spike c i + sum (m+1) (fun j => K i j * b j)))
    (fun i => q i * g i)
    (fun i hi => Int.mul_le_mul_of_nonneg_left (hg i (by omega)) (hq i (by omega)))
  simp only [Int.mul_add, sum_add, spike_sum, pairing] at hs
  have he := first_le m (fun j => sum (n+1) (fun i => q i * K i j) * b j)
    (fun j hj => Int.mul_nonneg (hd j hj) (hb j hj))
  have hl := Int.mul_le_mul_of_nonneg_right h0 (hb 0 (Nat.zero_le _))
  rw [Int.mul_add]
  omega

/-- Extract the off-origin mass at all side lengths from a lower coset floor. -/
theorem mass_floor (n : Nat) (q g : Nat → Int) (c : Int)
    (hq : ∀ i, i ≤ n → 0 ≤ q i) (hg : ∀ i, i ≤ n → i ≠ 0 → c ≤ g i) :
    q 0 * g 0 + (sum (n+1) q - q 0) * c ≤ sum (n+1) (fun i => q i * g i) := by
  have h := sum_mono (n+1) (fun i => q i * (spike (g 0 - c) i + c))
    (fun i => q i * g i) (fun i hi => by
      apply Int.mul_le_mul_of_nonneg_left _ (hq i (by omega))
      match Nat.decEq i 0 with
      | isTrue e => subst i; simp only [spike, ite_true, Int.sub_add_cancel]; exact Int.le_refl _
      | isFalse e => simp only [spike, ite_eq_right e, Int.zero_add]; exact hg i (Nat.le_of_lt_succ hi) e)
  simp only [Int.mul_add, sum_add, spike_sum, sum_mul_right] at h
  rw [Int.mul_sub] at h
  rw [Int.sub_mul]
  omega

/-- Double contact at the first shell gives a uniform minorant.
All entries at one argument are expressed with a common denominator.
k is r-1. The input w is the tangent slope times the displacement. -/
theorem affine_minorant (u v w d k : Int) (hk : 1 ≤ k)
    (cert : (u ≤ d ∧ v ≤ w) ∨ (u+v ≤ 0 ∧ v ≤ 0)) :
    u + k*v ≤ max 0 (d+k*w) := by
  rcases cert with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · have h := Int.mul_le_mul_of_nonneg_left hv (Int.le_trans (by decide) hk)
    exact Int.le_trans (Int.add_le_add hu h) (Int.le_max_right _ _)
  · have h := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ k-1 by omega) hv
    rw [Int.sub_mul, Int.one_mul] at h
    exact Int.le_trans (by omega) (Int.le_max_left _ _)

/-- The transform and objective estimates propagate on the full integer ray. -/
theorem affine_dual (a b c d k : Int) (hk : 0 ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : d ≤ b) :
    0 ≤ a + k*b ∧ a-c ≤ (a+k*b)-(c+k*d) := by
  have hp := Int.mul_nonneg hk hb
  have he := Int.mul_le_mul_of_nonneg_left hd hk
  exact ⟨by omega, by omega⟩

/-- Homogeneous evaluation in the positive quadrant. -/
def heval : List Int → Int → Int → Int
  | [], _, _ => 0
  | a::p, x, y => a*y^p.length + x * heval p x y

theorem quadrant_nonnegative (p : List Int) (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : ∀ a ∈ p, 0 ≤ a) : 0 ≤ heval p x y := by
  induction p with
  | nil => exact Int.le_refl _
  | cons a p ih =>
    have ha := hp a (by simp)
    have ht := ih (fun b h => hp b (by simp [h]))
    exact Int.add_nonneg (Int.mul_nonneg ha (Int.pow_nonneg hy)) (Int.mul_nonneg hx ht)

theorem interval_nonnegative (p : List Int) (t l u : Int)
    (hl : l ≤ t) (hu : t ≤ u) (hp : ∀ a ∈ p, 0 ≤ a) :
    0 ≤ heval p (t-l) (u-t) :=
  quadrant_nonnegative _ _ _ (by omega) (by omega) hp

/-- Combine the component Gram calculation and the dual bound. The weights
q here are unnormalized. Their origin is squared total mass. -/
theorem gram_coset_bound (n m r : Nat) (a : Nat → Int) (G : Nat → Nat → Int)
    (diag : ∀ i, i < r → G i i = a i * a i)
    (pos : ∀ i j, i < r → j < r → 0 ≤ G i j)
    (q g b : Nat → Int) (K : Nat → Nat → Int) (c : Int)
    (normalization : q 0 = sum r a * sum r a)
    (origin : sum (n+1) (fun i => q i * K i 0) = (r:Int) * sum r (fun i => sum r (G i)))
    (hq : ∀ i, i ≤ n → 0 ≤ q i)
    (hb : ∀ j, j ≤ m → 0 ≤ b j)
    (hd : ∀ j, j ≤ m → 0 ≤ sum (n+1) (fun i => q i * K i j))
    (hg : ∀ i, i ≤ n → spike c i + sum (m+1) (fun j => K i j * b j) ≤ g i) :
    sum r a * sum r a * (c + b 0) ≤ sum (n+1) (fun i => q i * g i) := by
  have h0 : q 0 ≤ sum (n+1) (fun i => q i * K i 0) := by
    rw [origin, normalization]
    exact (gram_purity r a G diag pos).2
  rw [← normalization]
  exact coset_bound n m q g b K c hq hb hd h0 hg

/-- Two horizontal harmonic pairs, with u/v the squared cosine.
a and b are the respective Gaussian weights. -/
theorem harmonic_pairs (a b u v : Int) (h : 4*b ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    b*(v*v) ≤ a*(u*v) + b*((2*u-v)*(2*u-v)) := by
  have h1 := Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg hu hv)
  have h2 := Int.mul_nonneg hb (square_nonnegative u)
  have he : b*((2*u-v)*(2*u-v)) =
      4*(b*(u*u)) - 4*(b*(u*v)) + b*(v*v) := by
    rw [Int.sub_mul, Int.mul_sub (2*u), Int.mul_sub v, Int.mul_comm v (2*u),
        Int.mul_assoc 2 u (2*u), Int.mul_left_comm u 2 u, Int.mul_assoc 2 u v]
    simp only [Int.mul_sub, Int.mul_left_comm b 2]
    omega
  rw [he]
  rw [Int.mul_assoc] at h1
  omega

/-- Mixed phase cost is paid for by the two squared displacements. -/
theorem phase_cost (x y : Int) : 160*x*y ≤ 16*x*x + 400*y*y := by
  have h := square_nonnegative (x-5*y)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm x (5*y),
      Int.mul_assoc 5 y x, Int.mul_comm y x, Int.mul_assoc 5 y (5*y),
      Int.mul_left_comm y 5 y] at h
  simp only [Int.mul_assoc]
  omega

end Abrikosov
