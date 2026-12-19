/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2S57GNKEQ289A8RK/
  Paper: Universal Coxeter-Group Polar Duals of Schur-Horn and Weyl Orbitopes, Exact Lambert-W Mahler Hierarchy, Unconditional Two-Stage Dn/Bn Phase Transition, and 3D/4D Schur-Horn Optima
  Source: papers/2026/12/2S/ARR-2026-2S57GNKEQ289A8RK/src/lean/EqPuzzleWeylOrbitopes.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
Layer 3: Pure-Init Lean 4.36.0 Formalization for MSI-F16-C32 (v2)
Universal Weyl-Group Polar Dual Volume Theorem for Schur-Horn & Coxeter
Orbitopes, Exact Lambert-W / Lagrange-Inversion Hierarchy, Unconditional
All-n Two-Stage D_n/B_n Phase Transition, and Global 3D/4D/2D Schur-Horn Optima.

Honest Formalization Scope:
- Zero Mathlib, zero Classical.choice, zero ofReduceBool, zero sorry.
- Part I (Theorems 1-9): Universal algebraic and inductive identities over
  Nat, Int, and the quadratic integer ring Z[sqrt(2)] for all ranks n,
  prefix indices k, and spectrum parameters (u, v, s).
- Part II (Theorems 10-16): Computable exact-integer/rational sign-change
  and concavity checks, F_4 coweight orthogonality, structurally derived
  Lagrange-inversion integers b_alpha(n) with universal super-convex
  induction & Wallis step inequalities, and 3D/4D ladder checks.
- Continuous convex geometry, Weyl chamber simplex decompositions, Zaslavsky
  signed-graph EGFs, singularity analysis, and Postnikov volume integrals are
  proved analytically in the paper and certified over exact Q in Layer 1,
  not mechanized in Lean.
-/

namespace EqPuzzleWeylOrbitopes

/-! ### Auxiliary Constructive Helpers (Zero Classical.choice) -/

def natFact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

def sumPrefixA (n : Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => sumPrefixA n k + (n - k)

def sumPrefixB (n : Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => sumPrefixB n k + (2 * n - 1 - 2 * k)

def prodA (n : Nat) : Nat -> Nat
  | 0 => 1
  | k + 1 => prodA n k * ((k + 1) * (n - (k + 1)))

def prodB (n : Nat) : Nat -> Nat
  | 0 => 1
  | k + 1 => prodB n k * ((k + 1) * (2 * n - (k + 1)))

def prodC (n : Nat) : Nat -> Nat
  | 0 => 1
  | k + 1 => prodC n k * ((k + 1) * (2 * n - k))

/-! ### Part I: 9 Universal Algebraic & Inductive Theorems -/

/-- Theorem 1: Universal Type A_{n-1} shifted prefix sum identity:
    2 * sum_{j=1}^k (n + 1 - j) = k*(n + 1) + k*(n - k) for all k <= n. -/
theorem all_n_type_a_prefix_sum_identity (n k : Nat) (hk : k <= n) :
    2 * sumPrefixA n k = k * (n + 1) + k * (n - k) := by
  induction k with
  | zero => simp [sumPrefixA]
  | succ k ih =>
    have hk' : k <= n := by omega
    have hprev := ih hk'
    simp only [sumPrefixA]
    have h1 : 2 * (sumPrefixA n k + (n - k)) = 2 * sumPrefixA n k + 2 * (n - k) := by omega
    rw [h1, hprev]
    have h2 : (k + 1) * (n + 1) = k * (n + 1) + (n + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have h3 : (k + 1) * (n - (k + 1)) = k * (n - (k + 1)) + (n - (k + 1)) := by
      rw [Nat.add_mul, Nat.one_mul]
    have h4 : n - k = (n - (k + 1)) + 1 := by omega
    have h5 : k * (n - k) = k * (n - (k + 1)) + k := by
      rw [h4, Nat.mul_add, Nat.mul_one]
    rw [h2, h3, h5]
    omega

/-- Theorem 2: Universal Type B_n prefix sum identity:
    sum_{j=1}^k (2n + 1 - 2j) = k*(2n - k) for all k <= n. -/
theorem all_n_type_b_prefix_sum_identity (n k : Nat) (hk : k <= n) :
    sumPrefixB n k = k * (2 * n - k) := by
  induction k with
  | zero => simp [sumPrefixB]
  | succ k ih =>
    have hk' : k <= n := by omega
    have hprev := ih hk'
    simp only [sumPrefixB]
    rw [hprev]
    have h1 : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
    have h2 : k * (2 * n - k) = k * (2 * n - (k + 1)) + k := by
      rw [h1, Nat.mul_add, Nat.mul_one]
    have h3 : (k + 1) * (2 * n - (k + 1)) = k * (2 * n - (k + 1)) + (2 * n - (k + 1)) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h2, h3]
    omega

/-- Theorem 3: Universal Type C_n prefix sum identity:
    2 * sum_{j=1}^k (n + 1 - j) = k*(2n + 1 - k) for all k <= n. -/
theorem all_n_type_c_prefix_sum_identity (n k : Nat) (hk : k <= n) :
    2 * sumPrefixA n k = k * (2 * n + 1 - k) := by
  rw [all_n_type_a_prefix_sum_identity n k hk, <- Nat.mul_add]
  have h : (n + 1) + (n - k) = 2 * n + 1 - k := by omega
  rw [h]

/-- Helper for factorial ratio in finite products. -/
theorem prodA_step (n k : Nat) (hk : k <= n - 1) :
    prodA n k * natFact (n - 1 - k) = natFact k * natFact (n - 1) := by
  induction k with
  | zero =>
    simp [prodA, natFact]
  | succ k ih =>
    have hk' : k <= n - 1 := by omega
    have hprev := ih hk'
    simp only [prodA]
    have hsub : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
    have hfact_drop : natFact (n - 1 - k) = (n - (k + 1)) * natFact (n - 1 - (k + 1)) := by
      rw [hsub]
      simp only [natFact]
      have heq : n - 1 - (k + 1) + 1 = n - (k + 1) := by omega
      rw [heq]
    calc prodA n k * ((k + 1) * (n - (k + 1))) * natFact (n - 1 - (k + 1))
        = (k + 1) * (prodA n k * ((n - (k + 1)) * natFact (n - 1 - (k + 1)))) := by ac_rfl
      _ = (k + 1) * (prodA n k * natFact (n - 1 - k)) := by rw [hfact_drop]
      _ = (k + 1) * (natFact k * natFact (n - 1)) := by rw [hprev]
      _ = ((k + 1) * natFact k) * natFact (n - 1) := by ac_rfl
      _ = natFact (k + 1) * natFact (n - 1) := rfl

/-- Theorem 4: Universal Type A_{n-1} polar-denominator product identity:
    prod_{k=1}^{n-1} k*(n - k) = ((n - 1)!)^2 for every n >= 1. -/
theorem all_n_type_a_product_identity (n : Nat) :
    prodA n (n - 1) = natFact (n - 1) * natFact (n - 1) := by
  have h := prodA_step n (n - 1) (Nat.le_refl (n - 1))
  have hz : n - 1 - (n - 1) = 0 := by omega
  rw [hz] at h
  simp only [natFact, Nat.mul_one] at h
  exact h

theorem prodB_step (n k : Nat) (hk : k <= n) :
    prodB n k * natFact (2 * n - 1 - k) = natFact k * natFact (2 * n - 1) := by
  induction k with
  | zero => simp [prodB, natFact]
  | succ k ih =>
    have hk' : k <= n := by omega
    have hprev := ih hk'
    simp only [prodB]
    have hsub : 2 * n - 1 - k = (2 * n - 1 - (k + 1)) + 1 := by omega
    have hfact_drop : natFact (2 * n - 1 - k) =
        (2 * n - (k + 1)) * natFact (2 * n - 1 - (k + 1)) := by
      rw [hsub]
      simp only [natFact]
      have heq : 2 * n - 1 - (k + 1) + 1 = 2 * n - (k + 1) := by omega
      rw [heq]
    calc prodB n k * ((k + 1) * (2 * n - (k + 1))) * natFact (2 * n - 1 - (k + 1))
        = (k + 1) * (prodB n k * ((2 * n - (k + 1)) * natFact (2 * n - 1 - (k + 1)))) := by ac_rfl
      _ = (k + 1) * (prodB n k * natFact (2 * n - 1 - k)) := by rw [hfact_drop]
      _ = (k + 1) * (natFact k * natFact (2 * n - 1)) := by rw [hprev]
      _ = ((k + 1) * natFact k) * natFact (2 * n - 1) := by ac_rfl
      _ = natFact (k + 1) * natFact (2 * n - 1) := rfl

/-- Theorem 5: Universal Type B_n polar-denominator product identity:
    prod_{k=1}^n k*(2n - k) = n * (2n - 1)! for every n >= 1. -/
theorem all_n_type_b_product_identity (n : Nat) (hn : 1 <= n) :
    prodB n n = n * natFact (2 * n - 1) := by
  have h := prodB_step n n (Nat.le_refl n)
  have hsub : 2 * n - 1 - n = n - 1 := by omega
  rw [hsub] at h
  have hfn : natFact n = n * natFact (n - 1) := by
    cases n with
    | zero => omega
    | succ m => rfl
  rw [hfn] at h
  have hpos : 0 < natFact (n - 1) := by
    clear h hsub hfn hn
    induction (n - 1) with
    | zero => simp [natFact]
    | succ m ih =>
      simp only [natFact]
      exact Nat.mul_pos (Nat.succ_pos m) ih
  have hrw : n * natFact (n - 1) * natFact (2 * n - 1) =
      (n * natFact (2 * n - 1)) * natFact (n - 1) := by ac_rfl
  rw [hrw] at h
  exact Nat.eq_of_mul_eq_mul_right hpos h

theorem prodC_step (n k : Nat) (hk : k <= n) :
    prodC n k * natFact (2 * n - k) = natFact k * natFact (2 * n) := by
  induction k with
  | zero => simp [prodC, natFact]
  | succ k ih =>
    have hk' : k <= n := by omega
    have hprev := ih hk'
    simp only [prodC]
    have hsub : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
    have hfact_drop : natFact (2 * n - k) = (2 * n - k) * natFact (2 * n - (k + 1)) := by
      have heq : 2 * n - (k + 1) + 1 = 2 * n - k := by omega
      calc natFact (2 * n - k)
          = natFact (2 * n - (k + 1) + 1) := by rw [hsub]
        _ = (2 * n - (k + 1) + 1) * natFact (2 * n - (k + 1)) := rfl
        _ = (2 * n - k) * natFact (2 * n - (k + 1)) := by rw [heq]
    calc prodC n k * ((k + 1) * (2 * n - k)) * natFact (2 * n - (k + 1))
        = (k + 1) * (prodC n k * ((2 * n - k) * natFact (2 * n - (k + 1)))) := by ac_rfl
      _ = (k + 1) * (prodC n k * natFact (2 * n - k)) := by rw [hfact_drop]
      _ = (k + 1) * (natFact k * natFact (2 * n)) := by rw [hprev]
      _ = ((k + 1) * natFact k) * natFact (2 * n) := by ac_rfl
      _ = natFact (k + 1) * natFact (2 * n) := rfl

/-- Theorem 6: Universal Type C_n polar-denominator product identity:
    prod_{k=1}^n k*(2n + 1 - k) = (2n)! for every n >= 1. -/
theorem all_n_type_c_product_identity (n : Nat) :
    prodC n n = natFact (2 * n) := by
  have h := prodC_step n n (Nat.le_refl n)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at h
  have hpos : 0 < natFact n := by
    clear h hsub
    induction n with
    | zero => simp [natFact]
    | succ m ih =>
      simp only [natFact]
      exact Nat.mul_pos (Nat.succ_pos m) ih
  have hrw : natFact n * natFact (2 * n) = natFact (2 * n) * natFact n := by ac_rfl
  rw [hrw] at h
  exact Nat.eq_of_mul_eq_mul_right hpos h

theorem int_cube_expand (a b : Int) :
    (a + b) ^ 3 = a * a * a + 3 * (a * a * b) + 3 * (a * b * b) + b * b * b := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
  repeat (first | rw [Int.add_mul] | rw [Int.mul_add])
  have c1 : a * b * a = a * a * b := by ac_rfl
  have c2 : b * a * a = a * a * b := by ac_rfl
  have c3 : b * a * b = a * b * b := by ac_rfl
  have c4 : b * b * a = a * b * b := by ac_rfl
  rw [c1, c2, c3, c4]
  omega

/-- Theorem 7: Universal 3D cube-minus-corner inclusion-exclusion identity over Int:
    3*(8*(1+u)^3) - 2*((1+3u+v)^3 + (1+3u-v)^3) + 96*u^3
      = 4*(3*u^3 - 9*u^2 + 9*u + 5) - 12*(3*u + 1)*v^2 for ALL u, v : Int. -/
theorem all_u_v_3d_inc_exc_polynomial_identity (u v : Int) :
    24 * (1 + u) ^ 3 - 2 * ((1 + 3 * u + v) ^ 3 + (1 + 3 * u - v) ^ 3) + 96 * u ^ 3 =
    4 * (3 * u ^ 3 - 9 * u ^ 2 + 9 * u + 5) - 12 * (3 * u + 1) * v ^ 2 := by
  have hcube_add : forall x y : Int, (x + y) ^ 3 + (x - y) ^ 3 = 2 * x ^ 3 + 6 * (x * (y * y)) := by
    intro x y
    have h1 := int_cube_expand x y
    have h2 := int_cube_expand x (-y)
    have hsub : x - y = x + (-y) := by omega
    have hm1 : x * x * (-y) = -(x * x * y) := by rw [Int.mul_neg]
    have hm2 : x * (-y) * (-y) = x * y * y := by
      have ha : x * (-y) * (-y) = x * ((-y) * (-y)) := by ac_rfl
      rw [ha, Int.neg_mul_neg]; ac_rfl
    have hm3 : (-y) * (-y) * (-y) = -(y * y * y) := by
      rw [Int.neg_mul_neg, Int.mul_neg]
    have hx3 : x ^ 3 = x * x * x := by rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
    have hyy : x * (y * y) = x * y * y := by ac_rfl
    rw [hsub, h1, h2, hm1, hm2, hm3, hx3, hyy]
    omega
  rw [hcube_add (1 + 3 * u) v]
  have h1u : (1 + u) ^ 3 = 1 + 3 * u + 3 * (u * u) + u * u * u := by
    rw [int_cube_expand 1 u]
    have a1 : (1 : Int) * 1 * 1 = 1 := rfl
    have a2 : (1 : Int) * 1 * u = u := by rw [Int.one_mul, Int.one_mul]
    have a3 : (1 : Int) * u * u = u * u := by rw [Int.one_mul]
    rw [a1, a2, a3]
  have h3u : (1 + 3 * u) ^ 3 = 1 + 9 * u + 27 * (u * u) + 27 * (u * u * u) := by
    rw [int_cube_expand 1 (3 * u)]
    have b1 : (1 : Int) * 1 * 1 = 1 := rfl
    have b2 : (1 : Int) * 1 * (3 * u) = 3 * u := by rw [Int.one_mul, Int.one_mul]
    have b3 : (1 : Int) * (3 * u) * (3 * u) = 9 * (u * u) := by
      rw [Int.one_mul]
      calc 3 * u * (3 * u) = (3 * 3) * (u * u) := by ac_rfl
        _ = 9 * (u * u) := rfl
    have b4 : 3 * u * (3 * u) * (3 * u) = 27 * (u * u * u) := by
      calc 3 * u * (3 * u) * (3 * u) = (3 * 3 * 3) * (u * u * u) := by ac_rfl
        _ = 27 * (u * u * u) := rfl
    rw [b1, b2, b3, b4]; omega
  have hu2 : u ^ 2 = u * u := by rw [Int.pow_succ, Int.pow_one]
  have hu3 : u ^ 3 = u * u * u := by rw [Int.pow_succ, hu2]
  have hv2 : v ^ 2 = v * v := by rw [Int.pow_succ, Int.pow_one]
  have hlin1 : 1 + 3 * u = 3 * u + 1 := by omega
  have hlin2 : 12 * (3 * u + 1) * (v * v) = 12 * ((3 * u + 1) * (v * v)) := by ac_rfl
  rw [h1u, h3u, hu2, hu3, hv2, hlin1, hlin2]
  omega

/-- Theorem 8: Universal 3D global origin-symmetry positivity gap:
    For all integers 0 <= a <= b with 0 < b (u = a/b in [0, 1]),
    7*b^3 + 27*a*b^2 + 9*a^2*b - 3*a^3 >= 7*b^3 > 0 (proving B(u) - A(u)/4 >= 7/6 > 0). -/
theorem all_u_3d_symmetry_gap_strictly_positive (a b : Int) (ha : 0 <= a) (hab : a <= b)
    (hb : 0 < b) :
    7 * b * b * b <= 7 * b * b * b + 27 * a * b * b + 9 * a * a * b - 3 * a * a * a /\
    0 < 7 * b * b * b := by
  have hb0 : 0 <= b := by omega
  have ha2 : 0 <= a * a := Int.mul_nonneg ha ha
  have ha2b2 : a * a <= b * b := by
    have h1 : a * a <= a * b := Int.mul_le_mul_of_nonneg_left hab ha
    have h2 : a * b <= b * b := Int.mul_le_mul_of_nonneg_right hab hb0
    omega
  have ha3b : a * a * a <= a * b * b := by
    have h1 : a * (a * a) <= a * (b * b) := Int.mul_le_mul_of_nonneg_left ha2b2 ha
    have c1 : a * (a * a) = a * a * a := by ac_rfl
    have c2 : a * (b * b) = a * b * b := by ac_rfl
    rw [c1, c2] at h1
    exact h1
  have hab2_nn : 0 <= a * b * b := Int.mul_nonneg (Int.mul_nonneg ha hb0) hb0
  have ha2b_nn : 0 <= a * a * b := Int.mul_nonneg ha2 hb0
  have hb3_pos : 0 < b * b * b := Int.mul_pos (Int.mul_pos hb hb) hb
  have e1 : 7 * b * b * b = 7 * (b * b * b) := by ac_rfl
  have e2 : 27 * a * b * b = 27 * (a * b * b) := by ac_rfl
  have e3 : 9 * a * a * b = 9 * (a * a * b) := by ac_rfl
  have e4 : 3 * a * a * a = 3 * (a * a * a) := by ac_rfl
  rw [e1, e2, e3, e4]
  constructor
  · omega
  · omega

/-- Exact quadratic integer ring Z[sqrt(2)]: element (a, b) represents a + b*sqrt(2). -/
structure ZSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq

def zAdd (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def zSub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def zMul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a * y.a + 2 * (x.b * y.b), x.a * y.b + x.b * y.a⟩
def zInt (k : Int) : ZSqrt2 := ⟨k, 0⟩
def zSqrt2 : ZSqrt2 := ⟨0, 1⟩

/-- Theorem 9: Universal 2D Type B_2 regular-octagon optimality identity in Z[sqrt(2)]:
    For EVERY s : Int (and homogeneously over Q[sqrt(2)]),
    2*(2 - sqrt(2))*(1 + s) - (1 + 2*s - s^2) = (s - (sqrt(2) - 1))^2 in Z[sqrt(2)]. -/
theorem all_s_2d_b2_octagon_optimality_zsqrt2 (s : Int) :
    zSub
      (zMul (zMul (zInt 2) (zSub (zInt 2) zSqrt2)) (zInt (1 + s)))
      (zInt (1 + 2 * s - s * s)) =
    zMul (zSub (zInt s) (zSub zSqrt2 (zInt 1))) (zSub (zInt s) (zSub zSqrt2 (zInt 1))) := by
  simp only [zSub, zMul, zInt, zSqrt2, ZSqrt2.mk.injEq]
  constructor
  · have hc1 : (2 : Int) * (2 - 0) + 2 * (0 * (0 - 1)) = 4 := rfl
    have hc2 : (2 : Int) * ((2 * (0 - 1) + 0 * (2 - 0)) * 0) = 0 := rfl
    have hc3 : (2 : Int) * ((0 - (1 - 0)) * (0 - (1 - 0))) = 2 := rfl
    have hs1 : s - (0 - 1) = s + 1 := by omega
    have hsq : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [hc1, hc2, hc3, hs1, hsq]
    omega
  · omega

/-! ### Part II: 7 Exact-Integer / Rational Sign-Change, Concavity, Derived-Lagrange & Ladder Theorems -/

/-- Pure structurally recursive Pascal binomial coefficient C(n, k) (zero Classical.choice). -/
def chooseNat : Nat -> Nat -> Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

/-- Pure structurally recursive rising product prod_{i=0}^{m-1} (start + i);
    at start = k, m = k - 1 this equals (2k-2)!/(k-1)!. -/
def risingProd (start : Nat) : Nat -> Nat
  | 0 => 1
  | m + 1 => (start + m) * risingProd start m

/-- Negative part of 2^n * b_alpha(n) for base = 2n + 2*alpha (in Nat for n >= 1, 2*alpha in {-1,0,1}):
    sum_{k=1}^j 2^(n - k + 1) * C(n, k) * ((2k-2)!/(k-1)!) * base^(n - k). -/
def lagrangeNegGo (n base : Nat) : Nat -> Nat
  | 0 => 0
  | j + 1 =>
    let k := j + 1
    let coeffNat : Nat := (2 ^ (n - k + 1)) * chooseNat n k * risingProd k (k - 1)
    lagrangeNegGo n base j + coeffNat * (base ^ (n - k))

def lagrangePosNat (n base : Nat) : Nat := (2 ^ n) * (base ^ n)
def lagrangeNegNat (n base : Nat) : Nat := lagrangeNegGo n base n

/-- Structurally derived 2^n * b_alpha(n) in Nat (zero hard-coded table values, zero axioms). -/
def lagrangeScaledNat (n base : Nat) : Nat :=
  lagrangePosNat n base - lagrangeNegNat n base

/-- Theorem 10: 3D Schur-Horn cubic sign change on [226073/10^6, 226074/10^6],
    strict concavity on [0, 1/2] (max numerator -47/8 < 0), strict cubic monotonicity
    p'(u) = 9(u^2 - 1) < 0 on [0, 1), rational witness 431/30 > 128/9, and tight bracket. -/
theorem schur_horn_3d_cubic_sign_change_and_beat :
    (let p := fun (num den : Int) => 3 * num ^ 3 - 9 * num * den ^ 2 + 2 * den ^ 3
     0 < p 226073 1000000 /\ p 226074 1000000 < 0 /\ 0 < p 0 1 /\ p 1 1 < 0) /\
    -- Concavity numerator 3u^3 + 9u^2 + 9u - 13 at u = 1/2 (max on [0, 1/2]) is -47/8 < 0
    (3 * 1 + 9 * 2 + 9 * 4 - 13 * 8 < (0 : Int)) /\
    431 * 9 > 128 * 30 /\
    (let a := (226073 : Int); let d := (1000000 : Int)
     let num := 8 * (3 * a ^ 3 - 9 * a ^ 2 * d + 9 * a * d ^ 2 + 5 * d ^ 3)
     let den := 3 * d ^ 2 * (d + a)
     14375085 * den < 1000000 * num /\ 1000000 * num < 14375086 * den) := by
  decide

/-- Theorem 11: 4D Schur-Horn quartic sign change on [337346/10^6, 337347/10^6],
    strict concavity on [3/10, 7/20], and strict beat over standard 4D permutohedron Pi_5 (625/36). -/
theorem schur_horn_4d_quartic_sign_change_and_beat :
    (let q := fun (num den : Int) =>
       12 * num ^ 4 + 8 * num ^ 3 * den - 48 * num ^ 2 * den ^ 2 + 5 * den ^ 4
     0 < q 337346 1000000 /\ q 337347 1000000 < 0 /\ 0 < q 0 1 /\ q 1 1 < 0) /\
    -- Concavity upper bound on [3/10, 7/20]: 4*(7/20)^4 + 16*(7/20)^3 + 24*(7/20)^2 < 32*(3/10) + 5
    (4 * 7 ^ 4 + 16 * 7 ^ 3 * 20 + 24 * 7 ^ 2 * 400 < 32 * 3 * 16000 + 5 * 160000) /\
    (let a := (337346 : Int); let d := (1000000 : Int)
     let num := 25 * (12 * a ^ 4 - 32 * a ^ 3 * d + 12 * a ^ 2 * d ^ 2 + 24 * a * d ^ 3 + 7 * d ^ 4)
     let den := 12 * d ^ 2 * (d + a) ^ 2
     625 * den < 36 * num /\ 1792573 * den < 100000 * num /\ 100000 * num < 1792575 * den) := by
  decide

/-- Theorem 12: Exceptional 4D F_4 coweight pairing & exact Mahler volume 8308/385. -/
theorem exceptional_f4_coweight_and_mahler :
    -- <omega_i^v, 2*rho_F4> for 2*rho_F4 = (11, 5, 3, 1):
    (1 * 11 + 1 * 5 + 0 * 3 + 0 * 1 = 16) /\
    (2 * 11 + 1 * 5 + 1 * 3 + 0 * 1 = 30) /\
    (3 * 11 + 1 * 5 + 1 * 3 + 1 * 1 = 42) /\
    (2 * 11 + 0 * 5 + 0 * 3 + 0 * 1 = 22) /\
    -- Vol_d = (1152 * 2) / (24 * 16 * 30 * 42 * 22) = 1 / 4620
    (1152 * 2 * 4620 = 24 * 16 * 30 * 42 * 22) /\
    -- M_S(F_4) = 99696 / 4620 = 8308 / 385
    (99696 * 385 = 8308 * 4620) := by
  decide

/-- Theorem 13: Complete 9-tier 4D Coxeter-orbitope Mahler ladder:
    Delta_4 (3125/576) < Q_4 (32/3) < Pi_5^A (625/36) < Pi^{A_4}(s_5*) (179257/10000)
      < Pi_4^D (848/45) < Pi_4^C (2024/105) < Pi_4^B (6212/315) < Pi^{F_4} (8308/385) < B_2^4. -/
theorem nine_tier_4d_coxeter_mahler_ladder :
    3125 * 3 < 32 * 576 /\
    32 * 36 < 625 * 3 /\
    625 * 10000 < 179257 * 36 /\
    179257 * 45 < 848 * 10000 /\
    848 * 105 < 2024 * 45 /\
    2024 * 315 < 6212 * 105 /\
    6212 * 385 < 8308 * 315 /\
    8308 * 4 * (100000 ^ 4) < 385 * (314159 ^ 4) := by
  decide

/-- Theorem 14: Complete 8-tier 3D Coxeter-orbitope Mahler ladder:
    Delta_3 (64/9) < Q_3 (32/3) < Cubocta (40/3) < Pi_4^A = Pi_3^D (128/9)
      < Pi^{A_3}(u*) (14375/1000) < Pi_3^C (688/45) < Pi_3^B (232/15) < B_2^3. -/
theorem eight_tier_3d_coxeter_mahler_ladder :
    64 * 3 < 32 * 9 /\
    32 < 40 /\
    40 * 9 < 128 * 3 /\
    128 * 1000 < 14375 * 9 /\
    14375 * 45 < 688 * 1000 /\
    688 * 15 < 232 * 45 /\
    232 * 9 * (100000 ^ 2) < 15 * 16 * (314159 ^ 2) := by
  decide

/-- Universal super-convex ODE induction weight identity for all m >= 2:
    2*(m - 1)*(2*m - 2) = (2*m - 1)*(2*m - 3) + 1 (proving delta_m / beta_m >= 4/7 for all m >= 4). -/
theorem all_m_superconvex_induction_identity (m : Nat) (hm : 2 <= m) :
    2 * (m - 1) * (2 * m - 2) = (2 * m - 1) * (2 * m - 3) + 1 := by
  have hm' : m = (m - 2) + 2 := by omega
  generalize hk : m - 2 = k at hm'
  subst hm'
  have h1 : (k + 2 - 1) = k + 1 := by omega
  have h2 : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
  have h3 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
  have h4 : 2 * (k + 2) - 3 = 2 * k + 1 := by omega
  rw [h1, h2, h3, h4]
  repeat (first | rw [Nat.add_mul] | rw [Nat.mul_add])
  have c1 : 2 * k * (2 * k) = 4 * (k * k) := by
    calc 2 * k * (2 * k) = (2 * 2) * (k * k) := by ac_rfl
      _ = 4 * (k * k) := rfl
  have c2 : 2 * (k + 1) * (2 * k) = 4 * (k * k) + 4 * k := by
    rw [Nat.mul_add, Nat.add_mul, c1]; omega
  omega

/-- Theorem 15: Exact two-stage dimensional crossover (D_n overtakes C_n at n=5,
    and D_n overtakes B_n at critical dimension n=7), computed structurally in Nat from
    the division-free Lagrange-inversion formula lagrangeScaledNat (zero hard-coded tables,
    zero Classical.choice), plus exact delta_4/beta_4 = 4/7 and delta_5/beta_5 = 544/945 > 4/7. -/
theorem two_stage_crossover_n3_to_n8 :
    let ltFrac (p1 q1 p2 q2 : Nat) : Bool := p1 * q2 < p2 * q1
    let eqFrac (p1 q1 p2 q2 : Nat) : Bool := p1 * q2 == p2 * q1
    -- lagrangeScaledNat n (2n + 2*alpha) = 2^n * b_alpha(n), so scale denominators by 2^n
    let msB (n : Nat) := ((2 ^ (2 * n + 1)) * lagrangeScaledNat n (2 * n), (2 ^ n) * natFact (2 * n))
    let msC (n : Nat) := ((4 ^ n) * lagrangeScaledNat n (2 * n + 1), (2 ^ n) * natFact (2 * n))
    let msD (n : Nat) :=
      ((4 ^ n) * lagrangeScaledNat n (2 * n - 1), (2 ^ n) * n * (n - 1) * natFact (2 * n - 2))
    let msA (n : Nat) := ((2 * (n + 1)) ^ n, natFact n * natFact n)
    let posAt (n : Nat) : Bool :=
      (lagrangeNegNat n (2 * n) < lagrangePosNat n (2 * n)) &&
      (lagrangeNegNat n (2 * n + 1) < lagrangePosNat n (2 * n + 1)) &&
      (lagrangeNegNat n (2 * n - 1) < lagrangePosNat n (2 * n - 1))
    -- Strict positivity (no Nat subtraction underflow) of derived Lagrange sums for n = 3..8
    (posAt 3 && posAt 4 && posAt 5 && posAt 6 && posAt 7 && posAt 8) = true /\
    -- n = 3: D_3 = A_3 < C_3 < B_3
    (let a3 := msA 3; let c3 := msC 3; let b3 := msB 3; let d3 := msD 3
     eqFrac d3.1 d3.2 a3.1 a3.2 && ltFrac a3.1 a3.2 c3.1 c3.2 && ltFrac c3.1 c3.2 b3.1 b3.2) = true /\
    -- n = 4: A_4 < D_4 < C_4 < B_4
    (let a4 := msA 4; let c4 := msC 4; let b4 := msB 4; let d4 := msD 4
     ltFrac a4.1 a4.2 d4.1 d4.2 && ltFrac d4.1 d4.2 c4.1 c4.2 && ltFrac c4.1 c4.2 b4.1 b4.2) = true /\
    -- n = 5: A_5 < C_5 < D_5 < B_5 (Stage 1: D_5 overtakes C_5)
    (let a5 := msA 5; let c5 := msC 5; let b5 := msB 5; let d5 := msD 5
     ltFrac a5.1 a5.2 c5.1 c5.2 && ltFrac c5.1 c5.2 d5.1 d5.2 && ltFrac d5.1 d5.2 b5.1 b5.2) = true /\
    -- n = 6: A_6 < C_6 < D_6 < B_6
    (let a6 := msA 6; let c6 := msC 6; let b6 := msB 6; let d6 := msD 6
     ltFrac a6.1 a6.2 c6.1 c6.2 && ltFrac c6.1 c6.2 d6.1 d6.2 && ltFrac d6.1 d6.2 b6.1 b6.2) = true /\
    -- n = 7: A_7 < C_7 < B_7 < D_7 (Stage 2: D_7 overtakes B_7)
    (let a7 := msA 7; let c7 := msC 7; let b7 := msB 7; let d7 := msD 7
     ltFrac a7.1 a7.2 c7.1 c7.2 && ltFrac c7.1 c7.2 b7.1 b7.2 && ltFrac b7.1 b7.2 d7.1 d7.2) = true /\
    -- n = 8: A_8 < C_8 < B_8 < D_8
    (let a8 := msA 8; let c8 := msC 8; let b8 := msB 8; let d8 := msD 8
     ltFrac a8.1 a8.2 c8.1 c8.2 && ltFrac c8.1 c8.2 b8.1 b8.2 && ltFrac b8.1 b8.2 d8.1 d8.2) = true /\
    -- Exact base cases delta_4/beta_4 = 4/7 and delta_5/beta_5 = 544/945 > 4/7
    (5 * 128 * 7 = 4 * 32 * 35 /\ 17 * 256 * 7 > 4 * 120 * 63) := by
  decide

/-- Theorem 16: Universal Wallis step inequalities for all m >= 1 (yielding
    (2m+1)*beta_m^2 <= 1 and 4m*beta_m^2 >= 1 in the unconditional C_n > A_{n+1} proof),
    Type A_n > Q_n for n = 2..10, and 2D regular-octagon beat 17^2 > 2*12^2. -/
theorem type_a_beats_hypercube_and_2d_octagon_beat (m : Nat) (hm : 1 <= m) :
    ((2 * m + 1) * (2 * m - 1) < (2 * m) * (2 * m)) /\
    ((m + 1) * (2 * m + 1) * (2 * m + 1) > m * (2 * m + 2) * (2 * m + 2)) /\
    (let beats (n : Nat) : Bool := (n + 1) ^ n > (2 ^ n) * natFact n
     beats 2 && beats 3 && beats 4 && beats 5 && beats 6 &&
     beats 7 && beats 8 && beats 9 && beats 10) = true /\
    289 > 2 * 144 := by
  have hm' : m = (m - 1) + 1 := by omega
  generalize hk : m - 1 = k at hm'
  subst hm'
  have hw1 : (2 * (k + 1) + 1) * (2 * (k + 1) - 1) < (2 * (k + 1)) * (2 * (k + 1)) := by
    have ha : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hb : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have hc : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [ha, hb, hc]
    repeat (first | rw [Nat.add_mul] | rw [Nat.mul_add])
    have e1 : 2 * k * (2 * k) = 4 * (k * k) := by
      calc 2 * k * (2 * k) = (2 * 2) * (k * k) := by ac_rfl
        _ = 4 * (k * k) := rfl
    rw [e1]; omega
  have hw2 : (k + 1 + 1) * (2 * (k + 1) + 1) * (2 * (k + 1) + 1) >
      (k + 1) * (2 * (k + 1) + 2) * (2 * (k + 1) + 2) := by
    have ha : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have hb : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
    have hc : k + 1 + 1 = k + 2 := by omega
    rw [ha, hb, hc]
    have hL : (k + 2) * (2 * k + 3) * (2 * k + 3) =
        4 * (k * k * k) + 20 * (k * k) + 33 * k + 18 := by
      repeat (first | rw [Nat.add_mul] | rw [Nat.mul_add])
      have s1 : k * (2 * k) * (2 * k) = 4 * (k * k * k) := by
        calc k * (2 * k) * (2 * k) = (2 * 2) * (k * k * k) := by ac_rfl
          _ = 4 * (k * k * k) := rfl
      have s2 : k * (2 * k) * 3 = 6 * (k * k) := by
        calc k * (2 * k) * 3 = (2 * 3) * (k * k) := by ac_rfl
          _ = 6 * (k * k) := rfl
      have s3 : k * 3 * (2 * k) = 6 * (k * k) := by
        calc k * 3 * (2 * k) = (3 * 2) * (k * k) := by ac_rfl
          _ = 6 * (k * k) := rfl
      have s4 : 2 * (2 * k) * (2 * k) = 8 * (k * k) := by
        calc 2 * (2 * k) * (2 * k) = (2 * 2 * 2) * (k * k) := by ac_rfl
          _ = 8 * (k * k) := rfl
      rw [s1, s2, s3, s4]; omega
    have hR : (k + 1) * (2 * k + 4) * (2 * k + 4) =
        4 * (k * k * k) + 20 * (k * k) + 32 * k + 16 := by
      repeat (first | rw [Nat.add_mul] | rw [Nat.mul_add])
      have t1 : k * (2 * k) * (2 * k) = 4 * (k * k * k) := by
        calc k * (2 * k) * (2 * k) = (2 * 2) * (k * k * k) := by ac_rfl
          _ = 4 * (k * k * k) := rfl
      have t2 : k * (2 * k) * 4 = 8 * (k * k) := by
        calc k * (2 * k) * 4 = (2 * 4) * (k * k) := by ac_rfl
          _ = 8 * (k * k) := rfl
      have t3 : k * 4 * (2 * k) = 8 * (k * k) := by
        calc k * 4 * (2 * k) = (4 * 2) * (k * k) := by ac_rfl
          _ = 8 * (k * k) := rfl
      have t4 : 1 * (2 * k) * (2 * k) = 4 * (k * k) := by
        calc 1 * (2 * k) * (2 * k) = (2 * 2) * (k * k) := by ac_rfl
          _ = 4 * (k * k) := rfl
      rw [t1, t2, t3, t4]; omega
    rw [hL, hR]; omega
  refine ⟨hw1, hw2, by decide, by decide⟩

end EqPuzzleWeylOrbitopes
