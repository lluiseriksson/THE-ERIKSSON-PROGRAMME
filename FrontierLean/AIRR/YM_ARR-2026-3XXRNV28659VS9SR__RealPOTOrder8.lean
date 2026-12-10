/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-3XXRNV28659VS9SR/
  Paper: Order-8 Refutation of the Real Permanent-on-Top Conjecture via D_4d Square Antiprisms and an Exact All-Even-k Chebyshev-Catalan Bifurcation Law
  Source: papers/2026/12/3X/ARR-2026-3XXRNV28659VS9SR/lean/RealPOTOrder8.lean (2026-12-10)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  RealPOTOrder8.lean — Constructive Pure-Init Lean 4.36.0 Formalization for Mission #14:
  Order-8 Real Rank-3 2-Row (4,4) Refutation of Soules's 1966 Permanent-on-Top Conjecture
  and the Universal All-Even-k Chebyshev-Catalan Bifurcation Law.

  Zero external imports (pure Init), zero sorry, zero Classical.choice, zero native_decide.
-/

set_option maxRecDepth 4096

namespace RealPOTOrder8

-- =========================================================================
-- SECTION 1: EXACT INTEGER LINEAR ALGEBRA & 105-MATCHING SYM^4 KERNEL ENGINE
-- =========================================================================

abbrev Vec3 := Int × Int × Int

def dot3 (u v : Vec3) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def cross3 (u v : Vec3) : Vec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1   - u.1   * v.2.2,
   u.1   * v.2.1 - u.2.1 * v.1)

-- Ultra-tiny Pythagorean square antiprism V8 in {-2,-1,1,2}^{8x3} (constant diag 6)
def V8 (i : Nat) : Vec3 :=
  match i with
  | 0 => ( 2,  1,  1)
  | 1 => (-1,  2,  1)
  | 2 => (-2, -1,  1)
  | 3 => ( 1, -2,  1)
  | 4 => ( 1,  2, -1)
  | 5 => (-2,  1, -1)
  | 6 => (-1, -2, -1)
  | 7 => ( 2, -1, -1)
  | _ => ( 0,  0,  0)

-- Pure 2-term D_4 integer witness V8' in {-3,-2,-1,0,1,2,3}^{8x3}
def V8p (i : Nat) : Vec3 :=
  match i with
  | 0 => ( 3,  0,  1)
  | 1 => ( 0,  3,  1)
  | 2 => (-3,  0,  1)
  | 3 => ( 0, -3,  1)
  | 4 => ( 2,  2, -1)
  | 5 => (-2,  2, -1)
  | 6 => (-2, -2, -1)
  | 7 => ( 2, -2, -1)
  | _ => ( 0,  0,  0)

-- Fast binary-branching Ryser permanent for any 8x8 Gram matrix G(i, j) = dot3 (V i) (V j)
def ryserBranch (V : Nat → Vec3) (j : Nat) (parity : Bool)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Int) : Int :=
  match j with
  | 0 =>
    let prod := r0 * r1 * r2 * r3 * r4 * r5 * r6 * r7
    if parity then prod else -prod
  | col + 1 =>
    let v := V col
    let withoutCol := ryserBranch V col parity r0 r1 r2 r3 r4 r5 r6 r7
    let withCol := ryserBranch V col (!parity)
      (r0 + dot3 (V 0) v) (r1 + dot3 (V 1) v) (r2 + dot3 (V 2) v) (r3 + dot3 (V 3) v)
      (r4 + dot3 (V 4) v) (r5 + dot3 (V 5) v) (r6 + dot3 (V 6) v) (r7 + dot3 (V 7) v)
    withoutCol + withCol

def ryserPerm8 (V : Nat → Vec3) : Int :=
  ryserBranch V 8 true 0 0 0 0 0 0 0 0

-- Structural-fuel generation of all 105 perfect matchings of [0..7]
def pickPairs (subFn : List Nat → List (List (Nat × Nat))) (a : Nat) :
    List Nat → List Nat → List (List (Nat × Nat))
  | _, [] => []
  | pre, b :: suf =>
    let rem := pre.reverse ++ suf
    ((subFn rem).map (fun m => (a, b) :: m)) ++ pickPairs subFn a (b :: pre) suf

def genMatchingsFuel : Nat → List Nat → List (List (Nat × Nat))
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | _ + 1, [_] => []
  | fuel + 1, a :: rest => pickPairs (genMatchingsFuel fuel) a [] rest

def matchings8 : List (List (Nat × Nat)) :=
  genMatchingsFuel 4 [0, 1, 2, 3, 4, 5, 6, 7]

def coeff_z4 (u0 u1 u2 u3 : Vec3) : Int :=
  u0.2.2 * u1.2.2 * u2.2.2 * u3.2.2

def coeff_x4 (u0 u1 u2 u3 : Vec3) : Int :=
  u0.1 * u1.1 * u2.1 * u3.1

def coeff_y4 (u0 u1 u2 u3 : Vec3) : Int :=
  u0.2.1 * u1.2.1 * u2.2.1 * u3.2.1

def coeff_a2b2 (a0 a1 a2 a3 b0 b1 b2 b3 : Int) : Int :=
  a0 * a1 * b2 * b3 + a0 * b1 * a2 * b3 + a0 * b1 * b2 * a3 +
  b0 * a1 * a2 * b3 + b0 * a1 * b2 * a3 + b0 * b1 * a2 * a3

def matchingDot (V : Nat → Vec3) (c004 c202 c022 c400 c040 c220 : Int)
    (m : List (Nat × Nat)) : Int :=
  match m with
  | [(a0,b0), (a1,b1), (a2,b2), (a3,b3)] =>
    let u0 := cross3 (V a0) (V b0)
    let u1 := cross3 (V a1) (V b1)
    let u2 := cross3 (V a2) (V b2)
    let u3 := cross3 (V a3) (V b3)
    let p004 := coeff_z4 u0 u1 u2 u3
    let p202 := coeff_a2b2 u0.1 u1.1 u2.1 u3.1 u0.2.2 u1.2.2 u2.2.2 u3.2.2
    let p022 := coeff_a2b2 u0.2.1 u1.2.1 u2.2.1 u3.2.1 u0.2.2 u1.2.2 u2.2.2 u3.2.2
    let p400 := coeff_x4 u0 u1 u2 u3
    let p040 := coeff_y4 u0 u1 u2 u3
    let p220 := coeff_a2b2 u0.1 u1.1 u2.1 u3.1 u0.2.1 u1.2.1 u2.2.1 u3.2.1
    c004 * p004 + c202 * p202 + c022 * p022 + c400 * p400 + c040 * p040 + c220 * p220
  | _ => 0

def sumMatchingsSqAcc (V : Nat → Vec3) (c004 c202 c022 c400 c040 c220 : Int) :
    List (List (Nat × Nat)) → Int → Int
  | [], acc => acc
  | m :: ms, acc =>
    let v := matchingDot V c004 c202 c022 c400 c040 c220 m
    sumMatchingsSqAcc V c004 c202 c022 c400 c040 c220 ms (acc + v * v)

def rayleighNum (V : Nat → Vec3) (c004 c202 c022 c400 c040 c220 : Int) : Int :=
  24 * sumMatchingsSqAcc V c004 c202 c022 c400 c040 c220 matchings8 0

def rayleighDen (c004 c202 c022 c400 c040 c220 : Int) : Int :=
  c004 * c004 + 6 * c202 * c202 + 6 * c022 * c022 +
  c400 * c400 + c040 * c040 + 6 * c220 * c220

-- =========================================================================
-- THEOREMS 1-5: DIRECT KERNEL CERTIFICATION OF BOTH ORDER-8 WITNESSES
-- =========================================================================

theorem thm1_matchings8_count :
    matchings8.length = 105 := rfl

theorem thm2_V8_constant_diag_six :
    dot3 (V8 0) (V8 0) = 6 ∧ dot3 (V8 1) (V8 1) = 6 ∧
    dot3 (V8 2) (V8 2) = 6 ∧ dot3 (V8 3) (V8 3) = 6 ∧
    dot3 (V8 4) (V8 4) = 6 ∧ dot3 (V8 5) (V8 5) = 6 ∧
    dot3 (V8 6) (V8 6) = 6 ∧ dot3 (V8 7) (V8 7) = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem thm3_V8_exact_permanent :
    ryserPerm8 V8 = 140194368 := rfl

theorem thm4_V8_rayleigh_strict_violation :
    rayleighNum V8 60 (-4) (-4) 2 2 1 = 535565312256 ∧
    rayleighDen 60 (-4) (-4) 2 2 1 = 3806 ∧
    rayleighNum V8 60 (-4) (-4) 2 2 1 > rayleighDen 60 (-4) (-4) 2 2 1 * ryserPerm8 V8 := by
  have h1 : rayleighNum V8 60 (-4) (-4) 2 2 1 = 535565312256 := rfl
  have h2 : rayleighDen 60 (-4) (-4) 2 2 1 = 3806 := rfl
  have h3 : ryserPerm8 V8 = 140194368 := rfl
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, h3]
  decide

theorem thm5_V8p_two_term_strict_violation :
    ryserPerm8 V8p = 8828989728 ∧
    rayleighNum V8p 25 (-1) (-1) 0 0 0 = 5642656763904 ∧
    rayleighDen 25 (-1) (-1) 0 0 0 = 637 ∧
    rayleighNum V8p 25 (-1) (-1) 0 0 0 > rayleighDen 25 (-1) (-1) 0 0 0 * ryserPerm8 V8p := by
  have h1 : ryserPerm8 V8p = 8828989728 := rfl
  have h2 : rayleighNum V8p 25 (-1) (-1) 0 0 0 = 5642656763904 := rfl
  have h3 : rayleighDen 25 (-1) (-1) 0 0 0 = 637 := rfl
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2, h3]
  decide

-- =========================================================================
-- SECTION 2: CONSTRUCTIVE POLYNOMIAL RING IN PURE INIT (ZERO AXIOMS)
-- =========================================================================

def polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * polyEval cs x

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyNeg : List Int → List Int
  | [] => []
  | a :: p => (-a) :: polyNeg p

def polySub (p q : List Int) : List Int :=
  polyAdd p (polyNeg q)

def polyScale (k : Int) : List Int → List Int
  | [] => []
  | a :: p => (k * a) :: polyScale k p

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyTrim : List Int → List Int
  | [] => []
  | a :: p =>
    match polyTrim p with
    | [] => match a with | Int.ofNat 0 => [] | _ => [a]
    | b :: bs => a :: b :: bs

theorem polyEval_add (p q : List Int) (x : Int) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b q =>
      simp only [polyAdd, polyEval, ih, Int.mul_add]
      rw [Int.add_assoc a b, ← Int.add_assoc b, Int.add_comm b (x * polyEval p x),
          Int.add_assoc (x * polyEval p x), ← Int.add_assoc a]

theorem polyEval_neg (p : List Int) (x : Int) :
    polyEval (polyNeg p) x = -(polyEval p x) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyNeg, polyEval, ih, Int.mul_neg, Int.neg_add]

theorem polyEval_sub (p q : List Int) (x : Int) :
    polyEval (polySub p q) x = polyEval p x - polyEval q x := by
  rw [polySub, polyEval_add, polyEval_neg, Int.sub_eq_add_neg]

theorem polyEval_scale (k : Int) (p : List Int) (x : Int) :
    polyEval (polyScale k p) x = k * polyEval p x := by
  induction p with
  | nil => simp [polyScale, polyEval]
  | cons a p ih =>
    simp only [polyScale, polyEval, ih, Int.mul_add]
    rw [← Int.mul_assoc x k, Int.mul_comm x k, Int.mul_assoc]

theorem polyEval_mul (p q : List Int) (x : Int) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons a p ih =>
    simp only [polyMul, polyEval_add, polyEval_scale, polyEval, Int.zero_add, ih, Int.add_mul]
    rw [Int.mul_assoc]

theorem polyEval_trim (p : List Int) (x : Int) :
    polyEval (polyTrim p) x = polyEval p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyTrim]
    cases h : polyTrim p with
    | nil =>
      rw [h] at ih
      cases a with
      | ofNat n =>
        cases n with
        | zero => simp only [polyEval, ← ih, Int.mul_zero, Int.add_zero]; rfl
        | succ m => simp only [polyEval, ← ih]
      | negSucc n => simp only [polyEval, ← ih]
    | cons b bs =>
      rw [h] at ih
      simp only [polyEval, ← ih]

-- Exact D_{4d} square antiprism polynomials in t = h^2:
def pPer8 : List Int := [324, 0, 288, 0, 2400, 0, 11520, 0, 40320]
def pM00  : List Int := [324]
def pM01  : List Int := [0, -1248]
def pM02  : List Int := [0, 0, 800]
def pM11  : List Int := [0, 0, 7296]
def pM12  : List Int := [0, 0, 0, -6400]
def pM22  : List Int := [0, 0, 0, 0, 6400]

def pB00   : List Int := polySub pPer8 pM00
def pB01   : List Int := polyNeg pM01
def pB02   : List Int := polyNeg pM02
def pB11   : List Int := polySub (polyScale 12 pPer8) pM11
def pB12   : List Int := polyNeg pM12
def pB22_3 : List Int := polySub (polyScale 8 pPer8) (polyScale 3 pM22)

def pMinor2Factor : List Int :=
  [-19, 0, 357, 0, 1904, 0, 9612, 0, 28128, 0, 169920, 0, 483840, 0, 846720]

def pDet3Factor : List Int :=
  [-57, 0, 696, 0, 4912, 0, 19836, 0, 41184, 0, 358560, 0, 1451520, 0, 2540160]

def pPerDiv12 : List Int := [27, 0, 24, 0, 200, 0, 960, 0, 3360]

theorem thm6_D4d_minor2_poly_identity :
    ∀ t : Int,
      polyEval pB00 t * polyEval pB11 t - polyEval pB01 t * polyEval pB01 t =
      23040 * (t * t) * polyEval pMinor2Factor t := by
  intro t
  have htrim : polyTrim (polySub (polyMul pB00 pB11) (polyMul pB01 pB01)) =
               polyTrim (polyScale 23040 (0 :: 0 :: pMinor2Factor)) := rfl
  have hev := congrArg (fun p => polyEval p t) htrim
  rw [polyEval_trim, polyEval_trim, polyEval_sub, polyEval_mul, polyEval_mul,
      polyEval_scale, polyEval, polyEval, Int.zero_add, Int.zero_add] at hev
  rw [hev, ← Int.mul_assoc t t, ← Int.mul_assoc 23040 (t * t)]

theorem thm7_D4d_det3_poly_identity :
    ∀ t : Int,
      polyEval pB00 t * (polyEval pB11 t * polyEval pB22_3 t - 3 * polyEval pB12 t * polyEval pB12 t)
      - polyEval pB01 t * (polyEval pB01 t * polyEval pB22_3 t - 3 * polyEval pB12 t * polyEval pB02 t)
      + polyEval pB02 t * (3 * polyEval pB01 t * polyEval pB12 t - 3 * polyEval pB11 t * polyEval pB02 t) =
      737280 * (t * t) * polyEval pPerDiv12 t * polyEval pDet3Factor t := by
  intro t
  let lhsP :=
    polyAdd
      (polySub
        (polyMul pB00 (polySub (polyMul pB11 pB22_3) (polyScale 3 (polyMul pB12 pB12))))
        (polyMul pB01 (polySub (polyMul pB01 pB22_3) (polyScale 3 (polyMul pB12 pB02)))))
      (polyMul pB02 (polySub (polyScale 3 (polyMul pB01 pB12)) (polyScale 3 (polyMul pB11 pB02))))
  let rhsP := polyScale 737280 (0 :: 0 :: polyMul pPerDiv12 pDet3Factor)
  have htrim : polyTrim lhsP = polyTrim rhsP := rfl
  have hev := congrArg (fun p => polyEval p t) htrim
  simp only [lhsP, rhsP, polyEval_trim, polyEval_add, polyEval_sub, polyEval_mul,
             polyEval_scale, polyEval, Int.zero_add] at hev
  rw [← Int.mul_assoc 3 (polyEval pB12 t) (polyEval pB12 t),
      ← Int.mul_assoc 3 (polyEval pB12 t) (polyEval pB02 t),
      ← Int.mul_assoc 3 (polyEval pB01 t) (polyEval pB12 t),
      ← Int.mul_assoc 3 (polyEval pB11 t) (polyEval pB02 t)] at hev
  rw [hev, ← Int.mul_assoc t t, ← Int.mul_assoc 737280 (t * t),
      ← Int.mul_assoc (737280 * (t * t))]

-- Unconditional continuum failure interval 0 < t <= 1/5 (i.e. 0 < h <= 1/sqrt(5)):
theorem nat_pow_le_of_mul_le (n d k : Nat) (h : 5 * n ≤ d) :
    5 ^ k * n ^ k ≤ d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    have hmul : (5 ^ k * n ^ k) * (5 * n) ≤ d ^ k * d := Nat.mul_le_mul ih h
    have hrearr : (5 ^ k * 5) * (n ^ k * n) = (5 ^ k * n ^ k) * (5 * n) := by
      rw [Nat.mul_assoc (5 ^ k) 5, ← Nat.mul_assoc 5 (n ^ k), Nat.mul_comm 5 (n ^ k),
          Nat.mul_assoc (n ^ k) 5, ← Nat.mul_assoc (5 ^ k)]
    rw [hrearr]
    exact hmul

theorem term_bound (c a b n d : Nat) (hab : a + b = 14) (h : 5 ^ a * n ^ a ≤ d ^ a) :
    5 ^ 14 * (c * n ^ a * d ^ b) ≤ (c * 5 ^ b) * d ^ 14 := by
  have hp5 : 5 ^ 14 = 5 ^ b * 5 ^ a := by rw [← Nat.pow_add, Nat.add_comm, hab]
  have hpd : d ^ 14 = d ^ a * d ^ b := by rw [← Nat.pow_add, hab]
  have h1 : 5 ^ 14 * (c * n ^ a * d ^ b) = (c * 5 ^ b) * ((5 ^ a * n ^ a) * d ^ b) := by
    rw [hp5, Nat.mul_assoc (5 ^ b) (5 ^ a), Nat.mul_comm c (5 ^ b), Nat.mul_assoc (5 ^ b) c]
    apply congrArg (5 ^ b * ·)
    rw [← Nat.mul_assoc (5 ^ a) (c * n ^ a) (d ^ b), ← Nat.mul_assoc (5 ^ a) c (n ^ a),
        Nat.mul_comm (5 ^ a) c, Nat.mul_assoc c (5 ^ a) (n ^ a), Nat.mul_assoc c (5 ^ a * n ^ a) (d ^ b)]
  rw [h1, hpd]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

theorem nat_lt_of_mul_lt_mul_left {a b c : Nat} (h : c * a < c * b) : a < b := by
  match Nat.lt_or_ge a b with
  | Or.inl hlt => exact hlt
  | Or.inr hge => exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left c hge) h)

theorem thm8_D4d_continuum_interval_negative (n d : Nat) (hd : 0 < d) (hnd : 5 * n ≤ d) :
    846720 * n ^ 14 + 483840 * n ^ 12 * d ^ 2 + 169920 * n ^ 10 * d ^ 4 +
    28128 * n ^ 8 * d ^ 6 + 9612 * n ^ 6 * d ^ 8 + 1904 * n ^ 4 * d ^ 10 +
    357 * n ^ 2 * d ^ 12 < 19 * d ^ 14 := by
  have b14 : 5 ^ 14 * (846720 * n ^ 14) ≤ 846720 * d ^ 14 := by
    rw [← Nat.mul_assoc, Nat.mul_comm (5 ^ 14) 846720, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (nat_pow_le_of_mul_le n d 14 hnd)
  have b12 := term_bound 483840 12 2 n d rfl (nat_pow_le_of_mul_le n d 12 hnd)
  have b10 := term_bound 169920 10 4 n d rfl (nat_pow_le_of_mul_le n d 10 hnd)
  have b8  := term_bound 28128  8  6 n d rfl (nat_pow_le_of_mul_le n d 8  hnd)
  have b6  := term_bound 9612   6  8 n d rfl (nat_pow_le_of_mul_le n d 6  hnd)
  have b4  := term_bound 1904   4 10 n d rfl (nat_pow_le_of_mul_le n d 4  hnd)
  have b2  := term_bound 357    2 12 n d rfl (nat_pow_le_of_mul_le n d 2  hnd)
  have hcoeff :
      846720 + 483840 * 5 ^ 2 + 169920 * 5 ^ 4 + 28128 * 5 ^ 6 +
      9612 * 5 ^ 8 + 1904 * 5 ^ 10 + 357 * 5 ^ 12 < 19 * 5 ^ 14 := by decide
  have hsum :
      5 ^ 14 * (846720 * n ^ 14 + 483840 * n ^ 12 * d ^ 2 + 169920 * n ^ 10 * d ^ 4 +
                28128 * n ^ 8 * d ^ 6 + 9612 * n ^ 6 * d ^ 8 + 1904 * n ^ 4 * d ^ 10 +
                357 * n ^ 2 * d ^ 12) ≤
      (846720 + 483840 * 5 ^ 2 + 169920 * 5 ^ 4 + 28128 * 5 ^ 6 +
       9612 * 5 ^ 8 + 1904 * 5 ^ 10 + 357 * 5 ^ 12) * d ^ 14 := by
    simp only [Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add (Nat.add_le_add b14 b12) b10) b8) b6) b4) b2
  have htot := Nat.lt_of_le_of_lt hsum (Nat.mul_lt_mul_of_pos_right hcoeff (Nat.pow_pos hd))
  have hrhs : (19 * 5 ^ 14) * d ^ 14 = 5 ^ 14 * (19 * d ^ 14) := by
    rw [Nat.mul_comm 19 (5 ^ 14), Nat.mul_assoc]
  rw [hrhs] at htot
  exact nat_lt_of_mul_lt_mul_left htot

-- =========================================================================
-- SECTION 3: UNIVERSAL ALL-k CHEBYSHEV-CATALAN BIFURCATION THEOREM (∀ k ≥ 4)
-- =========================================================================

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def centralBinom (k : Nat) : Nat :=
  binom (2 * k) k

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem binom_gt_zero (a b : Nat) (h : a < b) : binom a b = 0 := by
  induction a generalizing b with
  | zero => cases b with | zero => contradiction | succ _ => rfl
  | succ a ih =>
    cases b with
    | zero => contradiction
    | succ b =>
      simp only [binom]
      have h1 : a < b := Nat.lt_of_succ_lt_succ h
      have h2 : a < b + 1 := Nat.lt_trans h1 (Nat.lt_succ_self b)
      rw [ih b h1, ih (b + 1) h2]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom]
    rw [ih, binom_gt_zero n (n + 1) (Nat.lt_succ_self n)]

theorem binom_fact (n k : Nat) (hk : k ≤ n) :
    binom n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have h0 : k = 0 := Nat.le_zero.mp hk
    subst h0; rfl
  | succ n ih =>
    cases k with
    | zero => simp [binom, fact]
    | succ k =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      if heq : k = n then
        subst heq
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, fact, Nat.mul_one]
        rw [binom_self (k + 1), Nat.one_mul]
      else
        have hk1n : k + 1 ≤ n := Nat.lt_of_le_of_ne hkn heq
        simp only [binom, Nat.succ_sub_succ_eq_sub, Nat.add_mul]
        have hnk : n - k = (n - (k + 1)) + 1 := by
          have hsub : n - (k + 1) + 1 + k = n := by
            rw [Nat.add_assoc, Nat.add_comm 1 k, Nat.sub_add_cancel hk1n]
          exact Nat.sub_eq_of_eq_add hsub.symm
        have t1 : binom n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          rw [fact, Nat.mul_assoc (k + 1), ← Nat.mul_assoc (binom n k),
              Nat.mul_comm (binom n k) (k + 1), Nat.mul_assoc, ih k hkn]
        have hfact_nk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
          conv => lhs; rw [hnk]; rw [fact]
          rw [← hnk]
        have t2 : binom n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          rw [hfact_nk, ← Nat.mul_assoc (fact (k + 1)), Nat.mul_comm (fact (k + 1)) (n - k),
              Nat.mul_assoc (n - k), ← Nat.mul_assoc (binom n (k + 1)),
              Nat.mul_comm (binom n (k + 1)) (n - k), Nat.mul_assoc, ih (k + 1) hk1n]
        rw [t1, t2, ← Nat.add_mul]
        have hadd : (k + 1) + (n - k) = n + 1 := by
          rw [Nat.add_comm k 1, Nat.add_assoc, Nat.add_comm k (n - k),
              Nat.sub_add_cancel hkn, Nat.add_comm]
        rw [hadd, fact]

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem thm9_centralBinom_step (k : Nat) :
    (k + 1) * centralBinom (k + 1) = 2 * (2 * k + 1) * centralBinom k := by
  have h1 := binom_fact (2 * k) k (by rw [Nat.two_mul]; exact Nat.le_add_right k k)
  have h2 := binom_fact (2 * (k + 1)) (k + 1) (by rw [Nat.two_mul]; exact Nat.le_add_right _ _)
  have hsub1 : 2 * k - k = k := by rw [Nat.two_mul]; exact Nat.add_sub_cancel k k
  have hsub2 : 2 * (k + 1) - (k + 1) = k + 1 := by rw [Nat.two_mul]; exact Nat.add_sub_cancel _ _
  rw [hsub1] at h1; rw [hsub2] at h2
  have hf2 : fact (2 * (k + 1)) = 2 * (k + 1) * (2 * k + 1) * fact (2 * k) := by
    have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by rw [Nat.mul_add]
    rw [heq, fact, fact, ← heq, ← Nat.mul_assoc]
  have hpos : 0 < (k + 1) * (fact k * fact k) :=
    Nat.mul_pos (Nat.succ_pos k) (Nat.mul_pos (fact_pos k) (fact_pos k))
  have hlhs : ((k + 1) * centralBinom (k + 1)) * ((k + 1) * (fact k * fact k)) = fact (2 * (k + 1)) := by
    simp only [centralBinom]
    have hfk : fact (k + 1) * fact (k + 1) = (k + 1) * ((k + 1) * (fact k * fact k)) := by
      rw [fact, ← Nat.mul_assoc (k + 1) (fact k), Nat.mul_assoc (k + 1) (fact k),
          ← Nat.mul_assoc (fact k) (k + 1), Nat.mul_comm (fact k) (k + 1),
          Nat.mul_assoc (k + 1) (fact k)]
    rw [Nat.mul_comm (k + 1) (binom (2 * (k + 1)) (k + 1)), Nat.mul_assoc, ← hfk, h2]
  have hrhs : (2 * (2 * k + 1) * centralBinom k) * ((k + 1) * (fact k * fact k)) = fact (2 * (k + 1)) := by
    simp only [centralBinom]
    rw [hf2, ← h1]
    rw [Nat.mul_assoc (2 * (2 * k + 1)), ← Nat.mul_assoc (binom (2 * k) k) (k + 1),
        Nat.mul_comm (binom (2 * k) k) (k + 1), Nat.mul_assoc (k + 1),
        ← Nat.mul_assoc (2 * (2 * k + 1)) (k + 1),
        Nat.mul_assoc 2 (2 * k + 1) (k + 1), Nat.mul_comm (2 * k + 1) (k + 1),
        ← Nat.mul_assoc 2 (k + 1) (2 * k + 1), Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right hpos (hlhs.trans hrhs.symm)

theorem polyEval_nonneg_of_nonneg_coeffs (p : List Int) (x : Int) (hx : 0 ≤ x)
    (hp : p.all (fun c => decide (0 ≤ c)) = true) :
    0 ≤ polyEval p x := by
  induction p with
  | nil => exact Int.le_refl 0
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [polyEval]
    exact Int.add_nonneg hp.1 (Int.mul_nonneg hx (ih hp.2))

theorem aux_step_bound (m : Nat) :
    (2 * (m + 5 + 1) + 1) * (2 * (m + 5 + 1) + 1) * (m + 5 + 1) ≤
    2 * (2 * (m + 5) + 1) * ((2 * (m + 5) + 1) * (2 * (m + 5) + 1)) := by
  let x : Int := (m : Int)
  let pL : List Int := polyMul (polyMul [13, 2] [13, 2]) [6, 1]
  let pR : List Int := polyScale 2 (polyMul [11, 2] (polyMul [11, 2] [11, 2]))
  let pD : List Int := [1648, 971, 188, 12]
  have htrim : polyTrim (polySub pR pL) = polyTrim pD := rfl
  have hev := congrArg (fun p => polyEval p x) htrim
  rw [polyEval_trim, polyEval_trim, polyEval_sub] at hev
  have hDnn : 0 ≤ polyEval pD x :=
    polyEval_nonneg_of_nonneg_coeffs pD x (Int.natCast_nonneg m) rfl
  rw [← hev] at hDnn
  have hle_int : polyEval pL x ≤ polyEval pR x := Int.sub_nonneg.mp hDnn
  have h13 : (13 : Int) + (m : Int) * 2 = ((2 * (m + 5 + 1) + 1 : Nat) : Int) := by
    have : 2 * (m + 5 + 1) + 1 = 13 + m * 2 := by
      rw [Nat.add_assoc m 5 1, Nat.mul_add, Nat.add_assoc, Nat.add_comm (2 * m), Nat.mul_comm 2 m]
    rw [this]; push_cast; rfl
  have h6 : (6 : Int) + (m : Int) * 1 = ((m + 5 + 1 : Nat) : Int) := by
    have : m + 5 + 1 = 6 + m * 1 := by rw [Nat.mul_one, Nat.add_assoc, Nat.add_comm m 6]
    rw [this]; push_cast; rfl
  have h11 : (11 : Int) + (m : Int) * 2 = ((2 * (m + 5) + 1 : Nat) : Int) := by
    have : 2 * (m + 5) + 1 = 11 + m * 2 := by
      rw [Nat.mul_add, Nat.add_assoc, Nat.add_comm (2 * m), Nat.mul_comm 2 m]
    rw [this]; push_cast; rfl
  have hpL : polyEval pL x = (((2 * (m + 5 + 1) + 1) * (2 * (m + 5 + 1) + 1) * (m + 5 + 1) : Nat) : Int) := by
    simp only [pL, polyEval_mul, polyEval, Int.mul_zero, Int.add_zero, x, h13, h6]
    push_cast; rfl
  have hpR : polyEval pR x = ((2 * (2 * (m + 5) + 1) * ((2 * (m + 5) + 1) * (2 * (m + 5) + 1)) : Nat) : Int) := by
    simp only [pR, polyEval_scale, polyEval_mul, polyEval, Int.mul_zero, Int.add_zero, x, h11]
    push_cast
    rw [Int.mul_assoc 2]
  rw [hpL, hpR] at hle_int
  exact Int.ofNat_le.mp hle_int

theorem thm10_centralBinom_gt_sq_from_five :
    ∀ m : Nat, (2 * (m + 5) + 1) * (2 * (m + 5) + 1) < centralBinom (m + 5) := by
  intro m
  induction m with
  | zero => decide
  | succ m ih =>
    let k := m + 5
    have hstep := thm9_centralBinom_step k
    have haux := aux_step_bound m
    have h1 : 2 * (2 * k + 1) * ((2 * k + 1) * (2 * k + 1)) < 2 * (2 * k + 1) * centralBinom k :=
      Nat.mul_lt_mul_of_pos_left ih (Nat.mul_pos (by decide) (Nat.succ_pos _))
    have h2 := Nat.lt_of_le_of_lt haux h1
    rw [← hstep] at h2
    rw [Nat.mul_comm ((2 * (k + 1) + 1) * (2 * (k + 1) + 1)) (k + 1)] at h2
    exact nat_lt_of_mul_lt_mul_left h2

theorem thm11_lambda_critical_at_two :
    2 * (centralBinom 2 + 2 * 2) * (centralBinom 2 + 2 * 2) =
    (2 - 1) * (2 * 2 + 1) * (2 * 2 + 1) * (centralBinom 2 + 2) := rfl

theorem thm12_lambda_strict_instability_all_k_ge_4 :
    ∀ k : Nat, 4 ≤ k →
      (k - 1) * (2 * k + 1) * (2 * k + 1) * (centralBinom k + 2) <
      k * (centralBinom k + 2 * k) * (centralBinom k + 2 * k) := by
  intro k hk
  cases k with
  | zero => contradiction
  | succ k1 =>
    cases k1 with
    | zero => contradiction
    | succ k2 =>
      cases k2 with
      | zero => contradiction
      | succ k3 =>
        cases k3 with
        | zero => contradiction
        | succ k4 =>
          cases k4 with
          | zero => decide
          | succ m =>
            have hcb := thm10_centralBinom_gt_sq_from_five m
            have hkm : m + 4 ≤ m + 5 := Nat.le_succ (m + 4)
            have h2k_pos : 0 < 2 * (m + 5) := by
              rw [Nat.mul_add]; exact Nat.add_pos_right _ (by decide)
            have hsq_lt : (2 * (m + 5) + 1) * (2 * (m + 5) + 1) < centralBinom (m + 5) + 2 * (m + 5) :=
              Nat.lt_trans hcb (Nat.lt_add_of_pos_right h2k_pos)
            have h2_le : 2 ≤ 2 * (m + 5) := by
              rw [Nat.mul_add]; exact Nat.le_add_left 2 (2 * m + 8)
            have hcb2 : centralBinom (m + 5) + 2 ≤ centralBinom (m + 5) + 2 * (m + 5) :=
              Nat.add_le_add_left h2_le _
            have s1 : (m + 4) * ((2 * (m + 5) + 1) * (2 * (m + 5) + 1)) * (centralBinom (m + 5) + 2) ≤
                      (m + 5) * ((2 * (m + 5) + 1) * (2 * (m + 5) + 1)) * (centralBinom (m + 5) + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkm)
            have s2 : (m + 5) * ((2 * (m + 5) + 1) * (2 * (m + 5) + 1)) * (centralBinom (m + 5) + 2) <
                      (m + 5) * (centralBinom (m + 5) + 2 * (m + 5)) * (centralBinom (m + 5) + 2) :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq_lt (Nat.succ_pos _)) (Nat.succ_pos _)
            have s3 : (m + 5) * (centralBinom (m + 5) + 2 * (m + 5)) * (centralBinom (m + 5) + 2) ≤
                      (m + 5) * (centralBinom (m + 5) + 2 * (m + 5)) * (centralBinom (m + 5) + 2 * (m + 5)) :=
              Nat.mul_le_mul_left _ hcb2
            have htot := Nat.lt_of_le_of_lt s1 (Nat.lt_of_lt_of_le s2 s3)
            have hsub : m + 5 - 1 = m + 4 := rfl
            rw [hsub, Nat.mul_assoc (m + 4) (2 * (m + 5) + 1) (2 * (m + 5) + 1)]
            exact htot

-- Exact algebraic Catalan-moment combination identity (universally quantified over k, Ck : Int):
theorem thm13_catalan_moment_collapse (k Ck : Int) :
    2 * (2 * k + 1) * k * (2 * (k + 1) * Ck + 4) +
    k * (4 * k * (Ck - 2) - (2 * k + 1) * (4 * Ck - 8 * (k - 1))) =
    8 * k * k * ((k + 1) * Ck + 2 * k) := by
  -- Evaluate both sides as linear functions of Ck whose k-coefficients match via polyTrim!
  have h1 : 2 * (2 * k + 1) * k * (2 * (k + 1)) + (k * (4 * k) - k * ((2 * k + 1) * 4)) =
            8 * k * k * (k + 1) := by
    let pL : List Int := polyAdd (polyMul (polyMul (polyScale 2 [1, 2]) [0, 1]) (polyScale 2 [1, 1]))
                                 (polySub (polyMul [0, 1] [0, 4]) (polyMul [0, 1] (polyScale 4 [1, 2])))
    let pR : List Int := polyMul (polyScale 8 [0, 0, 1]) [1, 1]
    have ht : polyTrim pL = polyTrim pR := rfl
    have hev := congrArg (fun p => polyEval p k) ht
    simp only [pL, pR, polyEval_trim, polyEval_add, polyEval_sub, polyEval_mul, polyEval_scale,
               polyEval, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] at hev
    rw [Int.mul_comm k 2, Int.add_comm 1 (2 * k), Int.add_comm 1 k, Int.mul_comm k 4,
        Int.mul_comm 4 (2 * k + 1), ← Int.mul_assoc 8 k k] at hev
    exact hev
  have h2 : 2 * (2 * k + 1) * k * 4 + (-(k * (4 * k * 2)) + k * ((2 * k + 1) * (8 * (k - 1)))) =
            8 * k * k * (2 * k) := by
    let pL : List Int := polyAdd (polyScale 4 (polyMul (polyScale 2 [1, 2]) [0, 1]))
                                 (polyAdd (polyNeg (polyScale 8 [0, 0, 1]))
                                          (polyMul [0, 1] (polyMul [1, 2] (polyScale 8 [-1, 1]))))
    let pR : List Int := [0, 0, 0, 16]
    have ht : polyTrim pL = polyTrim pR := rfl
    have hev := congrArg (fun p => polyEval p k) ht
    simp only [pL, pR, polyEval_trim, polyEval_add, polyEval_neg, polyEval_mul, polyEval_scale,
               polyEval, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] at hev
    have ha : 1 + k * 2 = 2 * k + 1 := by rw [Int.mul_comm, Int.add_comm]
    have hb : -1 + k = k - 1 := by rw [Int.add_comm, Int.sub_eq_add_neg]
    have hc : 4 * (2 * (2 * k + 1) * k) = 2 * (2 * k + 1) * k * 4 := Int.mul_comm 4 _
    have hd : 8 * (k * k) = k * (4 * k * 2) := by
      have h8 : (8 : Int) = 4 * 2 := rfl
      rw [h8, Int.mul_comm (4 * 2) (k * k), Int.mul_assoc k k (4 * 2)]
      apply congrArg (k * ·)
      rw [← Int.mul_assoc k 4 2, Int.mul_comm k 4]
    have he : k * (k * (k * 16)) = 8 * k * k * (2 * k) := by
      have h16 : (16 : Int) = 8 * 2 := rfl
      rw [h16, ← Int.mul_assoc k 8 2, Int.mul_comm k 8, Int.mul_assoc 8 k 2, Int.mul_comm k 2,
          ← Int.mul_assoc k 8 (2 * k), Int.mul_comm k 8, Int.mul_assoc 8 k (2 * k),
          ← Int.mul_assoc k 8 (k * (2 * k)), Int.mul_comm k 8, Int.mul_assoc 8 k (k * (2 * k)),
          ← Int.mul_assoc 8 k (k * (2 * k)), ← Int.mul_assoc (8 * k) k (2 * k)]
    rw [ha, hb, hc, hd, he] at hev
    exact hev
  -- Combine h1*Ck + h2 without ac_rfl:
  have hL :
      2 * (2 * k + 1) * k * (2 * (k + 1) * Ck + 4) +
      k * (4 * k * (Ck - 2) - (2 * k + 1) * (4 * Ck - 8 * (k - 1))) =
      (2 * (2 * k + 1) * k * (2 * (k + 1)) + (k * (4 * k) - k * ((2 * k + 1) * 4))) * Ck +
      (2 * (2 * k + 1) * k * 4 + (-(k * (4 * k * 2)) + k * ((2 * k + 1) * (8 * (k - 1))))) := by
    let A := 2 * (2 * k + 1) * k * (2 * (k + 1) * Ck)
    let B := 2 * (2 * k + 1) * k * 4
    let C := k * (4 * k * Ck)
    let D := -(k * (4 * k * 2))
    let E := -(k * ((2 * k + 1) * (4 * Ck)))
    let F := k * ((2 * k + 1) * (8 * (k - 1)))
    have hstep1 :
        2 * (2 * k + 1) * k * (2 * (k + 1) * Ck + 4) +
        k * (4 * k * (Ck - 2) - (2 * k + 1) * (4 * Ck - 8 * (k - 1))) =
        (A + B) + ((C + D) + (E + F)) := by
      simp only [A, B, C, D, E, F, Int.mul_add, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.mul_neg]
    have hstep2 : (A + B) + ((C + D) + (E + F)) = (A + (C + E)) + (B + (D + F)) := by
      rw [Int.add_assoc C D (E + F), ← Int.add_assoc D E F, Int.add_comm D E,
          Int.add_assoc E D F, ← Int.add_assoc C E (D + F),
          Int.add_assoc A B ((C + E) + (D + F)), ← Int.add_assoc B (C + E) (D + F),
          Int.add_comm B (C + E), Int.add_assoc (C + E) B (D + F),
          ← Int.add_assoc A (C + E) (B + (D + F))]
    have hstep3 : A + (C + E) =
        (2 * (2 * k + 1) * k * (2 * (k + 1)) + (k * (4 * k) - k * ((2 * k + 1) * 4))) * Ck := by
      have ha1 : A = (2 * (2 * k + 1) * k * (2 * (k + 1))) * Ck := by
        dsimp only [A]; rw [← Int.mul_assoc (2 * (2 * k + 1) * k) (2 * (k + 1)) Ck]
      have hc1 : C = (k * (4 * k)) * Ck := by
        dsimp only [C]; rw [← Int.mul_assoc k (4 * k) Ck]
      have he1 : E = -(k * ((2 * k + 1) * 4)) * Ck := by
        dsimp only [E]
        rw [← Int.mul_assoc (2 * k + 1) 4 Ck, ← Int.mul_assoc k ((2 * k + 1) * 4) Ck, Int.neg_mul]
      rw [ha1, hc1, he1, Int.add_mul, Int.sub_eq_add_neg, Int.add_mul, Int.add_mul]
    rw [hstep1, hstep2, hstep3]
  rw [hL, h1, h2, Int.mul_assoc (8 * k * k) (k + 1) Ck, ← Int.mul_add]

-- Complete Axiom Audit on all 13 theorems:
#print axioms thm1_matchings8_count
#print axioms thm2_V8_constant_diag_six
#print axioms thm3_V8_exact_permanent
#print axioms thm4_V8_rayleigh_strict_violation
#print axioms thm5_V8p_two_term_strict_violation
#print axioms thm6_D4d_minor2_poly_identity
#print axioms thm7_D4d_det3_poly_identity
#print axioms thm8_D4d_continuum_interval_negative
#print axioms thm9_centralBinom_step
#print axioms thm10_centralBinom_gt_sq_from_five
#print axioms thm11_lambda_critical_at_two
#print axioms thm12_lambda_strict_instability_all_k_ge_4
#print axioms thm13_catalan_moment_collapse

end RealPOTOrder8
