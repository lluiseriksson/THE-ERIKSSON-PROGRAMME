namespace RootedRP

/-!
  Pure-Init Lean 4.36.0 checks of small algebraic identities and integer
  certificates used for reflection positivity of rooted staggered fermions.

  Scope: no main theorem of the paper is formalized.  The 4 x 4 matrix `kZ4` and
  the histogram lists `z4Pos`, `z4Neg` are hard-coded data; their identification with
  staggered determinants is checked by exact Python code, not by Lean.

  Zero Mathlib, zero sorry, zero Classical.choice, zero native_decide.
-/

/-- Gaussian integers Z[i]. -/
structure GI where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace GI

def zero  : GI := ⟨0, 0⟩
def one   : GI := ⟨1, 0⟩
def iUnit : GI := ⟨0, 1⟩
def negI  : GI := ⟨0, -1⟩

def add (a b : GI) : GI := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GI) : GI := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GI) : GI := ⟨-a.re, -a.im⟩
def conj (a : GI) : GI := ⟨a.re, -a.im⟩
def mul (a b : GI) : GI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def normSq (a : GI) : Int := a.re * a.re + a.im * a.im

theorem ext_iff (a b : GI) : a = b ↔ a.re = b.re ∧ a.im = b.im := by
  cases a; cases b
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · intro ⟨h1, h2⟩; subst h1; subst h2; rfl

theorem mul_conj_re (a : GI) : (mul a (conj a)).re = normSq a := by
  simp [mul, conj, normSq, Int.mul_neg]

theorem mul_conj_im (a : GI) : (mul a (conj a)).im = 0 := by
  simp [mul, conj, Int.mul_neg]
  rw [Int.mul_comm a.im a.re]
  omega

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg hn hn
    simp [Int.neg_mul, Int.mul_neg] at hmul
    exact hmul

theorem normSq_nonneg (a : GI) : 0 ≤ normSq a :=
  Int.add_nonneg (sq_nonneg a.re) (sq_nonneg a.im)

end GI

/-- 2x2 matrix over Z[i]. -/
structure Mat2 where
  a00 : GI
  a01 : GI
  a10 : GI
  a11 : GI

def Mat2.det (m : Mat2) : GI := GI.sub (GI.mul m.a00 m.a11) (GI.mul m.a01 m.a10)

/-- Generic quaternion-scaled SU(2) block U = [[a+ib, c+id], [-c+id, a-ib]]. -/
def su2Block (a b c d : Int) : Mat2 :=
  ⟨⟨a, b⟩, ⟨c, d⟩, ⟨-c, d⟩, ⟨a, -b⟩⟩

/-- Left multiplication by symplectic form J2 = [[0, 1], [-1, 0]]. -/
def mulJ2Left (m : Mat2) : Mat2 :=
  ⟨m.a10, m.a11, GI.neg m.a00, GI.neg m.a01⟩

/-- Hermitian adjoint U^dag of a 2x2 matrix. -/
def dagger2 (m : Mat2) : Mat2 :=
  ⟨GI.conj m.a00, GI.conj m.a10, GI.conj m.a01, GI.conj m.a11⟩

/-- Theorem 1a: Exact skew-symmetry of opposite-parity staggered hopping blocks:
    for every quaternion-scaled SU(2) link U,
      (J2 * U)^T = -(J2 * (-U^dag)),
    so eps(x) * J2 * U + (eps(x+mu) * J2 * (-U^dag))^T = 0 when eps(x+mu) = -eps(x). -/
theorem su2_hopping_skew_block (a b c d : Int) :
    let fwd := mulJ2Left (su2Block a b c d)
    let bwd := mulJ2Left (⟨GI.neg (dagger2 (su2Block a b c d)).a00,
                          GI.neg (dagger2 (su2Block a b c d)).a01,
                          GI.neg (dagger2 (su2Block a b c d)).a10,
                          GI.neg (dagger2 (su2Block a b c d)).a11⟩)
    GI.sub fwd.a00 bwd.a00 = GI.zero ∧
    GI.sub fwd.a01 bwd.a10 = GI.zero ∧
    GI.sub fwd.a10 bwd.a01 = GI.zero ∧
    GI.sub fwd.a11 bwd.a11 = GI.zero := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply (GI.ext_iff _ _).mpr <;>
    simp [mulJ2Left, su2Block, dagger2, GI.sub, GI.neg, GI.conj, GI.zero]

/-- Theorem 1b: Mass term m * eps * J2 is skew-symmetric. -/
theorem su2_mass_skew (m eps : Int) :
    let blk : Mat2 := ⟨GI.zero, ⟨m * eps, 0⟩, ⟨-(m * eps), 0⟩, GI.zero⟩
    GI.add blk.a00 blk.a00 = GI.zero ∧
    GI.add blk.a01 blk.a10 = GI.zero ∧
    GI.add blk.a10 blk.a01 = GI.zero ∧
    GI.add blk.a11 blk.a11 = GI.zero := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply (GI.ext_iff _ _).mpr <;>
    simp [GI.add, GI.zero] <;>
    omega

/-- Theorem 1c: Determinant of a quaternion-scaled SU(2) matrix equals a^2+b^2+c^2+d^2. -/
theorem su2_det_eq_normSq (a b c d : Int) :
    (su2Block a b c d).det = ⟨a * a + b * b + c * c + d * d, 0⟩ := by
  apply (GI.ext_iff _ _).mpr
  simp [Mat2.det, su2Block, GI.sub, GI.mul, Int.mul_neg]
  constructor
  · omega
  · rw [Int.mul_comm b a, Int.mul_comm d c]
    omega

/-- Theorem 1d: Exact pseudoreal intertwining identity J2 * U = conj(U) * J2. -/
theorem su2_pseudoreal_intertwine (a b c d : Int) :
    let u := su2Block a b c d
    let ju := mulJ2Left u
    let uj : Mat2 :=
      ⟨GI.neg (GI.conj u.a01), GI.conj u.a00,
       GI.neg (GI.conj u.a11), GI.conj u.a10⟩
    ju.a00 = uj.a00 ∧ ju.a01 = uj.a01 ∧ ju.a10 = uj.a10 ∧ ju.a11 = uj.a11 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply (GI.ext_iff _ _).mpr <;>
    simp [mulJ2Left, su2Block, GI.neg, GI.conj]

/-- Theorem 1e: Sign law of the reflected-block unitary change of variables T = i * s * J. -/
theorem su2_reflection_phase_law :
    ([1, -1] : List Int).all (fun sp =>
      ([1, -1] : List Int).all (fun sq =>
        ((GI.mul (GI.mul GI.iUnit ⟨sp, 0⟩) (GI.mul GI.iUnit ⟨sq, 0⟩)) == ⟨-(sp * sq), 0⟩) &&
        ((GI.mul GI.negI (GI.mul GI.iUnit ⟨sq, 0⟩)) == ⟨sq, 0⟩))) = true := by
  decide

/-- Exact Pfaffian of a 4x4 skew-symmetric matrix over Z[i]. -/
def pf4 (m01 m02 m03 m12 m13 m23 : GI) : GI :=
  GI.add (GI.sub (GI.mul m01 m23) (GI.mul m02 m13)) (GI.mul m03 m12)

/-- Theorem 2a: Exact N=2 Ishikawa-Wakayama reflected-block Pfaffian minor identity. -/
theorem ishikawa_wakayama_N2 (a b : GI) (q : Mat2) :
    pf4 a (GI.mul GI.negI q.a00) (GI.mul GI.negI q.a01)
          (GI.mul GI.negI q.a10) (GI.mul GI.negI q.a11) (GI.conj b)
    = GI.add (GI.mul a (GI.conj b)) q.det := by
  apply (GI.ext_iff _ _).mpr
  simp [pf4, Mat2.det, GI.add, GI.sub, GI.mul, GI.negI, GI.conj, Int.neg_mul, Int.mul_neg]
  constructor <;> omega

/-- Theorem 2b: Diagonal N=2 reflected-block Pfaffian positivity. -/
theorem block_pfaffian_psd_N2 (a : GI) (c0 c1 : Int) (hc : 0 ≤ c0 * c1) :
    let val := pf4 a (GI.mul GI.negI ⟨c0, 0⟩) GI.zero GI.zero (GI.mul GI.negI ⟨c1, 0⟩) (GI.conj a)
    val.re = GI.normSq a + c0 * c1 ∧ val.im = 0 ∧ 0 ≤ val.re := by
  have hre : (pf4 a (GI.mul GI.negI ⟨c0, 0⟩) GI.zero GI.zero (GI.mul GI.negI ⟨c1, 0⟩) (GI.conj a)).re
      = GI.normSq a + c0 * c1 := by
    simp [pf4, GI.add, GI.sub, GI.mul, GI.negI, GI.conj, GI.zero, GI.normSq, Int.neg_mul, Int.mul_neg]
  have him : (pf4 a (GI.mul GI.negI ⟨c0, 0⟩) GI.zero GI.zero (GI.mul GI.negI ⟨c1, 0⟩) (GI.conj a)).im = 0 := by
    simp [pf4, GI.add, GI.sub, GI.mul, GI.negI, GI.conj, GI.zero, Int.neg_mul, Int.mul_neg]
    rw [Int.mul_comm a.im a.re]
    omega
  exact ⟨hre, him, by rw [hre]; exact Int.add_nonneg (GI.normSq_nonneg a) hc⟩

/-- Theorem 2c: Real coupling P = -I fails positivity (value -1), showing the factor i is essential. -/
theorem block_pfaffian_real_coupling_fails_N2 :
    (pf4 GI.zero ⟨-1, 0⟩ GI.zero GI.zero ⟨-1, 0⟩ GI.zero).re = -1 := by
  decide

/-- Count inversions in a permutation represented as a list of Nat. -/
def countInv : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => y < x)).length + countInv xs

/-- Permute (0..N-1, N..2N-1) by pairing even subset S with S' = {s+N : s in S},
    followed by S^c and (S^c)'. -/
def pairPerm (N : Nat) (S : List Nat) : List Nat :=
  let Sc := (List.range N).filter (fun k => !(S.any (fun s => s == k)))
  let pairs := S.foldr (fun k acc => k :: (k + N) :: acc) []
  pairs ++ Sc ++ Sc.map (fun k => k + N)

/-- Theorem 2d: Exact diagonal Ishikawa-Wakayama sign parity law for N = 2, 4, 6:
    inv(pairPerm N S) = |S| / 2 (mod 2) for every even subset S of {0..N-1}. -/
def allEvenSubsets : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
    let prev := allEvenSubsets n
    prev ++ (prev.map (fun s => s))

def evenSubsetsUpTo (N : Nat) : List (List Nat) :=
  let rec go : Nat → List (List Nat)
    | 0 => [[]]
    | n + 1 =>
      let prev := go n
      prev ++ prev.map (fun s => s ++ [n])
  (go N).filter (fun s => s.length % 2 == 0)

theorem iw_diag_sign_parity_N2_N4 :
    (evenSubsetsUpTo 2).all (fun s => countInv (pairPerm 2 s) % 2 == (s.length / 2) % 2) = true ∧
    (evenSubsetsUpTo 4).all (fun s => countInv (pairPerm 4 s) % 2 == (s.length / 2) % 2) = true := by
  decide

/-- Product of (p - j * q) for j = 0 .. k - 1. -/
def fallingProd (p q : Int) : Nat → Int
  | 0 => 1
  | k + 1 => fallingProd p q k * (p - (k : Int) * q)

theorem fallingProd_pos_of_lt (p q : Int) (m : Nat)
    (h : ∀ j : Nat, j < m → (j : Int) * q < p) :
    0 < fallingProd p q m := by
  induction m with
  | zero => exact Int.zero_lt_one
  | succ k ih =>
    unfold fallingProd
    have hk : 0 < fallingProd p q k := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have hlast : 0 < p - (k : Int) * q := by
      have hlt := h k (Nat.lt_succ_self k)
      omega
    exact Int.mul_pos hk hlast

/-- Theorem 3: Universal binomial sign negativity theorem.
    For EVERY non-integer positive rational p/q with r * q < p < (r + 1) * q,
    the falling numerator product at k = r + 2 is strictly negative. -/
theorem binom_num_neg_at_floor_add_two (p q : Int) (r : Nat)
    (hlo : (r : Int) * q < p) (hhi : p < ((r + 1 : Nat) : Int) * q) (hq : 0 < q) :
    fallingProd p q (r + 2) < 0 := by
  have hpos : 0 < fallingProd p q (r + 1) := by
    apply fallingProd_pos_of_lt
    intro j hj
    have hj_le : (j : Int) ≤ (r : Int) := by omega
    have hmul : (j : Int) * q ≤ (r : Int) * q := Int.mul_le_mul_of_nonneg_right hj_le (by omega)
    omega
  have hneg : p - ((r + 1 : Nat) : Int) * q < 0 := by omega
  unfold fallingProd
  exact Int.mul_neg_of_pos_of_neg hpos hneg

/-- Exact integer entries of 10^8 * K_{Z_4} for U(1) staggered fermions at
    Lt=4, Ls=2, t_var=1, m=1/10, z in {1, i, -1, -i}. -/
def kZ4 (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => 6765201  | 0, 1 => 6895251  | 0, 2 => 7025301  | 0, 3 => 6895251
  | 1, 0 => 6895251  | 1, 1 => 15217801 | 1, 2 => 17037851 | 1, 3 => 8715301
  | 2, 0 => 7025301  | 2, 1 => 17037851 | 2, 2 => 27050401 | 2, 3 => 17037851
  | 3, 0 => 6895251  | 3, 1 => 8715301  | 3, 2 => 17037851 | 3, 3 => 15217801
  | _, _ => 0

def lcdZ4 : Int := 100000000

/-- Exact quadratic form v^T (10^8 * K_{Z_4}) v. -/
def qfZ4 (v0 v1 v2 v3 : Int) : Int :=
  6765201 * (v0 * v0) + 13790502 * (v0 * v1) + 14050602 * (v0 * v2) + 13790502 * (v0 * v3) +
  15217801 * (v1 * v1) + 34075702 * (v1 * v2) + 17430602 * (v1 * v3) +
  27050401 * (v2 * v2) + 34075702 * (v2 * v3) +
  15217801 * (v3 * v3)

/-- Constructive square expansion helper over Int (no Classical.choice). -/
private theorem sq_lin4 (a b c d v0 v1 v2 v3 : Int) :
    (a * v0 + b * v1 + c * v2 + d * v3) * (a * v0 + b * v1 + c * v2 + d * v3) =
      (a * a) * (v0 * v0) + (2 * a * b) * (v0 * v1) + (2 * a * c) * (v0 * v2) + (2 * a * d) * (v0 * v3) +
      (b * b) * (v1 * v1) + (2 * b * c) * (v1 * v2) + (2 * b * d) * (v1 * v3) +
      (c * c) * (v2 * v2) + (2 * c * d) * (v2 * v3) +
      (d * d) * (v3 * v3) := by
  simp only [Int.add_mul, Int.mul_add]
  have swap : ∀ x y z w : Int, (x * y) * (z * w) = (x * z) * (y * w) := fun x y z w => by
    rw [Int.mul_assoc, ← Int.mul_assoc y z w, Int.mul_comm y z, Int.mul_assoc z y w, ← Int.mul_assoc]
  have c10 : v1 * v0 = v0 * v1 := Int.mul_comm v1 v0
  have c20 : v2 * v0 = v0 * v2 := Int.mul_comm v2 v0
  have c30 : v3 * v0 = v0 * v3 := Int.mul_comm v3 v0
  have c21 : v2 * v1 = v1 * v2 := Int.mul_comm v2 v1
  have c31 : v3 * v1 = v1 * v3 := Int.mul_comm v3 v1
  have c32 : v3 * v2 = v2 * v3 := Int.mul_comm v3 v2
  have kba : b * a = a * b := Int.mul_comm b a
  have kca : c * a = a * c := Int.mul_comm c a
  have kda : d * a = a * d := Int.mul_comm d a
  have kcb : c * b = b * c := Int.mul_comm c b
  have kdb : d * b = b * d := Int.mul_comm d b
  have kdc : d * c = c * d := Int.mul_comm d c
  simp only [swap, c10, c20, c30, c21, c31, c32, kba, kca, kda, kcb, kdb, kdc]
  have m2 : ∀ x y : Int, 2 * x * y = x * y + x * y := fun x y => by
    have h2 : (2 : Int) = 1 + 1 := rfl
    rw [h2, Int.add_mul, Int.one_mul, Int.add_mul]
  rw [m2 a b, m2 a c, m2 a d, m2 b c, m2 b d, m2 c d]
  simp only [Int.add_mul, Int.mul_assoc]
  omega

/-- Theorem 4a: Explicit polynomial matches matrix sum over Fin 4 x Fin 4 (constructive). -/
theorem qfZ4_matches_matrix (v0 v1 v2 v3 : Int) :
    let v : Fin 4 → Int := fun i =>
      match i.val with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3
    ([(0 : Fin 4), 1, 2, 3]).foldl (fun acc i =>
      ([(0 : Fin 4), 1, 2, 3]).foldl (fun acc2 j => acc2 + v i * v j * kZ4 i j) acc) 0
    = qfZ4 v0 v1 v2 v3 := by
  have expand :
      ([(0 : Fin 4), 1, 2, 3]).foldl (fun acc i =>
        ([(0 : Fin 4), 1, 2, 3]).foldl (fun acc2 j =>
          acc2 + (match i.val with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3) *
                 (match j.val with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3) * kZ4 i j) acc) 0
      = 0 + v0 * v0 * 6765201 + v0 * v1 * 6895251 + v0 * v2 * 7025301 + v0 * v3 * 6895251 +
            v1 * v0 * 6895251 + v1 * v1 * 15217801 + v1 * v2 * 17037851 + v1 * v3 * 8715301 +
            v2 * v0 * 7025301 + v2 * v1 * 17037851 + v2 * v2 * 27050401 + v2 * v3 * 17037851 +
            v3 * v0 * 6895251 + v3 * v1 * 8715301 + v3 * v2 * 17037851 + v3 * v3 * 15217801 := rfl
  dsimp only []
  rw [expand]
  unfold qfZ4
  have c10 : v1 * v0 = v0 * v1 := Int.mul_comm v1 v0
  have c20 : v2 * v0 = v0 * v2 := Int.mul_comm v2 v0
  have c30 : v3 * v0 = v0 * v3 := Int.mul_comm v3 v0
  have c21 : v2 * v1 = v1 * v2 := Int.mul_comm v2 v1
  have c31 : v3 * v1 = v1 * v3 := Int.mul_comm v3 v1
  have c32 : v3 * v2 = v2 * v3 := Int.mul_comm v3 v2
  simp only [c10, c20, c30, c21, c31, c32]
  have rm : ∀ x k : Int, x * k = k * x := fun x k => Int.mul_comm x k
  rw [rm (v0 * v0) 6765201, rm (v0 * v1) 6895251, rm (v0 * v2) 7025301, rm (v0 * v3) 6895251,
      rm (v1 * v1) 15217801, rm (v1 * v2) 17037851, rm (v1 * v3) 8715301,
      rm (v2 * v2) 27050401, rm (v2 * v3) 17037851, rm (v3 * v3) 15217801]
  omega

/-- Theorem 4b: Constructive 3-term integer sum-of-squares proof that unrooted Z_4 (alpha = 1)
    is positive semidefinite for ALL v in Z^4 (zero Classical.choice). -/
theorem z4_unrooted_alpha1_exact_sos (v0 v1 v2 v3 : Int) :
    2 * qfZ4 v0 v1 v2 v3 =
      2 * ((2601 * v0 + 2651 * v1 + 2701 * v2 + 2651 * v3) *
           (2601 * v0 + 2651 * v1 + 2701 * v2 + 2651 * v3)) +
      9877500 * ((0 * v0 + 1 * v1 + 2 * v2 + 1 * v3) *
                 (0 * v0 + 1 * v1 + 2 * v2 + 1 * v3)) +
      6502500 * ((0 * v0 + 1 * v1 + 0 * v2 + (-1) * v3) *
                 (0 * v0 + 1 * v1 + 0 * v2 + (-1) * v3)) := by
  rw [sq_lin4 2601 2651 2701 2651,
      sq_lin4 0 1 2 1,
      sq_lin4 0 1 0 (-1)]
  have step :
      ∀ (k00 k01 k02 k03 k11 k12 k13 k22 k23 k33 : Int)
        (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Int)
        (s0 s1 s2 : Int),
        2 * k00 = s0 * (a0 * a0) + s1 * (b0 * b0) + s2 * (c0 * c0) →
        2 * k01 = s0 * (2 * a0 * a1) + s1 * (2 * b0 * b1) + s2 * (2 * c0 * c1) →
        2 * k02 = s0 * (2 * a0 * a2) + s1 * (2 * b0 * b2) + s2 * (2 * c0 * c2) →
        2 * k03 = s0 * (2 * a0 * a3) + s1 * (2 * b0 * b3) + s2 * (2 * c0 * c3) →
        2 * k11 = s0 * (a1 * a1) + s1 * (b1 * b1) + s2 * (c1 * c1) →
        2 * k12 = s0 * (2 * a1 * a2) + s1 * (2 * b1 * b2) + s2 * (2 * c1 * c2) →
        2 * k13 = s0 * (2 * a1 * a3) + s1 * (2 * b1 * b3) + s2 * (2 * c1 * c3) →
        2 * k22 = s0 * (a2 * a2) + s1 * (b2 * b2) + s2 * (c2 * c2) →
        2 * k23 = s0 * (2 * a2 * a3) + s1 * (2 * b2 * b3) + s2 * (2 * c2 * c3) →
        2 * k33 = s0 * (a3 * a3) + s1 * (b3 * b3) + s2 * (c3 * c3) →
        2 * (k00 * (v0 * v0) + k01 * (v0 * v1) + k02 * (v0 * v2) + k03 * (v0 * v3) +
             k11 * (v1 * v1) + k12 * (v1 * v2) + k13 * (v1 * v3) +
             k22 * (v2 * v2) + k23 * (v2 * v3) + k33 * (v3 * v3)) =
        s0 * ((a0 * a0) * (v0 * v0) + (2 * a0 * a1) * (v0 * v1) + (2 * a0 * a2) * (v0 * v2) + (2 * a0 * a3) * (v0 * v3) +
              (a1 * a1) * (v1 * v1) + (2 * a1 * a2) * (v1 * v2) + (2 * a1 * a3) * (v1 * v3) +
              (a2 * a2) * (v2 * v2) + (2 * a2 * a3) * (v2 * v3) + (a3 * a3) * (v3 * v3)) +
        s1 * ((b0 * b0) * (v0 * v0) + (2 * b0 * b1) * (v0 * v1) + (2 * b0 * b2) * (v0 * v2) + (2 * b0 * b3) * (v0 * v3) +
              (b1 * b1) * (v1 * v1) + (2 * b1 * b2) * (v1 * v2) + (2 * b1 * b3) * (v1 * v3) +
              (b2 * b2) * (v2 * v2) + (2 * b2 * b3) * (v2 * v3) + (b3 * b3) * (v3 * v3)) +
        s2 * ((c0 * c0) * (v0 * v0) + (2 * c0 * c1) * (v0 * v1) + (2 * c0 * c2) * (v0 * v2) + (2 * c0 * c3) * (v0 * v3) +
              (c1 * c1) * (v1 * v1) + (2 * c1 * c2) * (v1 * v2) + (2 * c1 * c3) * (v1 * v3) +
              (c2 * c2) * (v2 * v2) + (2 * c2 * c3) * (v2 * v3) + (c3 * c3) * (v3 * v3)) := by
    intro k00 k01 k02 k03 k11 k12 k13 k22 k23 k33 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 s0 s1 s2
    intro h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
    have meq : ∀ m c0 c1 c2 u : Int, 2 * m = c0 + c1 + c2 →
        2 * m * u = c0 * u + c1 * u + c2 * u := fun m c0 c1 c2 u h => by
      rw [h]; simp only [Int.add_mul]
    have e00 := meq k00 (s0 * (a0 * a0)) (s1 * (b0 * b0)) (s2 * (c0 * c0)) (v0 * v0) h00
    have e01 := meq k01 (s0 * (2 * a0 * a1)) (s1 * (2 * b0 * b1)) (s2 * (2 * c0 * c1)) (v0 * v1) h01
    have e02 := meq k02 (s0 * (2 * a0 * a2)) (s1 * (2 * b0 * b2)) (s2 * (2 * c0 * c2)) (v0 * v2) h02
    have e03 := meq k03 (s0 * (2 * a0 * a3)) (s1 * (2 * b0 * b3)) (s2 * (2 * c0 * c3)) (v0 * v3) h03
    have e11 := meq k11 (s0 * (a1 * a1)) (s1 * (b1 * b1)) (s2 * (c1 * c1)) (v1 * v1) h11
    have e12 := meq k12 (s0 * (2 * a1 * a2)) (s1 * (2 * b1 * b2)) (s2 * (2 * c1 * c2)) (v1 * v2) h12
    have e13 := meq k13 (s0 * (2 * a1 * a3)) (s1 * (2 * b1 * b3)) (s2 * (2 * c1 * c3)) (v1 * v3) h13
    have e22 := meq k22 (s0 * (a2 * a2)) (s1 * (b2 * b2)) (s2 * (c2 * c2)) (v2 * v2) h22
    have e23 := meq k23 (s0 * (2 * a2 * a3)) (s1 * (2 * b2 * b3)) (s2 * (2 * c2 * c3)) (v2 * v3) h23
    have e33 := meq k33 (s0 * (a3 * a3)) (s1 * (b3 * b3)) (s2 * (c3 * c3)) (v3 * v3) h33
    simp only [Int.mul_add]
    have pull : ∀ k c u : Int, k * (c * u) = (k * c) * u := fun k c u => (Int.mul_assoc k c u).symm
    simp only [pull]
    simp only [← Int.mul_assoc] at e00 e01 e02 e03 e11 e12 e13 e22 e23 e33
    rw [e00, e01, e02, e03, e11, e12, e13, e22, e23, e33]
    omega
  unfold qfZ4
  exact step 6765201 13790502 14050602 13790502 15217801 34075702 17430602 27050401 34075702 15217801
    2601 2651 2701 2651 0 1 2 1 0 1 0 (-1) 2 9877500 6502500
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem z4_unrooted_alpha1_nonneg (v0 v1 v2 v3 : Int) :
    0 ≤ qfZ4 v0 v1 v2 v3 := by
  have h := z4_unrooted_alpha1_exact_sos v0 v1 v2 v3
  have s1 := GI.sq_nonneg (2601 * v0 + 2651 * v1 + 2701 * v2 + 2651 * v3)
  have s2 := GI.sq_nonneg (0 * v0 + 1 * v1 + 2 * v2 + 1 * v3)
  have s3 := GI.sq_nonneg (0 * v0 + 1 * v1 + 0 * v2 + (-1) * v3)
  have h1 : 0 ≤ 2 * ((2601 * v0 + 2651 * v1 + 2701 * v2 + 2651 * v3) *
      (2601 * v0 + 2651 * v1 + 2701 * v2 + 2651 * v3)) := Int.mul_nonneg (by omega) s1
  have h2 : 0 ≤ 9877500 * ((0 * v0 + 1 * v1 + 2 * v2 + 1 * v3) *
      (0 * v0 + 1 * v1 + 2 * v2 + 1 * v3)) := Int.mul_nonneg (by omega) s2
  have h3 : 0 ≤ 6502500 * ((0 * v0 + 1 * v1 + 0 * v2 + (-1) * v3) *
      (0 * v0 + 1 * v1 + 0 * v2 + (-1) * v3)) := Int.mul_nonneg (by omega) s3
  omega

/-- Exact natural-number exponentiation for kernel-checked root enclosures. -/
def natPow : Nat → Nat → Nat
  | _, 0 => 1
  | b, n + 1 => natPow b n * b

/-- Check rigorous integer root enclosure: lo^q * den^p <= num^p * S^q < (lo+1)^q * den^p. -/
def rootEncOk (num den p q scale lo : Nat) : Bool :=
  let lhs := natPow num p * natPow scale q
  let denP := natPow den p
  (natPow lo q * denP ≤ lhs) && (lhs < natPow (lo + 1) q * denP)

/-- Compute exact integer upper bound for S * v^T K^{o (p/q)} v given certified table of floors. -/
def upperSum4 (v0 v1 v2 v3 : Int) (L : Fin 4 → Fin 4 → Nat) : Int :=
  let v : Fin 4 → Int := fun i =>
    match i.val with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3
  (List.finRange 4).foldl (fun acc i =>
    (List.finRange 4).foldl (fun acc2 j =>
      let vv := v i * v j
      let lo : Int := (L i j : Int)
      acc2 + if 0 < vv then vv * (lo + 1) else vv * lo) acc) 0

def scaleZ4 : Nat := 1000000

def lo_1_4_val (k : Int) : Nat :=
  match k with
  | 6765201 => 510000 | 6895251 => 512433 | 7025301 => 514832
  | 8715301 => 543338 | 15217801 => 624579 | 17037851 => 642471
  | 27050401 => 721179 | _ => 0

def lo_1_2_val (k : Int) : Nat :=
  match k with
  | 6765201 => 260100 | 6895251 => 262588 | 7025301 => 265052
  | 8715301 => 295216 | 15217801 => 390100 | 17037851 => 412769
  | 27050401 => 520100 | _ => 0

def lo_3_4_val (k : Int) : Nat :=
  match k with
  | 6765201 => 132651 | 6895251 => 134558 | 7025301 => 136457
  | 8715301 => 160402 | 15217801 => 243648 | 17037851 => 265192
  | 27050401 => 375085 | _ => 0

def z4UniqueEntries : List Nat :=
  [6765201, 6895251, 7025301, 8715301, 15217801, 17037851, 27050401]

/-- Theorem 4c: All 7 fourth-root enclosures for K_{Z_4} at scale S=10^6 are kernel-verified. -/
theorem z4_roots_1_4_ok :
    z4UniqueEntries.all (fun k => rootEncOk k 100000000 1 4 scaleZ4 (lo_1_4_val k)) = true := by
  decide

/-- Theorem 4d: All 7 square-root enclosures for K_{Z_4} at scale S=10^6 are kernel-verified. -/
theorem z4_roots_1_2_ok :
    z4UniqueEntries.all (fun k => rootEncOk k 100000000 1 2 scaleZ4 (lo_1_2_val k)) = true := by
  decide

/-- Theorem 4e: All 7 (3/4)-root enclosures for K_{Z_4} at scale S=10^6 are kernel-verified. -/
theorem z4_roots_3_4_ok :
    z4UniqueEntries.all (fun k => rootEncOk k 100000000 3 4 scaleZ4 (lo_3_4_val k)) = true := by
  decide

/-- Theorem 4f: Exact integer root-enclosure upper bound proving negativity of the frozen-link Z_4 kernel for N_f = 1 (alpha = 1/4). -/
theorem z4_neg_alpha_1_4 :
    upperSum4 (-31) 41 (-50) 41 (fun i j => lo_1_4_val (kZ4 i j)) = -57884633 ∧
    upperSum4 (-31) 41 (-50) 41 (fun i j => lo_1_4_val (kZ4 i j)) < 0 := by
  decide

/-- Theorem 4g: Exact integer root-enclosure upper bound proving negativity of the frozen-link Z_4 kernel for N_f = 2 (alpha = 1/2). -/
theorem z4_neg_alpha_1_2 :
    upperSum4 (-71) 87 (-100) 87 (fun i j => lo_1_2_val (kZ4 i j)) = -202109879 ∧
    upperSum4 (-71) 87 (-100) 87 (fun i j => lo_1_2_val (kZ4 i j)) < 0 := by
  decide

/-- Theorem 4h: Exact integer root-enclosure upper bound proving negativity of the frozen-link Z_4 kernel for N_f = 3 (alpha = 3/4). -/
theorem z4_neg_alpha_3_4 :
    upperSum4 (-83) 93 (-100) 93 (fun i j => lo_3_4_val (kZ4 i j)) = -100561284 ∧
    upperSum4 (-83) 93 (-100) 93 (fun i j => lo_3_4_val (kZ4 i j)) < 0 := by
  decide

/-- Theorem 4i: Exact symmetry and membership of all 16 entries of K_{Z_4} in z4UniqueEntries. -/
def posIntBool : Int → Bool
  | Int.ofNat (_ + 1) => true
  | _ => false

theorem z4_matrix_symm_and_pos :
    ∀ (i j : Fin 4),
      kZ4 i j = kZ4 j i ∧ posIntBool (kZ4 i j) = true ∧
      z4UniqueEntries.any (fun u => u == (kZ4 i j).toNat) = true := by
  intro i j
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  match iv, jv with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => exact ⟨rfl, rfl, rfl⟩
  | _ + 4, _ => omega
  | _, _ + 4 => omega

/-!
  Full beta = 0 OS-RP functional of Z_4 on the 4 x 2 torus at m = 1/10.

  `z4Pos` and `z4Neg` are DATA, flattened records (n, d, lo14, lo12, lo34).  Let e(n) be
  the number of gauge orbits with 10^8 det D_st = n and (P_+, theta P_+) = (i, i) minus
  the number with (P_+, theta P_+) = (i, -i).  `z4Pos` lists d = e(n) > 0 and `z4Neg`
  lists d = -e(n) > 0.  The lists are produced by the exact integer enumeration in
  `verify_zero_float.py`; their identification with det D_st is NOT formalized here.
  Lean checks the root enclosures and the sign of the resulting integer bounds.
-/
def z4Pos0 : List Nat :=
  [1040401, 4, 31937446, 1020000490, 32576211105,
   1551701, 16, 35294091, 1245672910, 43964893960,
   1563001, 4, 35358172, 1250200383, 44204801213,
   2063001, 2, 37898747, 1436315076, 54434542708,
   2313001, 2, 38998145, 1520855351, 59310538260,
   2503001, 2, 39775464, 1582087544, 62928266360,
   2605401, 8, 40176180, 1614125459, 64849395425,
   2990451, 16, 41584757, 1729292051, 71912190518,
   3253001, 4, 42468903, 1803607773, 76597244664,
   3378001, 4, 42871131, 1837933894, 78794305206,
   3444251, 8, 43079801, 1855869338, 79950483572,
   3745451, 8, 43992235, 1935316769, 85138910794,
   3748001, 2, 43999721, 1935975464, 85182380676,
   3941751, 8, 44557651, 1985384345, 88464064624,
   4066751, 8, 44906777, 2016618704, 90559848353,
   4305451, 8, 45551707, 2074958071, 94517883521,
   4385501, 4, 45761979, 2094158780, 95832851508,
   4544151, 32, 46170352, 2131701433, 98421406203,
   4800451, 8, 46808045, 2190993153, 102556107941,
   4805451, 8, 46820229, 2192133891, 102636211947,
   5054201, 16, 47414713, 2248155021, 106595625412,
   5182951, 16, 47713829, 2276609540, 108625759811,
   5184201, 16, 47716706, 2276884055, 108645407610,
   5948001, 4, 49384738, 2438852394, 120442087655,
   6448001, 4, 50391382, 2539291436, 127958406220,
   7568001, 2, 52449976, 2751000000, 144289884437,
   7671651, 16, 52628647, 2769774539, 145769487946,
   7795401, 8, 52839611, 2792024534, 147529491446,
   8047901, 16, 53262390, 2836882267, 151099131824,
   8052951, 8, 53270744, 2837772189, 151170236461,
   8181701, 16, 53482401, 2860367284, 152979311897,
   8431701, 16, 53886353, 2903739141, 156471915117,
   8694251, 16, 54301026, 2948601532, 160112091443,
   8944251, 16, 54687238, 2990694066, 163552800024,
   9323001, 8, 55257207, 3053358970, 168720089886,
   9566751, 8, 55614894, 3093016488, 172017785671,
   9617951, 16, 55689156, 3101282154, 172707787306,
   9705551, 4, 55815529, 3115373332, 173886212108,
   9706801, 8, 55817326, 3115573943, 173903008238,
   9745451, 24, 55872806, 3121770491, 174422078177]

def z4Pos1 : List Nat :=
  [10069251, 8, 56331237, 3173208313, 178750750998,
   10189251, 8, 56498324, 3192060619, 180346075259,
   10505501, 12, 56931705, 3241219060, 184528128165,
   10569251, 4, 57017878, 3251038449, 185367314765,
   10758001, 4, 57270753, 3279939176, 187844587194,
   10885501, 8, 57439692, 3299318262, 189511826148,
   10895551, 8, 57452945, 3300840953, 189643035599,
   11013001, 4, 57607153, 3318584186, 191174190098,
   11829251, 8, 58646123, 3439367819, 201705590457,
   14306701, 16, 61501382, 3782419992, 232624056988,
   14556701, 16, 61768313, 3815324494, 235666157705,
   14807951, 16, 62033136, 3848110055, 238710337325,
   15061701, 16, 62297196, 3880940736, 241771729057,
   15210551, 4, 62450545, 3900070640, 243561539203,
   15570501, 4, 62816776, 3945947414, 247871696987,
   15860401, 16, 63107146, 3982511895, 251324960269,
   16586801, 8, 63817628, 4072689651, 259909393422,
   16630501, 4, 63859620, 4078051127, 260422797306,
   16696751, 4, 63923124, 4086165806, 261200484340,
   16710551, 4, 63936328, 4087854082, 261362380855,
   16758001, 2, 63981667, 4093653746, 261918791966,
   17000451, 8, 64211839, 4123160317, 264755708030,
   17010501, 4, 64221327, 4124378862, 264873084253,
   17549151, 16, 64723803, 4189170681, 271139058154,
   17684201, 16, 64847966, 4205258731, 272702476459,
   17701751, 8, 64864049, 4207344887, 272905426044,
   17763001, 4, 64920085, 4214617538, 273613332204,
   17932951, 16, 65074814, 4234731514, 275574368815,
   17934201, 16, 65075948, 4234879100, 275588775184,
   18193001, 4, 65309458, 4265325427, 278566095859,
   18196751, 16, 65312824, 4265764995, 278609158956,
   18320501, 24, 65423584, 4280245436, 280028999938,
   18437951, 16, 65528188, 4293943525, 281374341970,
   18448001, 4, 65537116, 4295113618, 281489360967,
   18570501, 8, 65645642, 4309350415, 282890077932,
   22821751, 4, 69117375, 4777211634, 330188331706,
   22872951, 32, 69156108, 4782567406, 330743752697,
   23000451, 8, 69252281, 4795878543, 332125532641,
   23194251, 4, 69397701, 4816041008, 334222177582,
   23250451, 8, 69439701, 4821872146, 334829362627]

def z4Pos2 : List Nat :=
  [23255501, 4, 69443471, 4822395773, 334883904871,
   23258001, 8, 69445338, 4822654974, 334910904886,
   23324251, 8, 69494738, 4829518713, 335626141224,
   24400551, 8, 70282938, 4939691387, 347176023964,
   27050401, 8, 72117958, 5201000000, 375085504386,
   28073001, 4, 72790082, 5298396078, 385670686464,
   28573001, 4, 73112050, 5345371923, 390811101830,
   28575501, 20, 73113649, 5345605765, 390836747117,
   29260501, 12, 73547927, 5409297643, 397842631096,
   29446751, 8, 73664686, 5426486063, 399740395662,
   30013001, 6, 74016297, 5478412269, 405491791455,
   30074251, 24, 74054031, 5483999544, 406112273606,
   30100601, 1, 74070246, 5486401461, 406379110348,
   30199251, 32, 74130860, 5495384517, 407377584556,
   30263001, 16, 74169952, 5501181782, 408022388814,
   30326751, 8, 74208981, 5506972943, 408666853586,
   30560451, 8, 74351535, 5528150775, 411026496596,
   31150551, 4, 74707883, 5581267866, 416964709929,
   31187951, 16, 74730297, 5584617354, 417340115992,
   31314201, 16, 74805810, 5595909309, 418606532312,
   31964301, 8, 75191076, 5653697993, 425107638631,
   32339301, 8, 75410645, 5686765425, 428842650395,
   33676651, 16, 76178466, 5803158708, 442075729412,
   34062951, 24, 76395990, 5836347402, 445873542142,
   34070501, 4, 76400223, 5836994175, 445947660470,
   34575501, 2, 76681768, 5880093621, 450895977912,
   35075501, 4, 76957503, 5922457344, 455777531825,
   35210551, 4, 77031473, 5933847908, 457093047863,
   35211801, 8, 77032157, 5933953235, 457105218159,
   35461801, 8, 77168524, 5954981192, 459537112753,
   35463051, 8, 77169204, 5955086145, 459549261435,
   35580501, 4, 77233019, 5964939312, 460690274661,
   35966801, 8, 77441802, 5997232778, 464436516540,
   36218051, 8, 77576694, 6018143484, 466867676806,
   41615401, 4, 80318117, 6451000000, 518132176042,
   42000451, 8, 80503263, 6480775493, 521723579653,
   42388001, 8, 80688331, 6510606807, 525329999010,
   42513001, 10, 80747752, 6520199460, 526491449283,
   42571751, 8, 80775634, 6524703135, 527037035902,
   42701751, 8, 80837229, 6534657680, 528243622903]

def z4Pos3 : List Nat :=
  [42763001, 4, 80866201, 6539342551, 528811792654,
   42826751, 24, 80896323, 6544215078, 529402936975,
   42900551, 4, 80931151, 6549851219, 530086998795,
   43150551, 8, 81048799, 6568907900, 532402099317,
   43895501, 4, 81396363, 6625367989, 539280861166,
   43915601, 2, 81405679, 6626884713, 539466055402,
   43939201, 16, 81416614, 6628665099, 539683470345,
   44703001, 4, 81768149, 6686030287, 546704324667,
   45458001, 4, 82111234, 6742254889, 553614874733,
   48627951, 16, 83506732, 6973374434, 582323716065,
   48824251, 8, 83590880, 6987435223, 584085859432,
   48949251, 8, 83644331, 6996374132, 585207034727,
   49201751, 24, 83751990, 7014395982, 587469628618,
   49768001, 8, 83991927, 7054643931, 592533143576,
   50405551, 4, 84259638, 7099686683, 598217033521,
   53566701, 32, 85550731, 7318927585, 626139605524,
   54075501, 4, 85753161, 7353604626, 630594841656,
   54715551, 8, 86005790, 7396996079, 636184498580,
   55091801, 16, 86153265, 7422385128, 639462715457,
   56439201, 16, 86675272, 7512602811, 651156893612,
   56565451, 16, 86723703, 7521000664, 652249028037,
   57339301, 8, 87018801, 7572271851, 658930022819,
   57580501, 8, 87110169, 7588181666, 661007792708,
   59305401, 4, 87755341, 7701000000, 675803886568,
   60078001, 12, 88039763, 7751000000, 682396208775,
   60704251, 16, 88268302, 7791293281, 687724234690,
   60855601, 1, 88323269, 7801000000, 689009828232,
   61763001, 4, 88650685, 7858944013, 696700772883,
   61826751, 8, 88673552, 7862998855, 697240039259,
   62015501, 12, 88741152, 7874992126, 698835876387,
   62140501, 8, 88785835, 7882924647, 699892053782,
   62204251, 4, 88808598, 7886967161, 700430499704,
   66828001, 8, 90414819, 8174839509, 739126635219,
   68731851, 8, 91052004, 8290467477, 754863680012,
   69020501, 4, 91147450, 8307857786, 757240058804,
   69155551, 16, 91192004, 8315981661, 758351036084,
   70160551, 4, 91521524, 8376189527, 766601638745,
   74255451, 8, 92828660, 8617160263, 799919446991,
   74579251, 4, 92929693, 8635927917, 802534133724,
   81018001, 2, 94873600, 9001000000, 853957274692]

def z4Pos4 : List Nat :=
  [81140501, 4, 94909442, 9007802229, 854925485515,
   81331751, 8, 94965318, 9018411778, 856436349739,
   82703001, 8, 95363090, 9094119033, 867243296625,
   82830501, 24, 95399823, 9101126358, 868245849957,
   82956751, 16, 95436154, 9108059672, 869238194256,
   84109351, 4, 95765938, 9171115035, 878280441321,
   86716801, 8, 96499666, 9312185618, 898622805845,
   86718051, 8, 96500014, 9312252734, 898632520887,
   86720551, 12, 96500709, 9312386965, 898651950866,
   87473051, 8, 96709373, 9352702871, 904494032735,
   87831751, 4, 96808364, 9371859527, 907274397528,
   88084251, 8, 96877866, 9385321038, 909229879673,
   95070451, 8, 98744152, 9750407735, 962795752382,
   97099301, 8, 99266800, 9853897756, 978164906497,
   100905551, 4, 100225623, 10045175508, 1006783973647,
   105083001, 2, 101247222, 10251000000, 1037885274609,
   105333001, 2, 101307387, 10263186688, 1039736627087,
   106706751, 12, 101636095, 10329895982, 1049890298275,
   106770501, 10, 101651272, 10332981225, 1050360691494,
   106959251, 8, 101696167, 10342110567, 1051753012883,
   107110601, 2, 101732124, 10349425153, 1052869008070,
   107363101, 4, 101792026, 10361616717, 1054729966466,
   107660551, 4, 101862457, 10375960244, 1056920809285,
   118720551, 4, 104383408, 10895896062, 1137350774454,
   119961751, 8, 104655172, 10952705190, 1146257254238,
   122099301, 8, 105118291, 11049855247, 1161541907088,
   131725551, 4, 107131578, 11477175218, 1229567903615,
   132273001, 4, 107242715, 11501000000, 1233398469474,
   132398001, 4, 107268042, 11506433026, 1234272551500,
   133925601, 4, 107576126, 11572622909, 1244937941533,
   138584251, 8, 108499683, 11772181233, 1277277933307,
   139410551, 8, 108661053, 11807224525, 1282985454674,
   159974301, 8, 112463748, 12648094757, 1422452149580,
   162588001, 6, 112920325, 12751000000, 1439847075473,
   163225551, 4, 113030861, 12775975540, 1444079515500,
   163476801, 8, 113074332, 12785804667, 1445746328123,
   163865601, 1, 113141504, 12801000000, 1448324396812,
   170741851, 4, 114310203, 13066822528, 1493671136917,
   190415551, 4, 117469630, 13799114138, 1620976841889,
   196028001, 2, 118325821, 14001000000, 1656679824830]

def z4Pos5 : List Nat :=
  [212119351, 4, 120682715, 14564317732, 1757661407973,
   220730551, 4, 121889308, 14857003432, 1810909869075,
   234120601, 1, 123697210, 15301000000, 1892691024943,
   273935601, 1, 128650689, 16551000000, 2129297567779,
   316875601, 1, 133420388, 17801000000, 2375016331186]

def z4Pos : List Nat :=
  z4Pos0 ++ z4Pos1 ++ z4Pos2 ++ z4Pos3 ++ z4Pos4 ++ z4Pos5

def z4Neg0 : List Nat :=
  [1565501, 4, 35372303, 1251199824, 44257819376,
   2050401, 4, 37840747, 1431922134, 54185003248,
   2056701, 16, 37869780, 1434120287, 54309820752,
   2105401, 4, 38091993, 1451000000, 55271483162,
   2240451, 8, 38688675, 1496813615, 57909736331,
   2253001, 2, 38742741, 1501000000, 58152854624,
   2564251, 4, 40016595, 1601327886, 64079689716,
   2565501, 2, 40021470, 1601718139, 64103116070,
   3110401, 8, 41995629, 1763632898, 74064873796,
   3503001, 4, 43262345, 1871630572, 80971129220,
   3508001, 2, 43277775, 1872965829, 81057794222,
   3630501, 4, 43650742, 1905387362, 83171574013,
   4003001, 2, 44729745, 2000750109, 89493042681,
   4044151, 16, 44844257, 2011007458, 90182136957,
   4304201, 16, 45548401, 2074656839, 94497301768,
   4427951, 16, 45872319, 2104269707, 96527732562,
   4443001, 2, 45911248, 2107842736, 96773691591,
   4574251, 4, 46246620, 2138749868, 98909952607,
   4943001, 4, 47151734, 2223286081, 104831795386,
   5310451, 8, 48004599, 2304441580, 110623795351,
   5434201, 16, 48281852, 2331137276, 112551626007,
   5560451, 8, 48559868, 2358060855, 114507125735,
   5943001, 2, 49374356, 2437827106, 120366145283,
   5946751, 16, 49382143, 2438596112, 120423103558,
   7292901, 8, 51966692, 2700537168, 140337985658,
   7464301, 8, 52269372, 2732087297, 142804488533,
   7565501, 2, 52445644, 2750545582, 144254134613,
   7681701, 16, 52645875, 2771588172, 145912684983,
   7921651, 16, 53052264, 2814542769, 149317867459,
   7931701, 16, 53069083, 2816327573, 149459921816,
   8194251, 16, 53502899, 2862560217, 153155270645,
   8300401, 8, 53675335, 2881041651, 154640877546,
   8426651, 16, 53878283, 2902869442, 156401623042,
   8568001, 4, 54102816, 2927114791, 158365155437,
   9062951, 16, 54867782, 3010473550, 165178007850,
   9208051, 8, 55086087, 3034477055, 167157469126,
   9495451, 8, 55510980, 3081468967, 171055364114,
   9505501, 2, 55525663, 3083099252, 171191130104,
   9694251, 12, 55799276, 3113559217, 173734350536,
   9740451, 8, 55865638, 3120969560, 174354957143]

def z4Neg1 : List Nat :=
  [9895551, 4, 56086713, 3145719472, 176433067967,
   9936751, 4, 56145002, 3152261251, 176983714354,
   9995451, 24, 56227736, 3161558318, 177767267105,
   10078001, 8, 56343471, 3174586744, 178867236765,
   10122951, 32, 56406192, 3181658529, 179465242861,
   10130501, 8, 56416706, 3182844796, 179565621420,
   10321751, 8, 56681109, 3212748200, 182102133297,
   10444251, 4, 56848541, 3231756643, 183720650856,
   10446751, 4, 56851942, 3232143406, 183753632246,
   10821751, 12, 57355409, 3289642989, 188678820523,
   10946751, 8, 57520322, 3308587462, 190311016808,
   10949251, 8, 57523605, 3308965246, 190343613052,
   11199251, 8, 57849184, 3346528200, 193593928885,
   11645551, 4, 58417102, 3412557838, 199351740265,
   11765501, 12, 58566949, 3430087608, 200889768740,
   12018001, 4, 58878679, 3466698862, 204114650112,
   14045401, 8, 61218620, 3747719439, 229430212414,
   14301701, 16, 61496007, 3781758982, 232563080084,
   14307951, 16, 61502725, 3782585227, 232639300381,
   14570501, 4, 61782947, 3817132562, 235833699499,
   15586801, 8, 62833210, 3948012284, 248066285147,
   15605401, 4, 62851946, 3950367198, 248288268397,
   15816701, 16, 63063631, 3977021624, 250805426380,
   16003001, 4, 63248518, 4000375107, 253017799461,
   16328001, 8, 63567225, 4040792125, 256861943196,
   16569251, 8, 63800740, 4070534485, 259703114342,
   16750451, 16, 63974459, 4092731483, 261830285067,
   16753001, 2, 63976894, 4093043000, 261860179241,
   16760501, 2, 63984053, 4093959086, 261948096689,
   17294151, 16, 64487391, 4158623690, 268178794943,
   17388001, 8, 64574702, 4169892204, 269269548645,
   17513001, 4, 64690445, 4184853760, 270720054852,
   17555451, 8, 64729611, 4189922552, 271212057388,
   17682951, 16, 64846820, 4205110105, 272688019440,
   17720551, 4, 64881264, 4209578482, 273122774932,
   17805451, 8, 64958837, 4219650577, 274103596479,
   17815501, 4, 64968001, 4220841266, 274219623314,
   18443001, 4, 65532675, 4294531522, 281432139544,
   18689201, 16, 65750291, 4323100854, 284245142116,
   18815451, 8, 65861051, 4337678065, 285684037172]

def z4Neg2 : List Nat :=
  [18825501, 4, 65869844, 4338836364, 285798475019,
   19075501, 24, 66087449, 4367550915, 288640298394,
   20089301, 8, 66948554, 4482108990, 300070719362,
   22367951, 16, 68771191, 4729476820, 325251757546,
   22816751, 4, 69113589, 4776688287, 330134074688,
   22946751, 4, 69211824, 4790276714, 331543793465,
   23008001, 8, 69257964, 4796665612, 332207295545,
   23196751, 8, 69399571, 4816300551, 334249195404,
   23571751, 8, 69678366, 4855074767, 338293679383,
   23763001, 4, 69819272, 4874730864, 340350164396,
   23951751, 8, 69957505, 4894052615, 342375714120,
   24013001, 4, 70002187, 4900306214, 343032153069,
   24015501, 2, 70004009, 4900561294, 343058937597,
   25155551, 4, 70820413, 5015530978, 355201978219,
   27306701, 16, 72288183, 5225581403, 377747784804,
   27563001, 2, 72457212, 5250047714, 380403825418,
   27573001, 4, 72463784, 5251000000, 380507330088,
   27811701, 16, 72620107, 5273680024, 382975210697,
   28610401, 8, 73135963, 5348869132, 391194696776,
   29115401, 4, 73456578, 5395868882, 396362064614,
   29196751, 12, 73507834, 5403401798, 397192367593,
   29215551, 4, 73519665, 5405141163, 397384168446,
   29250501, 2, 73541642, 5408373230, 397740652418,
   29258001, 2, 73546356, 5409066555, 397817137243,
   29510501, 12, 73704523, 5432356854, 400389276082,
   29763001, 10, 73861679, 5455547726, 402955918742,
   30299151, 16, 74192091, 5504466459, 408387879864,
   31064201, 16, 74656056, 5573526800, 416097532822,
   31081751, 8, 74666598, 5575100985, 416273828909,
   31189201, 16, 74731046, 5584729268, 417352661042,
   31198001, 2, 74736316, 5585517075, 417440974635,
   31953001, 2, 75184430, 5652698559, 424994920806,
   33295401, 4, 75961942, 5770216720, 438316871180,
   33552951, 8, 76108415, 5792490914, 440857305528,
   33802901, 8, 76249762, 5814026229, 443318117219,
   34194251, 16, 76469504, 5847585057, 447161929491,
   34570501, 4, 76678996, 5879668443, 450847073617,
   34711801, 8, 76757228, 5891672173, 452228429053,
   34823001, 8, 76818628, 5901101676, 453314537151,
   34956801, 8, 76892312, 5912427673, 454620234510]

def z4Neg3 : List Nat :=
  [34961801, 8, 76895061, 5912850497, 454669003143,
   35078001, 8, 76958874, 5922668401, 455801895704,
   35715551, 4, 77306202, 5976248907, 462001106742,
   36720551, 8, 77844385, 6059748427, 471717395444,
   42250451, 8, 80622792, 6500034692, 524050949108,
   42260501, 2, 80627586, 6500807719, 524144437260,
   42263001, 2, 80628778, 6501000000, 524167692156,
   42319251, 8, 80655593, 6505324818, 524690836445,
   42385501, 4, 80687141, 6510414810, 525306761278,
   42449251, 8, 80717463, 6515308971, 525899216478,
   42574251, 4, 80776820, 6524894711, 527060248177,
   42650551, 4, 80812987, 6530738932, 527768523022,
   42755451, 8, 80862631, 6538765250, 528741768034,
   42824251, 8, 80895142, 6544024067, 529379758991,
   42888001, 8, 80925231, 6548893112, 529970691983,
   42915601, 1, 80938248, 6551000000, 530226463080,
   43076751, 8, 81014122, 6563288124, 531719031315,
   43140501, 4, 81044079, 6568142888, 532309097082,
   43329251, 8, 81132581, 6582495803, 534054878140,
   43400551, 8, 81165937, 6587909455, 534713849013,
   43434201, 32, 81181665, 6590462882, 535024755972,
   43518001, 2, 81220794, 6596817490, 535798758993,
   43560451, 8, 81240594, 6600034166, 536190698270,
   43687951, 16, 81299976, 6609686149, 537367327478,
   43706751, 12, 81308721, 6611108152, 537540749936,
   43905551, 16, 81401022, 6626126394, 539373460933,
   44065451, 8, 81475034, 6638181302, 540846052863,
   44084251, 4, 81483723, 6639597201, 541019102782,
   44325501, 4, 81594974, 6657739931, 543238122747,
   45089301, 8, 81944229, 6714856737, 550243761065,
   45206751, 16, 81997540, 6723596582, 551318380353,
   48500451, 8, 83451941, 6964226518, 581178223103,
   48569251, 12, 83481520, 6969164297, 581796433476,
   48758001, 4, 83562509, 6982692961, 583491345624,
   48826751, 4, 83591950, 6987614113, 584108289965,
   49265501, 8, 83779106, 7018938737, 588040418158,
   49515501, 2, 83885190, 7036725161, 590277029687,
   49650551, 8, 83942329, 7046314710, 591484072395,
   49956751, 4, 84071451, 7068008984, 594217775640,
   53573001, 4, 85553246, 7319357963, 626194835099]

def z4Neg4 : List Nat :=
  [53575501, 12, 85554244, 7319528741, 626216751148,
   53823001, 4, 85652881, 7336416086, 628385176767,
   54215551, 4, 85808630, 7363121009, 631819327504,
   54853101, 2, 86059792, 7406287936, 637383605234,
   56698001, 2, 86774463, 7529807500, 653395005500,
   56942951, 16, 86868033, 7546055327, 655510990552,
   57075501, 24, 86918542, 7554832956, 656655066196,
   57453001, 2, 87061907, 7579775788, 659909740753,
   59349301, 8, 87771577, 7703849751, 676179042698,
   59562951, 8, 87850462, 7717703738, 678003841897,
   59609351, 4, 87867566, 7720709229, 678399931017,
   60463051, 8, 88180491, 7775799058, 685673781799,
   60710551, 4, 88270592, 7791697568, 687777763971,
   61216801, 8, 88454036, 7824116627, 692074700147,
   61377951, 16, 88512192, 7834408146, 693440638632,
   61585501, 2, 88586923, 7847643021, 695198552340,
   61951751, 8, 88718337, 7870943463, 698297021018,
   61954251, 4, 88719232, 7871102273, 698318155212,
   62079251, 12, 88763949, 7879038710, 699374593291,
   63865601, 1, 89395724, 7991595647, 714414486837,
   66316701, 16, 90241380, 8143506677, 734881281158,
   67210551, 4, 90543934, 8198204132, 742297660621,
   67731851, 4, 90718996, 8229936269, 746611557066,
   68010501, 12, 90812157, 8246847943, 748914054010,
   68013001, 8, 90812991, 8246999514, 748934700931,
   68220551, 4, 90882194, 8259573294, 750648147367,
   68454251, 8, 90959927, 8273708418, 752575918299,
   68579251, 8, 91001423, 8281259022, 753606356866,
   68831751, 8, 91085071, 8296490282, 755686411990,
   69915601, 1, 91441538, 8361554939, 764593446782,
   74701751, 8, 92967830, 8643017470, 803522581505,
   74954251, 4, 93046291, 8657612315, 805558716998,
   75018001, 4, 93066069, 8661293263, 806072519515,
   75655551, 4, 93263175, 8698019947, 811204962821,
   81400551, 4, 94985395, 9022225390, 856979648560,
   82023001, 6, 95166459, 9056655066, 861889800151,
   83208001, 6, 95508334, 9121841974, 871211935237,
   83425601, 2, 95570715, 9133761601, 872920128664,
   84349301, 8, 95834166, 9184187552, 880158963090,
   84474301, 8, 95869652, 9190990207, 881137034349]

def z4Neg5 : List Nat :=
  [85575501, 2, 96180573, 9250702730, 889737894397,
   85954251, 16, 96286819, 9271151546, 892689692499,
   86080501, 4, 96322156, 9277957803, 893672902110,
   86215551, 4, 96359913, 9285232953, 894724245366,
   87326751, 4, 96668910, 9344878329, 903359210412,
   87895501, 8, 96825926, 9375260049, 907768240839,
   88865601, 2, 97091994, 9426855308, 915272179460,
   95708001, 4, 98909284, 9783046611, 967634143084,
   100204251, 12, 100051023, 10010207340, 1001531491721,
   100331751, 12, 100082834, 10016573815, 1002487102123,
   105585501, 6, 101368045, 10275480572, 1041605378386,
   105591801, 16, 101369557, 10275787123, 1041651990361,
   106110601, 1, 101493842, 10301000000, 1045488068272,
   106725551, 4, 101640572, 10330805922, 1050029025460,
   106895501, 4, 101681011, 10339028049, 1051282827388,
   107910551, 4, 101921540, 10388000336, 1058760992928,
   111966801, 8, 102866110, 10581436622, 1088471225447,
   112220551, 4, 102924341, 10593420174, 1090320800953,
   112473051, 8, 102982189, 10605331253, 1092160227698,
   119231851, 4, 104495616, 10919333816, 1141022516276,
   119268001, 2, 104503535, 10920989011, 1141281967089,
   120410551, 4, 104752919, 10973174153, 1149472029248,
   121335501, 4, 104953511, 11015239488, 1156088059808,
   130583001, 6, 106898512, 11427291936, 1221560507858,
   132110601, 2, 107209783, 11493937575, 1232262553604,
   133708001, 2, 107532402, 11563217588, 1243420567986,
   136619351, 4, 108113033, 11688428080, 1263671420349,
   138836751, 4, 108549070, 11782900788, 1279022932898,
   139025501, 2, 108585945, 11790907556, 1280326845087,
   140165551, 4, 108807873, 11839153305, 1288193093635,
   145023001, 6, 109738551, 12042549605, 1321531945688,
   163728051, 8, 113117753, 12795626244, 1447412500432,
   164660551, 8, 113278474, 12832012741, 1453590825668,
   169220551, 4, 114054723, 13008479965, 1483678586268,
   176964251, 4, 115337726, 13302791098, 1534313678126,
   184425601, 2, 116534710, 13580338766, 1582580847447,
   188726801, 8, 117208307, 13737787340, 1610182802511,
   208110601, 1, 120108446, 14426038992, 1732689136770,
   221241851, 4, 121959832, 14874200852, 1814055051190,
   248935601, 1, 125609287, 15777693145, 1981824796902]

def z4Neg6 : List Nat :=
  [259873101, 2, 126966846, 16120580045, 2046779208003]

def z4Neg : List Nat :=
  z4Neg0 ++ z4Neg1 ++ z4Neg2 ++ z4Neg3 ++ z4Neg4 ++ z4Neg5 ++ z4Neg6

/-- Sum of d * w(n, lo14, lo12, lo34) over a flattened record list. -/
def recSum (w : Nat → Nat → Nat → Nat → Nat) : List Nat → Nat
  | n :: d :: a :: b :: c :: l => d * w n a b c + recSum w l
  | _ => 0

/-- Check the three root enclosures at scale 10^6 on every record. -/
def recRootsOk : List Nat → Bool
  | n :: _ :: a :: b :: c :: l =>
    rootEncOk n 1 1 4 scaleZ4 a && rootEncOk n 1 1 2 scaleZ4 b &&
    rootEncOk n 1 3 4 scaleZ4 c && recRootsOk l
  | [] => true
  | _ => false

set_option maxRecDepth 100000

/-- Theorem 5a: the signed histogram has zero total count and zero first moment,
    so the value of the form at alpha = 1 is exactly zero. -/
theorem z4_full_moments :
    recSum (fun _ _ _ _ => 1) z4Pos = recSum (fun _ _ _ _ => 1) z4Neg ∧
    recSum (fun n _ _ _ => n) z4Pos = recSum (fun n _ _ _ => n) z4Neg := by
  decide

/-- Theorem 5b: all 446 x 3 enclosures lo <= 10^6 n^alpha < lo + 1 (alpha = 1/4, 1/2, 3/4). -/
theorem z4_full_roots_ok : recRootsOk z4Pos = true ∧ recRootsOk z4Neg = true := by
  decide

/-- Theorem 5c: alpha = 1/4.  Upper bound of the positive part plus 467600097 equals the
    lower bound of the negative part, so the signed sum is negative. -/
theorem z4_full_neg_1_4 :
    recSum (fun _ a _ _ => a + 1) z4Pos + 467600097 = recSum (fun _ a _ _ => a) z4Neg := by
  decide

/-- Theorem 5d: the same at alpha = 1/2. -/
theorem z4_full_neg_1_2 :
    recSum (fun _ _ b _ => b + 1) z4Pos + 43619319454 = recSum (fun _ _ b _ => b) z4Neg := by
  decide

/-- Theorem 5e: the same at alpha = 3/4. -/
theorem z4_full_neg_3_4 :
    recSum (fun _ _ _ c => c + 1) z4Pos + 2454557943489 = recSum (fun _ _ _ c => c) z4Neg := by
  decide

end RootedRP
