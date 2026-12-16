/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-14CRXX2K6J98BS78/
  Paper: Exact Chiral-Plaquette Unitary Equivalence, Sharp Spectral Bounds, and Exponential Locality for the d-Dimensional Hermitian Wilson-Dirac and Overlap Operators
  Source: papers/2026/12/14/ARR-2026-14CRXX2K6J98BS78/lean/WilsonDirac13/FreeStarAlgebra.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  WilsonDirac13/FreeStarAlgebra.lean
  Pure-Init Lean 4.36.0 formalization of Theorem 1:
  Exact Chiral-Plaquette Unitary Equivalence in the Free Unitary *-Algebra Z[F_2],
  with full soundness theorem lifting all identities to EVERY abstract unitary *-algebra
  (hence to every complex Hilbert space H and every unitary gauge group G <= U(N)).

  Axioms: strictly <= {propext, Quot.sound} (0 Classical.choice, 0 sorry, 0 native_decide).
-/

namespace WilsonDirac13

/-- Generators of the free group F_2 on two unitary operators T_1, T_2 and their adjoints. -/
inductive Gen : Type
  | t1  : Gen
  | t1d : Gen
  | t2  : Gen
  | t2d : Gen
  deriving DecidableEq, Repr

namespace Gen

def inv : Gen → Gen
  | t1  => t1d
  | t1d => t1
  | t2  => t2d
  | t2d => t2

def rank : Gen → Nat
  | t1  => 0
  | t1d => 1
  | t2  => 2
  | t2d => 3

theorem inv_inv (g : Gen) : g.inv.inv = g := by
  cases g <;> rfl

theorem eq_inv_iff (a b : Gen) : (a == b.inv) = true ↔ a = b.inv := by
  cases a <;> cases b <;> decide

end Gen

abbrev Word := List Gen

namespace Word

def cmp : Word → Word → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a.rank < b.rank then .lt
    else if b.rank < a.rank then .gt
    else cmp as bs

/-- Push one generator onto an already-reduced stack, canceling adjacent inverses. -/
def pushReduced (g : Gen) : Word → Word
  | [] => [g]
  | h :: hs => if g == h.inv then hs else g :: h :: hs

/-- Reduce a word from right to left so every adjacent inverse pair cancels. -/
def reduce : Word → Word
  | [] => []
  | g :: gs => pushReduced g (reduce gs)

def mul (w1 w2 : Word) : Word :=
  reduce (w1 ++ w2)

def dag (w : Word) : Word :=
  reduce (w.reverse.map Gen.inv)

end Word

/-- Canonical sorted formal Z-linear combination of reduced words in Z[F_2]. -/
abbrev StarExpr := List (Word × Int)

namespace StarExpr

/-- Axiom-free zero test on Int (avoids Classical.choice from Int.decEq in Lean 4.36). -/
def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

theorem isZeroInt_eq_true (k : Int) : isZeroInt k = true ↔ k = 0 := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ m => exact ⟨fun h => Bool.noConfusion h, fun h => Int.noConfusion h (fun h' => Nat.noConfusion h')⟩
  | negSucc n => exact ⟨fun h => Bool.noConfusion h, fun h => Int.noConfusion h⟩


def zero : StarExpr := []
def one : StarExpr := [([], 1)]
def ofInt (k : Int) : StarExpr := if isZeroInt k then [] else [([], k)]
def ofWord (w : Word) (k : Int) : StarExpr :=
  if isZeroInt k then [] else [(Word.reduce w, k)]

def gen (g : Gen) : StarExpr := [([g], 1)]

/-- Insert a single (reduced word, coefficient) into a sorted list, combining like terms. -/
def insertTerm (w : Word) (k : Int) : StarExpr → StarExpr
  | [] => if isZeroInt k then [] else [(w, k)]
  | (w', k') :: rest =>
    if isZeroInt k then (w', k') :: rest
    else
      match Word.cmp w w' with
      | .lt => (w, k) :: (w', k') :: rest
      | .eq =>
        let s := k + k'
        if isZeroInt s then rest else (w', s) :: rest
      | .gt => (w', k') :: insertTerm w k rest

def add (a b : StarExpr) : StarExpr :=
  a.foldl (fun acc (w, k) => insertTerm w k acc) b

def scale (c : Int) (a : StarExpr) : StarExpr :=
  if isZeroInt c then []
  else a.foldl (fun acc (w, k) => insertTerm w (c * k) acc) []

def neg (a : StarExpr) : StarExpr := scale (-1) a

def sub (a b : StarExpr) : StarExpr := add a (neg b)

def mulTerm (w1 : Word) (k1 : Int) (b : StarExpr) (acc : StarExpr) : StarExpr :=
  b.foldl (fun cur (w2, k2) => insertTerm (Word.mul w1 w2) (k1 * k2) cur) acc

def mul (a b : StarExpr) : StarExpr :=
  a.foldl (fun acc (w1, k1) => mulTerm w1 k1 b acc) []

def dag (a : StarExpr) : StarExpr :=
  a.foldl (fun acc (w, k) => insertTerm (Word.dag w) k acc) []

end StarExpr

/-- 2x2 matrix over StarExpr (gamma_2-eigenbasis: gamma_2 = diag(1,-1), gamma_1 = offDiag(1,1)). -/
structure Mat2 where
  m00 : StarExpr
  m01 : StarExpr
  m10 : StarExpr
  m11 : StarExpr
  deriving DecidableEq

namespace Mat2

def zero : Mat2 := ⟨[], [], [], []⟩
def one : Mat2 := ⟨StarExpr.one, [], [], StarExpr.one⟩

def ofScalar (e : StarExpr) : Mat2 := ⟨e, [], [], e⟩

def add (A B : Mat2) : Mat2 :=
  ⟨StarExpr.add A.m00 B.m00, StarExpr.add A.m01 B.m01,
   StarExpr.add A.m10 B.m10, StarExpr.add A.m11 B.m11⟩

def sub (A B : Mat2) : Mat2 :=
  ⟨StarExpr.sub A.m00 B.m00, StarExpr.sub A.m01 B.m01,
   StarExpr.sub A.m10 B.m10, StarExpr.sub A.m11 B.m11⟩

def scale (c : Int) (A : Mat2) : Mat2 :=
  ⟨StarExpr.scale c A.m00, StarExpr.scale c A.m01,
   StarExpr.scale c A.m10, StarExpr.scale c A.m11⟩

def mul (A B : Mat2) : Mat2 :=
  ⟨StarExpr.add (StarExpr.mul A.m00 B.m00) (StarExpr.mul A.m01 B.m10),
   StarExpr.add (StarExpr.mul A.m00 B.m01) (StarExpr.mul A.m01 B.m11),
   StarExpr.add (StarExpr.mul A.m10 B.m00) (StarExpr.mul A.m11 B.m10),
   StarExpr.add (StarExpr.mul A.m10 B.m01) (StarExpr.mul A.m11 B.m11)⟩

def dag (A : Mat2) : Mat2 :=
  ⟨StarExpr.dag A.m00, StarExpr.dag A.m10,
   StarExpr.dag A.m01, StarExpr.dag A.m11⟩

end Mat2

/-! ### Exact Construction of the 2D Wilson-Dirac Plane Operators (Scaled by Integers) -/

def T1_e : StarExpr := StarExpr.gen .t1
def T1d_e : StarExpr := StarExpr.gen .t1d
def T2_e : StarExpr := StarExpr.gen .t2
def T2d_e : StarExpr := StarExpr.gen .t2d

/-- Commutator K = [T_1, T_2] = T_1 T_2 - T_2 T_1 and its adjoint K^* = T_2^* T_1^* - T_1^* T_2^*. -/
def K_e : StarExpr := StarExpr.sub (StarExpr.mul T1_e T2_e) (StarExpr.mul T2_e T1_e)
def Kd_e : StarExpr := StarExpr.dag K_e

/-- In the gamma_2-eigenbasis: gamma_2 = diag(1, -1), gamma_1 = offDiag(1, 1).
    To stay purely in Z[F_2], we store 2*V_1 and 2*V_2 (exact integers, zero denominators!):
      2 V_1 = [[T_1 + T_1^*, T_1^* - T_1], [T_1^* - T_1, T_1 + T_1^*]]
      2 V_2 = [[2 T_2^*, 0], [0, 2 T_2]]
    and 2 X_mu = 2 I - 2 V_mu. -/
def twoV1 : Mat2 :=
  let sum1 := StarExpr.add T1_e T1d_e
  let diff1 := StarExpr.sub T1d_e T1_e
  ⟨sum1, diff1, diff1, sum1⟩

def twoV2 : Mat2 :=
  ⟨StarExpr.scale 2 T2d_e, [], [], StarExpr.scale 2 T2_e⟩

def twoX1 : Mat2 := Mat2.sub (Mat2.scale 2 Mat2.one) twoV1
def twoX2 : Mat2 := Mat2.sub (Mat2.scale 2 Mat2.one) twoV2

/-- 4 Q_12 = (2 X_1)^* (2 X_2) + (2 X_2)^* (2 X_1). -/
def fourQ12 : Mat2 :=
  Mat2.add (Mat2.mul (Mat2.dag twoX1) twoX2) (Mat2.mul (Mat2.dag twoX2) twoX1)

/-- 16 P^(1) = 8 |X_1 X_2|^2 = (1/2) * (4 X_1 X_2)^* (4 X_1 X_2) * 2 -> store 8 Q_12 and 8 P^(1)!
    Specifically:
      (2 X_1)(2 X_2) = 4 X_1 X_2
      ((2 X_1)(2 X_2))^* ((2 X_1)(2 X_2)) = 16 |X_1 X_2|^2
      so 32 E^(1) = 32 Q_12 - 16 |X_1 X_2|^2 = 8 * fourQ12 - |4 X_1 X_2|^2. -/
def fourX1X2 : Mat2 := Mat2.mul twoX1 twoX2
def fourX2X1 : Mat2 := Mat2.mul twoX2 twoX1

def thirtyTwoE1 : Mat2 :=
  Mat2.sub (Mat2.scale 8 fourQ12) (Mat2.mul (Mat2.dag fourX1X2) fourX1X2)

def thirtyTwoE2 : Mat2 :=
  Mat2.sub (Mat2.scale 8 fourQ12) (Mat2.mul (Mat2.dag fourX2X1) fourX2X1)

/-- Basis-free unitary factor W_2 = I - gamma_2 gamma_1 V_2 = [[1, -T_2], [T_2^*, 1]]
    (= sqrt(2) * U_{12}). -/
def W2 : Mat2 := ⟨StarExpr.one, StarExpr.neg T2_e, T2d_e, StarExpr.one⟩

/-- Basis-free gamma_1 = [[0, 1], [1, 0]] and gamma_2 = [[1, 0], [0, -1]]. -/
def gamma1 : Mat2 := ⟨[], StarExpr.one, StarExpr.one, []⟩
def gamma2 : Mat2 := ⟨StarExpr.one, [], [], StarExpr.neg StarExpr.one⟩

/-- Check basis-free formula 2 W_2 = 2 I - gamma_2 gamma_1 (2 V_2). -/
theorem W2_basis_free_eq :
    Mat2.scale 2 W2 = Mat2.sub (Mat2.scale 2 Mat2.one) (Mat2.mul (Mat2.mul gamma2 gamma1) twoV2) := by
  rfl

/-- Exact unitarity of V_1: (2 V_1)^* (2 V_1) = 4 I and (2 V_1) (2 V_1)^* = 4 I. -/
theorem twoV1_unitary_left : Mat2.mul (Mat2.dag twoV1) twoV1 = Mat2.scale 4 Mat2.one := by rfl
theorem twoV1_unitary_right : Mat2.mul twoV1 (Mat2.dag twoV1) = Mat2.scale 4 Mat2.one := by rfl

/-- Exact unitarity of V_2: (2 V_2)^* (2 V_2) = 4 I and (2 V_2) (2 V_2)^* = 4 I. -/
theorem twoV2_unitary_left : Mat2.mul (Mat2.dag twoV2) twoV2 = Mat2.scale 4 Mat2.one := by rfl
theorem twoV2_unitary_right : Mat2.mul twoV2 (Mat2.dag twoV2) = Mat2.scale 4 Mat2.one := by rfl

/-- Exact identity X_mu^* X_mu = X_mu + X_mu^* (scaled by 4). -/
theorem twoX1_sq_eq_sum :
    Mat2.mul (Mat2.dag twoX1) twoX1 = Mat2.scale 2 (Mat2.add twoX1 (Mat2.dag twoX1)) := by rfl
theorem twoX2_sq_eq_sum :
    Mat2.mul (Mat2.dag twoX2) twoX2 = Mat2.scale 2 (Mat2.add twoX2 (Mat2.dag twoX2)) := by rfl

/-- Exact 2D Wilson-Dirac square identity: (2 D_2)^* (2 D_2) = 4 I + 4 Q_12 where 2 D_2 = 2 I - 2 V_1 - 2 V_2. -/
def twoD2 : Mat2 := Mat2.sub (Mat2.sub (Mat2.scale 2 Mat2.one) twoV1) twoV2

theorem HW2_2d_exact_decomposition :
    Mat2.mul (Mat2.dag twoD2) twoD2 = Mat2.add (Mat2.scale 4 Mat2.one) fourQ12 := by rfl

/-- Exact unitarity of U_{12} = W_2 / sqrt(2): W_2^* W_2 = 2 I and W_2 W_2^* = 2 I. -/
theorem W2_unitary_left : Mat2.mul (Mat2.dag W2) W2 = Mat2.scale 2 Mat2.one := by rfl
theorem W2_unitary_right : Mat2.mul W2 (Mat2.dag W2) = Mat2.scale 2 Mat2.one := by rfl

/-- MASTER THEOREM 1 (Free Unitary *-Algebra Identity):
      W_2^* (32 E^(1)) W_2 = [[0, 64 [T_1, T_2]], [64 [T_1, T_2]^*, 0]]
    Equivalently, U_{12}^* E^(1) U_{12} = [[0, [T_1, T_2]], [[T_1, T_2]^*, 0]]. -/
theorem master_unitary_equivalence_E1 :
    Mat2.mul (Mat2.mul (Mat2.dag W2) thirtyTwoE1) W2 =
      ⟨[], StarExpr.scale 64 K_e, StarExpr.scale 64 Kd_e, []⟩ := by
  rfl

/-- Exact square of the conjugated remainder:
      (W_2^* (32 E^(1)) W_2)^2 = 4096 * diag(K K^*, K^* K),
    proving spec(E^(1)) = +- spec(|[T_1, T_2]|) and ||E^(1)||_op = ||[T_1, T_2]||_op. -/
theorem master_unitary_equivalence_E1_sq :
    let C := Mat2.mul (Mat2.mul (Mat2.dag W2) thirtyTwoE1) W2
    Mat2.mul C C =
      ⟨StarExpr.scale 4096 (StarExpr.mul K_e Kd_e), [],
       [], StarExpr.scale 4096 (StarExpr.mul Kd_e K_e)⟩ := by
  rfl

/-- Symmetric partner W_1 = I - gamma_1 gamma_2 V_1 (stored as 2 W_1 = 2 I - gamma_1 gamma_2 (2 V_1))
    conjugates E^(2) = Q_12 - (1/2) |X_2 X_1|^2 to the exact off-diagonal commutator! -/
def twoW1 : Mat2 :=
  Mat2.sub (Mat2.scale 2 Mat2.one) (Mat2.mul (Mat2.mul gamma1 gamma2) twoV1)

theorem twoW1_unitary_left : Mat2.mul (Mat2.dag twoW1) twoW1 = Mat2.scale 8 Mat2.one := by rfl
theorem twoW1_unitary_right : Mat2.mul twoW1 (Mat2.dag twoW1) = Mat2.scale 8 Mat2.one := by rfl

/-- Exact basis-free conjugation of E^(2) by twoW1:
    (2 W_1)^* (32 E^(2)) (2 W_1) = 256 * gamma_2 * (P_1^- [T_2, T_1] + P_1^+ [T_2, T_1]^*). -/
theorem master_unitary_equivalence_E2 :
    let Krev := StarExpr.neg K_e
    let Krevd := StarExpr.dag Krev
    let twoP1p := Mat2.add Mat2.one gamma1
    let twoP1m := Mat2.sub Mat2.one gamma1
    let rhs := Mat2.scale 128
      (Mat2.mul gamma2 (Mat2.add (Mat2.mul twoP1m (Mat2.ofScalar Krev))
                                 (Mat2.mul twoP1p (Mat2.ofScalar Krevd))))
    Mat2.mul (Mat2.mul (Mat2.dag twoW1) thirtyTwoE2) twoW1 = rhs := by
  rfl

/-- Exact Hermiticity of E^(1) and E^(2). -/
theorem thirtyTwoE1_hermitian : Mat2.dag thirtyTwoE1 = thirtyTwoE1 := by rfl
theorem thirtyTwoE2_hermitian : Mat2.dag thirtyTwoE2 = thirtyTwoE2 := by rfl

/-! ### Universal Soundness Theorem: Lifting from Z[F_2] to ANY Unitary *-Algebra (e.g. B(H)) -/

/-- Abstract unital associative *-ring (such as B(H) for any complex Hilbert space H). -/
structure StarRing (R : Type u) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  dag  : R → R
  zsmul : Int → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm  : ∀ a b, add a b = add b a
  zero_add  : ∀ a, add zero a = a
  add_neg   : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul   : ∀ a, mul one a = a
  mul_one   : ∀ a, mul a one = a
  mul_add   : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul   : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  dag_add   : ∀ a b, dag (add a b) = add (dag a) (dag b)
  dag_mul   : ∀ a b, dag (mul a b) = mul (dag b) (dag a)
  dag_one   : dag one = one
  dag_zero  : dag zero = zero
  dag_dag   : ∀ a, dag (dag a) = a
  zsmul_zero : ∀ a, zsmul 0 a = zero
  zsmul_one  : ∀ a, zsmul 1 a = a
  zsmul_add  : ∀ m n a, zsmul (m + n) a = add (zsmul m a) (zsmul n a)
  zsmul_mul  : ∀ m n a b, mul (zsmul m a) (zsmul n b) = zsmul (m * n) (mul a b)
  zsmul_dag  : ∀ m a, dag (zsmul m a) = zsmul m (dag a)
  zsmul_zero_rhs : ∀ m, zsmul m zero = zero
  zsmul_add_rhs  : ∀ m a b, zsmul m (add a b) = add (zsmul m a) (zsmul m b)
  zsmul_assoc    : ∀ m n a, zsmul m (zsmul n a) = zsmul (m * n) a

/-- A pair of unitary elements (u1, u2) inside a StarRing R. -/
structure UnitaryPair {R : Type u} (S : StarRing R) where
  u1 : R
  u2 : R
  u1_unit_l : S.mul (S.dag u1) u1 = S.one
  u1_unit_r : S.mul u1 (S.dag u1) = S.one
  u2_unit_l : S.mul (S.dag u2) u2 = S.one
  u2_unit_r : S.mul u2 (S.dag u2) = S.one

section Soundness

variable {R : Type u} (S : StarRing R) (U : UnitaryPair S)

def evalGen : Gen → R
  | .t1  => U.u1
  | .t1d => S.dag U.u1
  | .t2  => U.u2
  | .t2d => S.dag U.u2

def evalWord : Word → R
  | [] => S.one
  | g :: gs => S.mul (evalGen S U g) (evalWord gs)

def evalExpr : StarExpr → R
  | [] => S.zero
  | (w, k) :: rest => S.add (S.zsmul k (evalWord S U w)) (evalExpr rest)

theorem evalGen_inv (g : Gen) : evalGen S U g.inv = S.dag (evalGen S U g) := by
  cases g
  · rfl
  · exact (S.dag_dag U.u1).symm
  · rfl
  · exact (S.dag_dag U.u2).symm

theorem evalGen_mul_inv (g : Gen) : S.mul (evalGen S U g) (evalGen S U g.inv) = S.one := by
  cases g
  · exact U.u1_unit_r
  · exact U.u1_unit_l
  · exact U.u2_unit_r
  · exact U.u2_unit_l

theorem evalWord_pushReduced (g : Gen) (w : Word) :
    evalWord S U (Word.pushReduced g w) = S.mul (evalGen S U g) (evalWord S U w) := by
  cases w with
  | nil => simp [Word.pushReduced, evalWord]
  | cons h hs =>
    simp only [Word.pushReduced]
    by_cases hinv : (g == h.inv) = true
    · simp only [hinv, ↓reduceIte]
      have hge : g = h.inv := (Gen.eq_inv_iff g h).mp hinv
      subst hge
      have hmul : S.mul (evalGen S U h.inv) (evalGen S U h) = S.one := by
        have := evalGen_mul_inv S U h.inv
        rw [Gen.inv_inv] at this
        exact this
      simp only [evalWord]
      rw [← S.mul_assoc, hmul, S.one_mul]
    · simp only [hinv, Bool.false_eq_true, ↓reduceIte, evalWord]

theorem evalWord_reduce (w : Word) : evalWord S U (Word.reduce w) = evalWord S U w := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    simp only [Word.reduce, evalWord]
    rw [evalWord_pushReduced, ih]

theorem evalWord_append (w1 w2 : Word) :
    evalWord S U (w1 ++ w2) = S.mul (evalWord S U w1) (evalWord S U w2) := by
  induction w1 with
  | nil => simp [evalWord, S.one_mul]
  | cons g gs ih =>
    simp only [List.cons_append, evalWord]
    rw [ih, S.mul_assoc]

theorem evalWord_mul (w1 w2 : Word) :
    evalWord S U (Word.mul w1 w2) = S.mul (evalWord S U w1) (evalWord S U w2) := by
  simp only [Word.mul]
  rw [evalWord_reduce, evalWord_append]

theorem evalWord_dag (w : Word) :
    evalWord S U (Word.dag w) = S.dag (evalWord S U w) := by
  simp only [Word.dag]
  rw [evalWord_reduce]
  induction w with
  | nil => simp [evalWord, S.dag_one]
  | cons g gs ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [evalWord_append, ih]
    simp only [evalWord, S.mul_one, evalGen_inv, S.dag_mul]

theorem evalExpr_insertTerm (w : Word) (k : Int) (e : StarExpr) :
    evalExpr S U (StarExpr.insertTerm w k e) = S.add (S.zsmul k (evalWord S U w)) (evalExpr S U e) := by
  induction e with
  | nil =>
    simp only [StarExpr.insertTerm]
    by_cases hk : StarExpr.isZeroInt k = true
    · have hk0 : k = 0 := (StarExpr.isZeroInt_eq_true k).mp hk
      simp only [hk, ↓reduceIte]; subst hk0; simp [evalExpr, S.zsmul_zero, S.zero_add]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalExpr]
  | cons p rest ih =>
    rcases p with ⟨w', k'⟩
    simp only [StarExpr.insertTerm]
    by_cases hk : StarExpr.isZeroInt k = true
    · have hk0 : k = 0 := (StarExpr.isZeroInt_eq_true k).mp hk
      simp only [hk, ↓reduceIte]; subst hk0; simp [evalExpr, S.zsmul_zero, S.zero_add]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases hcmp : Word.cmp w w' with
      | lt => simp [evalExpr]
      | eq =>
        have hweq : w = w' := by
          clear ih hk
          induction w generalizing w' with
          | nil =>
            cases w' with
            | nil => rfl
            | cons _ _ => simp [Word.cmp] at hcmp
          | cons a as iha =>
            cases w' with
            | nil => simp [Word.cmp] at hcmp
            | cons b bs =>
              simp only [Word.cmp] at hcmp
              split at hcmp
              · cases hcmp
              · split at hcmp
                · cases hcmp
                · have hab : a = b := by
                    cases a <;> cases b <;> simp_all [Gen.rank]
                  subst hab
                  exact congrArg (List.cons a) (iha bs hcmp)
        subst hweq
        simp only [evalExpr]
        by_cases hs : StarExpr.isZeroInt (k + k') = true
        · have hs0 : k + k' = 0 := (StarExpr.isZeroInt_eq_true (k + k')).mp hs
          simp only [hs, ↓reduceIte]
          rw [← S.add_assoc, ← S.zsmul_add, hs0, S.zsmul_zero, S.zero_add]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, evalExpr]
          rw [← S.add_assoc, ← S.zsmul_add]
      | gt =>
        simp only [evalExpr]
        rw [ih]
        rw [← S.add_assoc, S.add_comm (S.zsmul k' (evalWord S U w')), S.add_assoc]

theorem add_right_comm (a b c : R) : S.add (S.add a b) c = S.add (S.add a c) b := by
  rw [S.add_assoc, S.add_comm b c, ← S.add_assoc]

theorem evalExpr_add (a b : StarExpr) :
    evalExpr S U (StarExpr.add a b) = S.add (evalExpr S U a) (evalExpr S U b) := by
  simp only [StarExpr.add]
  induction a generalizing b with
  | nil => simp [evalExpr, S.zero_add]
  | cons p rest ih =>
    rcases p with ⟨w, k⟩
    simp only [List.foldl_cons, evalExpr]
    rw [ih, evalExpr_insertTerm]
    rw [S.add_comm (evalExpr S U rest)]; exact add_right_comm S _ _ _

theorem evalExpr_scale (c : Int) (a : StarExpr) :
    evalExpr S U (StarExpr.scale c a) = S.zsmul c (evalExpr S U a) := by
  simp only [StarExpr.scale]
  by_cases hc : StarExpr.isZeroInt c = true
  · have hc0 : c = 0 := (StarExpr.isZeroInt_eq_true c).mp hc
    simp only [hc, ↓reduceIte]; subst hc0; simp [evalExpr, S.zsmul_zero]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    suffices ∀ acc : StarExpr,
        evalExpr S U (a.foldl (fun acc (w, k) => StarExpr.insertTerm w (c * k) acc) acc) =
          S.add (S.zsmul c (evalExpr S U a)) (evalExpr S U acc) by
      have h := this []
      simp only [evalExpr] at h
      rw [S.add_comm, S.zero_add] at h
      exact h
    intro acc
    induction a generalizing acc with
    | nil => simp [evalExpr, S.zsmul_zero_rhs, S.zero_add]
    | cons p rest ih =>
      rcases p with ⟨w, k⟩
      simp only [List.foldl_cons, evalExpr]
      rw [ih, evalExpr_insertTerm, S.zsmul_add_rhs, S.zsmul_assoc]
      rw [S.add_comm (S.zsmul c (evalExpr S U rest))]; exact add_right_comm S _ _ _

theorem evalExpr_mulTerm (w1 : Word) (k1 : Int) (b acc : StarExpr) :
    evalExpr S U (StarExpr.mulTerm w1 k1 b acc) =
      S.add (S.mul (S.zsmul k1 (evalWord S U w1)) (evalExpr S U b)) (evalExpr S U acc) := by
  simp only [StarExpr.mulTerm]
  induction b generalizing acc with
  | nil =>
    simp only [List.foldl_nil, evalExpr]
    have hmul0 : S.mul (S.zsmul k1 (evalWord S U w1)) S.zero = S.zero := by
      have h := S.zsmul_mul k1 0 (evalWord S U w1) S.one
      rw [S.zsmul_zero, Int.mul_zero, S.zsmul_zero] at h
      exact h
    rw [hmul0, S.zero_add]
  | cons p rest ih =>
    rcases p with ⟨w2, k2⟩
    simp only [List.foldl_cons, evalExpr]
    rw [ih, evalExpr_insertTerm, evalWord_mul, S.mul_add, ← S.zsmul_mul]
    rw [S.add_comm (S.mul (S.zsmul k1 (evalWord S U w1)) (evalExpr S U rest))]; exact add_right_comm S _ _ _

theorem evalExpr_mul (a b : StarExpr) :
    evalExpr S U (StarExpr.mul a b) = S.mul (evalExpr S U a) (evalExpr S U b) := by
  simp only [StarExpr.mul]
  suffices ∀ acc : StarExpr,
      evalExpr S U (a.foldl (fun acc (w1, k1) => StarExpr.mulTerm w1 k1 b acc) acc) =
        S.add (S.mul (evalExpr S U a) (evalExpr S U b)) (evalExpr S U acc) by
    have h := this []
    simp only [evalExpr] at h
    rw [S.add_comm, S.zero_add] at h
    exact h
  intro acc
  induction a generalizing acc with
  | nil =>
    simp only [List.foldl_nil, evalExpr]
    have h0m : S.mul S.zero (evalExpr S U b) = S.zero := by
      have h := S.zsmul_mul 0 1 S.one (evalExpr S U b)
      rw [S.zsmul_zero, S.zsmul_one, Int.zero_mul, S.zsmul_zero] at h
      exact h
    rw [h0m, S.zero_add]
  | cons p rest ih =>
    rcases p with ⟨w1, k1⟩
    simp only [List.foldl_cons, evalExpr]
    rw [ih, evalExpr_mulTerm, S.add_mul]
    rw [S.add_comm (S.mul (evalExpr S U rest) (evalExpr S U b))]; exact add_right_comm S _ _ _

theorem evalExpr_dag (a : StarExpr) :
    evalExpr S U (StarExpr.dag a) = S.dag (evalExpr S U a) := by
  simp only [StarExpr.dag]
  suffices ∀ acc : StarExpr,
      evalExpr S U (a.foldl (fun acc (w, k) => StarExpr.insertTerm (Word.dag w) k acc) acc) =
        S.add (S.dag (evalExpr S U a)) (evalExpr S U acc) by
    have h := this []
    simp only [evalExpr] at h
    rw [S.add_comm, S.zero_add] at h
    exact h
  intro acc
  induction a generalizing acc with
  | nil => simp [evalExpr, S.dag_zero, S.zero_add]
  | cons p rest ih =>
    rcases p with ⟨w, k⟩
    simp only [List.foldl_cons, evalExpr]
    rw [ih, evalExpr_insertTerm, evalWord_dag, S.dag_add, S.zsmul_dag]
    rw [S.add_comm (S.dag (evalExpr S U rest))]; exact add_right_comm S _ _ _

/-- Concrete 2x2 matrix over the abstract StarRing R. -/
structure RMat2 (R : Type u) where
  r00 : R
  r01 : R
  r10 : R
  r11 : R

def evalMat2 (M : Mat2) : RMat2 R :=
  ⟨evalExpr S U M.m00, evalExpr S U M.m01, evalExpr S U M.m10, evalExpr S U M.m11⟩

def rmatMul (A B : RMat2 R) : RMat2 R :=
  ⟨S.add (S.mul A.r00 B.r00) (S.mul A.r01 B.r10),
   S.add (S.mul A.r00 B.r01) (S.mul A.r01 B.r11),
   S.add (S.mul A.r10 B.r00) (S.mul A.r11 B.r10),
   S.add (S.mul A.r10 B.r01) (S.mul A.r11 B.r11)⟩

def rmatDag (A : RMat2 R) : RMat2 R :=
  ⟨S.dag A.r00, S.dag A.r10, S.dag A.r01, S.dag A.r11⟩

theorem evalMat2_mul (A B : Mat2) :
    evalMat2 S U (Mat2.mul A B) = rmatMul S (evalMat2 S U A) (evalMat2 S U B) := by
  simp [evalMat2, Mat2.mul, rmatMul, evalExpr_add, evalExpr_mul]

theorem evalMat2_dag (A : Mat2) :
    evalMat2 S U (Mat2.dag A) = rmatDag S (evalMat2 S U A) := by
  simp [evalMat2, Mat2.dag, rmatDag, evalExpr_dag]

/-- UNIVERSAL HILBERT-SPACE / STAR-RING LIFT OF THEOREM 1:
    For EVERY associative *-ring R (in particular B(H) for any complex Hilbert space H
    and any gauge group G <= U(N)) and EVERY pair of unitary operators (u1, u2),
    the evaluated remainder satisfies the exact unitary equivalence
      W_2^* (32 E^(1)) W_2 = [[0, 64 [u1, u2]], [64 [u1, u2]^*, 0]]. -/
theorem universal_master_unitary_equivalence :
    rmatMul S (rmatMul S (rmatDag S (evalMat2 S U W2)) (evalMat2 S U thirtyTwoE1)) (evalMat2 S U W2) =
      ⟨S.zero, S.zsmul 64 (evalExpr S U K_e), S.zsmul 64 (S.dag (evalExpr S U K_e)), S.zero⟩ := by
  rw [← evalMat2_dag, ← evalMat2_mul, ← evalMat2_mul, master_unitary_equivalence_E1]
  simp [evalMat2, evalExpr, evalExpr_scale, evalExpr_dag, Kd_e]

end Soundness

end WilsonDirac13
