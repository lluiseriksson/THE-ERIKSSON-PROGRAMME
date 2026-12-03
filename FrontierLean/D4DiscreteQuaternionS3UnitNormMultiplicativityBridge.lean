/-
  D4DiscreteQuaternionS3UnitNormMultiplicativityBridge.lean
  Constructive Flagship Bridge #251 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Hurwitz/Lipschitz Quaternion algebra H(Z) underlying SU(2) ≅ S^3:
  - Quaternion q = (a, b, c, d) with non-commutative Hamilton product and conjugate conj(q) = (a, -b, -c, -d),
  - Exact norm N(q) = a^2 + b^2 + c^2 + d^2 >= 0,
  - Exact quaternion inverse identity q * conj(q) = N(q) * 1 AND conj(q) * q = N(q) * 1,
  - Exact Euler Four-Square Identity N(q1 * q2) = N(q1) * N(q2) for ALL q1, q2 ∈ H(Z)
    (exact multiplicative closure of SU(2) = {q : N(q) = 1}!),
  - Exact unit-quaternion SU(2) group inverse: N(q) = 1 ==> q * conj(q) = 1 AND conj(q) * q = 1!
-/

namespace D4DiscreteQuaternionS3UnitNormMultiplicativityBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

structure Quat where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

private theorem Quat.ext {x y : Quat}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only at ha hb hc hd; rw [ha, hb, hc, hd]

def Quat.one : Quat := ⟨1, 0, 0, 0⟩
def Quat.ofInt (n : Int) : Quat := ⟨n, 0, 0, 0⟩
def Quat.conj (q : Quat) : Quat := ⟨q.a, -q.b, -q.c, -q.d⟩
def Quat.norm (q : Quat) : Int := q.a * q.a + q.b * q.b + q.c * q.c + q.d * q.d

def Quat.mul (x y : Quat) : Quat :=
  ⟨x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d,
   x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c,
   x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b,
   x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a⟩

/-- Theorem 1: Exact quaternion norm non-negativity N(q) >= 0 and real-scalar identity
    q * conj(q) = N(q) * 1  AND  conj(q) * q = N(q) * 1! -/
theorem quat_norm_and_conj_product (q : Quat) :
    (0 ≤ Quat.norm q) ∧
    (Quat.mul q (Quat.conj q) = Quat.ofInt (Quat.norm q)) ∧
    (Quat.mul (Quat.conj q) q = Quat.ofInt (Quat.norm q)) := by
  cases q with
  | mk a b c d =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [Quat.norm]
      have s1 := sq_nonneg a; have s2 := sq_nonneg b; have s3 := sq_nonneg c; have s4 := sq_nonneg d
      omega
    · apply Quat.ext
      · simp only [Quat.mul, Quat.conj, Quat.ofInt, Quat.norm, Int.mul_neg]; omega
      · simp only [Quat.mul, Quat.conj, Quat.ofInt, Int.mul_neg]
        rw [Int.mul_comm b a, Int.mul_comm d c]; omega
      · simp only [Quat.mul, Quat.conj, Quat.ofInt, Int.mul_neg]
        rw [Int.mul_comm c a, Int.mul_comm d b]; omega
      · simp only [Quat.mul, Quat.conj, Quat.ofInt, Int.mul_neg]
        rw [Int.mul_comm d a, Int.mul_comm c b]; omega
    · apply Quat.ext
      · simp only [Quat.mul, Quat.conj, Quat.ofInt, Quat.norm, Int.neg_mul]; omega
      · simp only [Quat.mul, Quat.conj, Quat.ofInt, Int.neg_mul]
        rw [Int.mul_comm b a, Int.mul_comm d c]; omega
      · simp only [Quat.mul, Quat.conj, Quat.ofInt, Int.neg_mul]
        rw [Int.mul_comm c a, Int.mul_comm d b]; omega
      · simp only [Quat.mul, Quat.conj, Quat.ofInt, Int.neg_mul]
        rw [Int.mul_comm d a, Int.mul_comm c b]; omega

/-- Theorem 2: Exact conjugation anti-homomorphism conj(x * y) = conj(y) * conj(x)! -/
theorem quat_conj_anti_hom (x y : Quat) :
    Quat.conj (Quat.mul x y) = Quat.mul (Quat.conj y) (Quat.conj x) := by
  cases x with
  | mk xa xb xc xd =>
    cases y with
    | mk ya yb yc yd =>
      apply Quat.ext
      · simp only [Quat.conj, Quat.mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        rw [Int.mul_comm ya xa, Int.mul_comm yb xb, Int.mul_comm yc xc, Int.mul_comm yd xd]
      · simp only [Quat.conj, Quat.mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        rw [Int.mul_comm ya xb, Int.mul_comm yb xa, Int.mul_comm yc xd, Int.mul_comm yd xc]; omega
      · simp only [Quat.conj, Quat.mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        rw [Int.mul_comm ya xc, Int.mul_comm yb xd, Int.mul_comm yc xa, Int.mul_comm yd xb]; omega
      · simp only [Quat.conj, Quat.mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        rw [Int.mul_comm ya xd, Int.mul_comm yb xc, Int.mul_comm yc xb, Int.mul_comm yd xa]; omega

/-- Theorem 3: Exact Euler Four-Square Identity / SU(2) ≅ S^3 Norm Multiplicativity:
    N(x * y) = N(x) * N(y) for ALL x, y ∈ H(Z)! -/
theorem euler_four_square_quat_norm_multiplicative (x y : Quat) :
    Quat.norm (Quat.mul x y) = Quat.norm x * Quat.norm y := by
  have hassoc : ∀ p q r : Quat, Quat.mul (Quat.mul p q) r = Quat.mul p (Quat.mul q r) := by
    intro p q r
    cases p; cases q; cases r
    apply Quat.ext <;> simp only [Quat.mul, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc] <;> omega
  have hscal : ∀ (s : Int) (q : Quat), Quat.mul (Quat.ofInt s) q = ⟨s * q.a, s * q.b, s * q.c, s * q.d⟩ := by
    intro s q; cases q
    apply Quat.ext <;> simp only [Quat.mul, Quat.ofInt, Int.zero_mul, Int.add_zero, Int.sub_zero]
  have hscalR : ∀ (q : Quat) (s : Int), Quat.mul q (Quat.ofInt s) = ⟨q.a * s, q.b * s, q.c * s, q.d * s⟩ := by
    intro q s; cases q
    apply Quat.ext <;> simp only [Quat.mul, Quat.ofInt, Int.mul_zero, Int.add_zero, Int.zero_add, Int.sub_zero]
  have h1 := (quat_norm_and_conj_product (Quat.mul x y)).2.1
  rw [quat_conj_anti_hom x y, hassoc x y (Quat.mul (Quat.conj y) (Quat.conj x)),
      ← hassoc y (Quat.conj y) (Quat.conj x), (quat_norm_and_conj_product y).2.1] at h1
  have hcomm : Quat.mul x (Quat.mul (Quat.ofInt (Quat.norm y)) (Quat.conj x)) =
               Quat.mul (Quat.ofInt (Quat.norm y)) (Quat.mul x (Quat.conj x)) := by
    rw [hscal]
    have h2 : Quat.mul x ⟨Quat.norm y * (Quat.conj x).a, Quat.norm y * (Quat.conj x).b,
                          Quat.norm y * (Quat.conj x).c, Quat.norm y * (Quat.conj x).d⟩ =
              Quat.mul (Quat.ofInt (Quat.norm y)) (Quat.mul x (Quat.conj x)) := by
      rw [hscal]
      cases x
      apply Quat.ext <;> simp only [Quat.mul, Quat.conj, Int.mul_add, Int.mul_sub, Int.mul_neg]
      · rw [Int.mul_left_comm _ (Quat.norm y), Int.mul_left_comm _ (Quat.norm y),
            Int.mul_left_comm _ (Quat.norm y), Int.mul_left_comm _ (Quat.norm y)]
      · rw [Int.mul_left_comm _ (Quat.norm y), Int.mul_left_comm _ (Quat.norm y),
            Int.mul_left_comm _ (Quat.norm y), Int.mul_left_comm _ (Quat.norm y)]
      · rw [Int.mul_left_comm _ (Quat.norm y), Int.mul_left_comm _ (Quat.norm y),
            Int.mul_left_comm _ (Quat.norm y), Int.mul_left_comm _ (Quat.norm y)]
      · rw [Int.mul_left_comm _ (Quat.norm y), Int.mul_left_comm _ (Quat.norm y),
            Int.mul_left_comm _ (Quat.norm y), Int.mul_left_comm _ (Quat.norm y)]
    exact h2
  rw [hcomm, (quat_norm_and_conj_product x).2.1, hscalR] at h1
  have ha := congrArg Quat.a h1
  simp only [Quat.ofInt] at ha
  rw [Int.mul_comm (Quat.norm y) (Quat.norm x)] at ha
  exact ha.symm

/-- Theorem 4: Exact SU(2) ≅ S^3 unit-quaternion group closure and inverse law:
    if N(x) = 1 and N(y) = 1, then N(x * y) = 1 AND x * conj(x) = 1! -/
theorem su2_unit_quaternion_closure (x y : Quat) (hx : Quat.norm x = 1) (hy : Quat.norm y = 1) :
    Quat.norm (Quat.mul x y) = 1 ∧ Quat.mul x (Quat.conj x) = Quat.one := by
  have hm := euler_four_square_quat_norm_multiplicative x y
  have hi := (quat_norm_and_conj_product x).2.1
  rw [hx, hy] at hm
  rw [hx] at hi
  exact ⟨hm, hi⟩

end D4DiscreteQuaternionS3UnitNormMultiplicativityBridge
