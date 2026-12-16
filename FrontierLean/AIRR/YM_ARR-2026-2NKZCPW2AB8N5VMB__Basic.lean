/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2NKZCPW2AB8N5VMB/
  Paper: Non-Commutative Spectral Theory, Sharp Admissibility Thresholds, Exact Zero-Mode Brackets, and Combes-Thomas Locality for Adams and Hoelbling Staggered Overlap Dirac Operators
  Source: papers/2026/12/2N/ARR-2026-2NKZCPW2AB8N5VMB/lean/StaggeredOverlap15/Basic.lean (2026-12-16)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  StaggeredOverlap15/Basic.lean
  Pure-Init Lean 4.36.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 native_decide).
  Defines a general non-commutative associative *-ring (modeling bounded operators B(H))
  and basic algebraic lemmas used across HadamardParseval and PolynomialSqrt.
-/

namespace StaggeredOverlap15

/-- A non-commutative associative unital *-ring (e.g. B(H) for any Hilbert space H). -/
class StarRing (R : Type u) extends Zero R, One R, Add R, Neg R, Sub R, Mul R where
  star : R → R
  sub_eq_add_neg : ∀ a b : R, a - b = a + -b
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_neg_cancel : ∀ a : R, a + -a = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  mul_one : ∀ a : R, a * 1 = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c
  star_add : ∀ a b : R, star (a + b) = star a + star b
  star_neg : ∀ a : R, star (-a) = -star a
  star_mul : ∀ a b : R, star (a * b) = star b * star a
  star_star : ∀ a : R, star (star a) = a
  star_one : star 1 = 1
  star_zero : star 0 = 0

def star [StarRing R] (a : R) : R := StarRing.star a
def comm [StarRing R] (a b : R) : R := a * b - b * a
def acomm [StarRing R] (a b : R) : R := a * b + b * a
def modSq [StarRing R] (a : R) : R := star a * a

theorem add_zero [StarRing R] (a : R) : a + 0 = a := by
  rw [StarRing.add_comm, StarRing.zero_add]

theorem neg_add_cancel [StarRing R] (a : R) : -a + a = 0 := by
  rw [StarRing.add_comm, StarRing.add_neg_cancel]

theorem add_left_cancel [StarRing R] {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← StarRing.add_assoc, ← StarRing.add_assoc, neg_add_cancel, StarRing.zero_add, StarRing.zero_add] at h1
  exact h1

theorem mul_zero [StarRing R] (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    calc a * 0 + a * 0 = a * (0 + 0) := (StarRing.left_distrib a 0 0).symm
      _ = a * 0 := by rw [StarRing.zero_add]
      _ = a * 0 + 0 := (add_zero _).symm
  exact add_left_cancel h

theorem zero_mul [StarRing R] (a : R) : 0 * a = 0 := by
  have h : 0 * a + 0 * a = 0 * a + 0 := by
    calc 0 * a + 0 * a = (0 + 0) * a := (StarRing.right_distrib 0 0 a).symm
      _ = 0 * a := by rw [StarRing.zero_add]
      _ = 0 * a + 0 := (add_zero _).symm
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero [StarRing R] {a b : R} (h : a + b = 0) : -a = b := by
  have h1 : a + (-a) = a + b := by rw [StarRing.add_neg_cancel, h]
  exact add_left_cancel h1

theorem neg_neg [StarRing R] (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_zero [StarRing R] : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero (StarRing.zero_add 0)

theorem neg_add [StarRing R] (a b : R) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b)
      = a + (b + (-a + -b)) := StarRing.add_assoc _ _ _
    _ = a + (b + (-b + -a)) := by rw [StarRing.add_comm (-a) (-b)]
    _ = a + ((b + -b) + -a) := by rw [← StarRing.add_assoc b (-b) (-a)]
    _ = a + (0 + -a) := by rw [StarRing.add_neg_cancel]
    _ = a + -a := by rw [StarRing.zero_add]
    _ = 0 := StarRing.add_neg_cancel a

theorem mul_neg [StarRing R] (a b : R) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  calc a * b + a * (-b) = a * (b + -b) := (StarRing.left_distrib a b (-b)).symm
    _ = a * 0 := by rw [StarRing.add_neg_cancel]
    _ = 0 := mul_zero a

theorem neg_mul [StarRing R] (a b : R) : (-a) * b = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  calc a * b + (-a) * b = (a + -a) * b := (StarRing.right_distrib a (-a) b).symm
    _ = 0 * b := by rw [StarRing.add_neg_cancel]
    _ = 0 := zero_mul b

theorem neg_mul_neg [StarRing R] (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_eq_add_neg [StarRing R] (a b : R) : a - b = a + -b := StarRing.sub_eq_add_neg a b

/-- Elementary pure-Init square non-negativity on Int (zero Classical.choice). -/
theorem int_sq_nonneg (x : Int) : x * x ≥ 0 := by
  cases x with
  | ofNat n =>
    change (Int.ofNat n) * (Int.ofNat n) ≥ 0
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by rfl
    rw [h]
    exact Int.natCast_nonneg _

theorem mul_sub [StarRing R] (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, StarRing.left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul [StarRing R] (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, StarRing.right_distrib, neg_mul, ← sub_eq_add_neg]

theorem star_sub [StarRing R] (a b : R) : star (a - b) = star a - star b := by
  unfold star
  rw [sub_eq_add_neg, StarRing.star_add, StarRing.star_neg, ← sub_eq_add_neg]

theorem add_cancel_middle [StarRing R] (a b c : R) : (a + b) + (-b + c) = a + c := by
  calc (a + b) + (-b + c)
      = a + (b + (-b + c)) := StarRing.add_assoc _ _ _
    _ = a + ((b + -b) + c) := by rw [← StarRing.add_assoc b (-b) c]
    _ = a + (0 + c) := by rw [StarRing.add_neg_cancel]
    _ = a + c := by rw [StarRing.zero_add]

theorem add_sub_cancel [StarRing R] (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, StarRing.add_assoc, StarRing.add_neg_cancel, add_zero]

theorem sub_add_cancel [StarRing R] (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, StarRing.add_assoc, neg_add_cancel, add_zero]

/-- Two-element parallelogram identity in any non-commutative *-ring:
    |a + b|^2 + |a - b|^2 = 2(|a|^2 + |b|^2). -/
theorem parallelogram_2 [StarRing R] (a b : R) :
    modSq (a + b) + modSq (a - b) = (modSq a + modSq a) + (modSq b + modSq b) := by
  unfold modSq star
  have h1 : StarRing.star (a + b) * (a + b) =
      (StarRing.star a * a + StarRing.star b * b) + (StarRing.star a * b + StarRing.star b * a) := by
    rw [StarRing.star_add, StarRing.right_distrib, StarRing.left_distrib, StarRing.left_distrib]
    calc (StarRing.star a * a + StarRing.star a * b) + (StarRing.star b * a + StarRing.star b * b)
        = StarRing.star a * a + (StarRing.star a * b + (StarRing.star b * a + StarRing.star b * b)) :=
          StarRing.add_assoc _ _ _
      _ = StarRing.star a * a + ((StarRing.star a * b + StarRing.star b * a) + StarRing.star b * b) := by
          rw [← StarRing.add_assoc (StarRing.star a * b)]
      _ = StarRing.star a * a + (StarRing.star b * b + (StarRing.star a * b + StarRing.star b * a)) := by
          rw [StarRing.add_comm (StarRing.star a * b + StarRing.star b * a)]
      _ = (StarRing.star a * a + StarRing.star b * b) + (StarRing.star a * b + StarRing.star b * a) :=
          (StarRing.add_assoc _ _ _).symm
  have h2 : StarRing.star (a - b) * (a - b) =
      (StarRing.star a * a + StarRing.star b * b) + -(StarRing.star a * b + StarRing.star b * a) := by
    rw [sub_eq_add_neg, StarRing.star_add, StarRing.star_neg,
        StarRing.right_distrib, StarRing.left_distrib, StarRing.left_distrib,
        mul_neg, neg_mul, neg_mul_neg, neg_add]
    calc (StarRing.star a * a + -(StarRing.star a * b)) + (-(StarRing.star b * a) + StarRing.star b * b)
        = StarRing.star a * a + (-(StarRing.star a * b) + (-(StarRing.star b * a) + StarRing.star b * b)) :=
          StarRing.add_assoc _ _ _
      _ = StarRing.star a * a + ((-(StarRing.star a * b) + -(StarRing.star b * a)) + StarRing.star b * b) := by
          rw [← StarRing.add_assoc (-(StarRing.star a * b))]
      _ = StarRing.star a * a + (StarRing.star b * b + (-(StarRing.star a * b) + -(StarRing.star b * a))) := by
          rw [StarRing.add_comm (-(StarRing.star a * b) + -(StarRing.star b * a))]
      _ = (StarRing.star a * a + StarRing.star b * b) + (-(StarRing.star a * b) + -(StarRing.star b * a)) :=
          (StarRing.add_assoc _ _ _).symm
  rw [h1, h2]
  have h3 : ∀ x y : R, (x + y) + (x + -y) = x + x := by
    intro x y
    calc (x + y) + (x + -y)
        = (x + y) + (-y + x) := by rw [StarRing.add_comm x (-y)]
      _ = x + x := add_cancel_middle x y x
  rw [h3]
  calc (StarRing.star a * a + StarRing.star b * b) + (StarRing.star a * a + StarRing.star b * b)
      = StarRing.star a * a + (StarRing.star b * b + (StarRing.star a * a + StarRing.star b * b)) :=
        StarRing.add_assoc _ _ _
    _ = StarRing.star a * a + ((StarRing.star b * b + StarRing.star a * a) + StarRing.star b * b) := by
        rw [← StarRing.add_assoc (StarRing.star b * b)]
    _ = StarRing.star a * a + ((StarRing.star a * a + StarRing.star b * b) + StarRing.star b * b) := by
        rw [StarRing.add_comm (StarRing.star b * b) (StarRing.star a * a)]
    _ = StarRing.star a * a + (StarRing.star a * a + (StarRing.star b * b + StarRing.star b * b)) := by
        rw [StarRing.add_assoc (StarRing.star a * a)]
    _ = (StarRing.star a * a + StarRing.star a * a) + (StarRing.star b * b + StarRing.star b * b) :=
        (StarRing.add_assoc _ _ _).symm

end StaggeredOverlap15
