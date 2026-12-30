/-
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE:
  https://airr.science/papers/ARR-2026-54WT88SSRR9W7TRD/
  Paper: Link Reflection Positivity Obstructions for Unit-Hypercube O(a2)-Improved Lattice Gauge Actions in All N
  Source: papers/2026/12/54/ARR-2026-54WT88SSRR9W7TRD/src/lean/GramObstruction.lean (2026-12-26)
  Constructive pure-Init Lean 4.36.0 port (TEP-BUILDER v2 Sprint 12): replaces Lean.Grind
  with an explicit constructive linearly ordered commutative ring class (0 sorry, 0 warnings,
  0 Classical.choice, full generality over Z, Q, R, ...).
-/
import Init

namespace LinkRPAllN.GramObstruction

/-- Constructive linearly ordered commutative ring (satisfied by Z, Q, R without `Classical.choice`). -/
class COrdRing (R : Type u) extends Add R, Sub R, Mul R, Neg R, LT R where
  zero : R
  one : R
  two : R
  four : R
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_zero : ∀ a : R, a + zero = a
  add_neg : ∀ a : R, a + (-a) = zero
  sub_eq : ∀ a b : R, a - b = a + (-b)
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_one : ∀ a : R, a * one = a
  mul_zero : ∀ a : R, a * zero = zero
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  two_eq : two = one + one
  four_eq : four = two * two
  neg_mul : ∀ a b : R, (-a) * b = -(a * b)
  neg_neg : ∀ a : R, -(-a) = a
  neg_add : ∀ a b : R, -(a + b) = (-a) + (-b)
  mul_pos : ∀ {a b : R}, zero < a → zero < b → zero < a * b
  add_pos : ∀ {a b : R}, zero < a → zero < b → zero < a + b
  lt_iff_sub_pos : ∀ {a b : R}, a < b ↔ zero < b - a
  zero_lt_one : zero < one
  trichotomy : ∀ a b : R, a < b ∨ a = b ∨ b < a

section RingProofs
variable {R : Type u} [COrdRing R]

private theorem r_zero_add (a : R) : COrdRing.zero + a = a := by
  rw [COrdRing.add_comm, COrdRing.add_zero]

private theorem r_add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [COrdRing.mul_comm, COrdRing.mul_add, COrdRing.mul_comm c a, COrdRing.mul_comm c b]

private theorem r_mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [COrdRing.mul_comm, COrdRing.neg_mul, COrdRing.mul_comm]

private theorem r_one_mul (a : R) : COrdRing.one * a = a := by
  rw [COrdRing.mul_comm, COrdRing.mul_one]

private theorem r_zero_mul (a : R) : COrdRing.zero * a = COrdRing.zero := by
  rw [COrdRing.mul_comm, COrdRing.mul_zero]

private theorem r_two_mul (a : R) : COrdRing.two * a = a + a := by
  rw [COrdRing.two_eq, r_add_mul, r_one_mul]

private theorem r_neg_lt_zero {a : R} (h : COrdRing.zero < a) : -a < COrdRing.zero := by
  apply (COrdRing.lt_iff_sub_pos).mpr
  rw [COrdRing.sub_eq, r_zero_add, COrdRing.neg_neg]
  exact h

private theorem r_two_pos : (COrdRing.zero : R) < COrdRing.two := by
  rw [COrdRing.two_eq]
  exact COrdRing.add_pos COrdRing.zero_lt_one COrdRing.zero_lt_one

private theorem r_four_pos : (COrdRing.zero : R) < COrdRing.four := by
  rw [COrdRing.four_eq]
  exact COrdRing.mul_pos r_two_pos r_two_pos

private theorem r_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [COrdRing.sub_eq, COrdRing.mul_add, r_mul_neg, ← COrdRing.sub_eq]

/-- Quadratic form of the symmetric matrix `[[g11, g12], [g12, g22]]` at `(a, b)`. -/
def gramForm (g11 g12 g22 a b : R) : R :=
  a * a * g11 + COrdRing.two * a * b * g12 + b * b * g22

/-- Value at the adjugate vector `(g22, -g12)`. -/
theorem gramForm_adjugate (g11 g12 g22 : R) :
    gramForm g11 g12 g22 g22 (-g12) = g22 * (g11 * g22 - g12 * g12) := by
  unfold gramForm
  have t1 : g22 * g22 * g11 = g22 * (g11 * g22) := by
    rw [COrdRing.mul_assoc, COrdRing.mul_comm g22 g11]
  have t2 : COrdRing.two * g22 * (-g12) * g12 = -(g22 * (g12 * g12)) + -(g22 * (g12 * g12)) := by
    rw [r_two_mul g22, COrdRing.mul_assoc (g22 + g22) (-g12) g12,
        COrdRing.neg_mul g12 g12, r_mul_neg (g22 + g22) (g12 * g12),
        r_add_mul g22 g22 (g12 * g12), COrdRing.neg_add]
  have t3 : (-g12) * (-g12) * g22 = g22 * (g12 * g12) := by
    rw [COrdRing.neg_mul, r_mul_neg, COrdRing.neg_neg, COrdRing.mul_comm]
  rw [t1, t2, t3, r_mul_sub, COrdRing.sub_eq,
      COrdRing.add_assoc, COrdRing.add_assoc,
      COrdRing.add_comm (-(g22 * (g12 * g12))) (g22 * (g12 * g12)),
      COrdRing.add_neg, COrdRing.add_zero]

/-- Value at the vector `(2 g12, -(g11 + 1))` when `g22 = 0`. No smallness or integrality
assumption on `g12` is needed. -/
theorem gramForm_degenerate (g11 g12 : R) :
    gramForm g11 g12 COrdRing.zero (COrdRing.two * g12) (-(g11 + COrdRing.one)) =
      -(COrdRing.four * (g12 * g12)) := by
  unfold gramForm
  have t1 : COrdRing.two * g12 * (COrdRing.two * g12) * g11 = COrdRing.four * (g12 * g12) * g11 := by
    congr 1
    rw [COrdRing.mul_assoc COrdRing.two g12 (COrdRing.two * g12),
        ← COrdRing.mul_assoc g12 COrdRing.two g12,
        COrdRing.mul_comm g12 COrdRing.two,
        COrdRing.mul_assoc COrdRing.two g12 g12,
        ← COrdRing.mul_assoc COrdRing.two COrdRing.two (g12 * g12),
        ← COrdRing.four_eq]
  have t2 : COrdRing.two * (COrdRing.two * g12) * -(g11 + COrdRing.one) * g12 =
      -(COrdRing.four * (g12 * g12) * g11) + -(COrdRing.four * (g12 * g12)) := by
    have h4 : COrdRing.two * (COrdRing.two * g12) * g12 = COrdRing.four * (g12 * g12) := by
      rw [← COrdRing.mul_assoc COrdRing.two COrdRing.two g12, ← COrdRing.four_eq, COrdRing.mul_assoc]
    rw [COrdRing.mul_assoc (COrdRing.two * (COrdRing.two * g12)) (-(g11 + COrdRing.one)) g12,
        COrdRing.mul_comm (-(g11 + COrdRing.one)) g12,
        ← COrdRing.mul_assoc (COrdRing.two * (COrdRing.two * g12)) g12 (-(g11 + COrdRing.one)),
        r_mul_neg (COrdRing.two * (COrdRing.two * g12) * g12) (g11 + COrdRing.one), h4,
        COrdRing.mul_add, COrdRing.mul_one, COrdRing.neg_add]
  have t3 : -(g11 + COrdRing.one) * -(g11 + COrdRing.one) * COrdRing.zero = COrdRing.zero :=
    COrdRing.mul_zero _
  rw [t1, t2, t3, COrdRing.add_zero, ← COrdRing.add_assoc, COrdRing.add_neg, r_zero_add]

/-- Lemma 1 of the paper: a negative determinant gives an explicit negative vector. -/
theorem gram_witness (g11 g12 g22 : R) (hdet : g11 * g22 < g12 * g12) :
    (COrdRing.zero < g22 → gramForm g11 g12 g22 g22 (-g12) < COrdRing.zero) ∧
    (g22 < COrdRing.zero → gramForm g11 g12 g22 COrdRing.zero COrdRing.one < COrdRing.zero) ∧
    (g22 = COrdRing.zero →
      gramForm g11 g12 g22 (COrdRing.two * g12) (-(g11 + COrdRing.one)) < COrdRing.zero) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [gramForm_adjugate]
    have h1 : COrdRing.zero < g12 * g12 - g11 * g22 := (COrdRing.lt_iff_sub_pos).mp hdet
    have h2 : COrdRing.zero < g22 * (g12 * g12 - g11 * g22) := COrdRing.mul_pos h h1
    have hneg : -(g22 * (g12 * g12 - g11 * g22)) = g22 * (g11 * g22 - g12 * g12) := by
      rw [← r_mul_neg, COrdRing.sub_eq, COrdRing.neg_add, COrdRing.neg_neg,
          COrdRing.add_comm, ← COrdRing.sub_eq]
    rw [← hneg]
    exact r_neg_lt_zero h2
  · unfold gramForm
    rw [r_zero_mul, r_zero_mul, r_zero_add, COrdRing.mul_zero, r_zero_mul, r_zero_mul, r_zero_add,
        COrdRing.mul_one, r_one_mul]
    exact h
  · subst h
    rw [gramForm_degenerate]
    have hg_pos : COrdRing.zero < g12 * g12 := by
      rw [COrdRing.mul_zero] at hdet
      exact hdet
    exact r_neg_lt_zero (COrdRing.mul_pos r_four_pos hg_pos)

/-- Existence form of the same statement. -/
theorem exists_negative_vector (g11 g12 g22 : R) (hdet : g11 * g22 < g12 * g12) :
    ∃ a b : R, gramForm g11 g12 g22 a b < COrdRing.zero := by
  have h := gram_witness g11 g12 g22 hdet
  rcases COrdRing.trichotomy g22 COrdRing.zero with hlt | heq | hgt
  · exact ⟨COrdRing.zero, COrdRing.one, h.2.1 hlt⟩
  · exact ⟨COrdRing.two * g12, -(g11 + COrdRing.one), h.2.2 heq⟩
  · exact ⟨g22, -g12, h.1 hgt⟩

end RingProofs

end LinkRPAllN.GramObstruction
