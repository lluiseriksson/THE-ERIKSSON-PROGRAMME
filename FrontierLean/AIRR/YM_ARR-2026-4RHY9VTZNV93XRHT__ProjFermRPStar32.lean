/-!
# Star-ring identities

Pure-`Init` Lean 4.36.0. Identities valid in every unital star-ring, commutative or not.
Nothing in this file mentions a path integral or a reflection functional.
-/

namespace AccretivityRP

/-! ## Section 1: Universal Non-Commutative Star-Ring Identities -/

/-- Minimal unital non-commutative ring with an involutive anti-automorphism `star`. -/
structure StarRing (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  star : α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_neg : ∀ a, star (neg a) = neg (star a)
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)
  star_one : star one = one
  star_star : ∀ a, star (star a) = a

namespace StarRing

variable {α : Type} (R : StarRing α)

def sub (a b : α) : α := R.add a (R.neg b)

theorem zero_add (a : α) : R.add R.zero a = a := by
  rw [R.add_comm]; exact R.add_zero a

theorem neg_add (a : α) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm]; exact R.add_neg a

theorem neg_eq_of_add_eq_zero {a b : α} (h : R.add a b = R.zero) : b = R.neg a := by
  have h2 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, R.neg_add, R.zero_add, R.add_zero] at h2
  exact h2

theorem neg_add_dist (a b : α) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply R.neg_eq_of_add_eq_zero
  rw [R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b), R.add_comm b (R.neg a),
      R.add_assoc (R.neg a) b (R.neg b), R.add_neg, R.add_zero, R.add_neg]

theorem neg_neg (a : α) : R.neg (R.neg a) = a := by
  symm
  exact R.neg_eq_of_add_eq_zero (R.neg_add a)

theorem mul_neg (a b : α) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply R.neg_eq_of_add_eq_zero
  rw [← R.left_distrib, R.add_neg, R.mul_zero]

theorem neg_mul (a b : α) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply R.neg_eq_of_add_eq_zero
  rw [← R.right_distrib, R.add_neg, R.zero_mul]

theorem star_sub (a b : α) : R.star (R.sub a b) = R.sub (R.star a) (R.star b) := by
  unfold sub; rw [R.star_add, R.star_neg]

theorem add_swap23 (a b c d : α) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

theorem star_inv_right {C Ci : α} (hL : R.mul Ci C = R.one) :
    R.mul (R.star C) (R.star Ci) = R.one := by
  have h := congrArg R.star hL
  rw [R.star_mul, R.star_one] at h
  exact h

theorem star_inv_left {C Ci : α} (hR : R.mul C Ci = R.one) :
    R.mul (R.star Ci) (R.star C) = R.one := by
  have h := congrArg R.star hR
  rw [R.star_mul, R.star_one] at h
  exact h

/-- Universal star-ring identity S1 (congruence): for every invertible `B` in a
`StarRing`, `B^-1 + (B^-1)* = B^-1 * (B + B*) * (B^-1)*`. -/
theorem inv_add_star_congruence {B Bi : α}
    (hL : R.mul Bi B = R.one) :
    R.add Bi (R.star Bi) =
      R.mul (R.mul Bi (R.add B (R.star B))) (R.star Bi) := by
  have hsR : R.mul (R.star B) (R.star Bi) = R.one := R.star_inv_right hL
  rw [R.left_distrib, R.right_distrib]
  rw [hL, R.one_mul]
  rw [R.mul_assoc, hsR, R.mul_one]
  exact R.add_comm Bi (R.star Bi)

/-- Universal star-ring identity S2 (variable-scale Mobius / Zolotarev identity):
for every invertible `C` and arbitrary `W` in a `StarRing`, setting `K = C^-1 * (1 - W)`,
`C * (K + K*) * C* = (1 - W) * C* + C * (1 - W*)`. -/
theorem mobius_general_identity {C Ci W : α}
    (hR : R.mul C Ci = R.one) :
    let K := R.mul Ci (R.sub R.one W)
    R.mul (R.mul C (R.add K (R.star K))) (R.star C) =
      R.add (R.mul (R.sub R.one W) (R.star C))
            (R.mul C (R.sub R.one (R.star W))) := by
  intro K
  have hKstar : R.star K = R.mul (R.sub R.one (R.star W)) (R.star Ci) := by
    dsimp [K]
    rw [R.star_mul, R.star_sub, R.star_one]
  have hsL : R.mul (R.star Ci) (R.star C) = R.one := R.star_inv_left hR
  rw [R.left_distrib, R.right_distrib]
  dsimp [K]
  rw [← R.mul_assoc C Ci (R.sub R.one W), hR, R.one_mul]
  rw [hKstar, ← R.mul_assoc C (R.sub R.one (R.star W)) (R.star Ci)]
  rw [R.mul_assoc (R.mul C (R.sub R.one (R.star W))) (R.star Ci) (R.star C)]
  rw [hsL, R.mul_one]

/-- Universal star-ring identity S3 (Mobius / Cayley identity in any `StarRing`):
for central self-adjoint `b, c` and arbitrary (possibly non-normal) `W` with
invertible `C = b + c*W` and `K = C^-1 * (1 - W)`,
`C * (K + K*) * C* = (b - c) * (2 - W - W*) + (2*c) * (1 - W * W*)`. -/
theorem mobius_cayley_identity {b c W Ci : α}
    (hb_s : R.star b = b) (hc_s : R.star c = c)
    (hb_c : ∀ x, R.mul b x = R.mul x b)
    (hc_c : ∀ x, R.mul c x = R.mul x c)
    (hR : R.mul (R.add b (R.mul c W)) Ci = R.one) :
    let C := R.add b (R.mul c W)
    let K := R.mul Ci (R.sub R.one W)
    let two := R.add R.one R.one
    R.mul (R.mul C (R.add K (R.star K))) (R.star C) =
      R.add
        (R.mul (R.sub b c) (R.sub two (R.add W (R.star W))))
        (R.mul (R.mul two c) (R.sub R.one (R.mul W (R.star W)))) := by
  intro C K two
  rw [R.mobius_general_identity hR]
  have hCs : R.star C = R.add b (R.mul c (R.star W)) := by
    dsimp [C]
    rw [R.star_add, hb_s, R.star_mul, hc_s, ← hc_c (R.star W)]
  have h1 : R.mul (R.sub R.one W) (R.star C) =
      R.add (R.add b (R.mul c (R.star W)))
            (R.add (R.neg (R.mul b W)) (R.neg (R.mul c (R.mul W (R.star W))))) := by
    rw [hCs]; unfold sub
    rw [R.right_distrib, R.one_mul, R.neg_mul, R.left_distrib W b (R.mul c (R.star W))]
    rw [R.neg_add_dist, ← hb_c W, ← R.mul_assoc W c (R.star W), ← hc_c W, R.mul_assoc c W (R.star W)]
  have h2 : R.mul C (R.sub R.one (R.star W)) =
      R.add (R.add b (R.neg (R.mul b (R.star W))))
            (R.add (R.mul c W) (R.neg (R.mul c (R.mul W (R.star W))))) := by
    dsimp [C]; unfold sub
    rw [R.right_distrib, R.left_distrib b R.one _, R.left_distrib (R.mul c W) R.one _]
    rw [R.mul_one, R.mul_one, R.mul_neg, R.mul_neg, R.mul_assoc c W (R.star W)]
  have hlhs :
      R.add (R.mul (R.sub R.one W) (R.star C)) (R.mul C (R.sub R.one (R.star W))) =
      R.add
        (R.add (R.add b b)
               (R.add (R.add (R.neg (R.mul b W)) (R.mul c W))
                      (R.add (R.neg (R.mul b (R.star W))) (R.mul c (R.star W)))))
        (R.add (R.neg (R.mul c (R.mul W (R.star W))))
               (R.neg (R.mul c (R.mul W (R.star W))))) := by
    rw [h1, h2]
    let x1 := R.mul c (R.star W)
    let x2 := R.neg (R.mul b W)
    let x3 := R.neg (R.mul c (R.mul W (R.star W)))
    let x4 := R.neg (R.mul b (R.star W))
    let x5 := R.mul c W
    change R.add (R.add (R.add b x1) (R.add x2 x3)) (R.add (R.add b x4) (R.add x5 x3)) =
      R.add (R.add (R.add b b) (R.add (R.add x2 x5) (R.add x4 x1))) (R.add x3 x3)
    rw [R.add_swap23 (R.add b x1) (R.add x2 x3) (R.add b x4) (R.add x5 x3)]
    rw [R.add_swap23 b x1 b x4]
    rw [R.add_swap23 x2 x3 x5 x3]
    rw [R.add_swap23 (R.add b b) (R.add x1 x4) (R.add x2 x5) (R.add x3 x3)]
    rw [R.add_comm x1 x4]
    rw [R.add_assoc (R.add b b) (R.add x2 x5) (R.add (R.add x4 x1) (R.add x3 x3))]
    rw [← R.add_assoc (R.add x2 x5) (R.add x4 x1) (R.add x3 x3)]
    rw [← R.add_assoc (R.add b b) (R.add (R.add x2 x5) (R.add x4 x1)) (R.add x3 x3)]
  have htwo_mul : ∀ x : α, R.mul two x = R.add x x := by
    intro x; dsimp [two]; rw [R.right_distrib, R.one_mul]
  have hsub_mul : ∀ x : α, R.neg (R.mul (R.add b (R.neg c)) x) =
      R.add (R.neg (R.mul b x)) (R.mul c x) := by
    intro x
    rw [R.right_distrib, R.neg_mul, R.neg_add_dist, R.neg_neg]
  have hrhs1 : R.mul (R.sub b c) (R.sub two (R.add W (R.star W))) =
      R.add (R.add (R.add b b) (R.add (R.neg c) (R.neg c)))
            (R.add (R.add (R.neg (R.mul b W)) (R.mul c W))
                   (R.add (R.neg (R.mul b (R.star W))) (R.mul c (R.star W)))) := by
    unfold sub
    rw [R.left_distrib, R.mul_neg]
    have ht1 : R.mul (R.add b (R.neg c)) two = R.add (R.add b b) (R.add (R.neg c) (R.neg c)) := by
      dsimp [two]
      rw [R.left_distrib, R.mul_one, R.add_swap23 b (R.neg c) b (R.neg c)]
    rw [ht1, R.left_distrib (R.add b (R.neg c)) W (R.star W), R.neg_add_dist]
    rw [hsub_mul W, hsub_mul (R.star W)]
  have hrhs2 : R.mul (R.mul two c) (R.sub R.one (R.mul W (R.star W))) =
      R.add (R.add c c)
            (R.add (R.neg (R.mul c (R.mul W (R.star W))))
                   (R.neg (R.mul c (R.mul W (R.star W))))) := by
    unfold sub
    rw [htwo_mul c, R.left_distrib, R.mul_one, R.mul_neg, R.right_distrib, R.neg_add_dist]
  rw [hlhs, hrhs1, hrhs2]
  let P := R.add b b
  let Q := R.add (R.add (R.neg (R.mul b W)) (R.mul c W))
                 (R.add (R.neg (R.mul b (R.star W))) (R.mul c (R.star W)))
  let S := R.add (R.neg (R.mul c (R.mul W (R.star W))))
                 (R.neg (R.mul c (R.mul W (R.star W))))
  let T := R.add c c
  have hNT : R.add (R.add (R.neg c) (R.neg c)) T = R.zero := by
    dsimp [T]; rw [← R.neg_add_dist c c, R.neg_add]
  change R.add (R.add P Q) S = R.add (R.add (R.add P (R.add (R.neg c) (R.neg c))) Q) (R.add T S)
  rw [R.add_swap23 (R.add P (R.add (R.neg c) (R.neg c))) Q T S]
  rw [R.add_assoc P (R.add (R.neg c) (R.neg c)) T, hNT, R.add_zero]
  exact R.add_assoc P Q S

/-- Corollary 3c (Borici exact collapse): at `b = c`, the bulk Laplacian term vanishes
identically, leaving purely the boundary defect `2*b * (1 - W * star W)`. -/
theorem borici_collapse {b W Ci : α}
    (hb_s : R.star b = b)
    (hb_c : ∀ x, R.mul b x = R.mul x b)
    (hR : R.mul (R.add b (R.mul b W)) Ci = R.one) :
    let C := R.add b (R.mul b W)
    let K := R.mul Ci (R.sub R.one W)
    let two := R.add R.one R.one
    R.mul (R.mul C (R.add K (R.star K))) (R.star C) =
      R.mul (R.mul two b) (R.sub R.one (R.mul W (R.star W))) := by
  intro C K two
  have h := R.mobius_cayley_identity hb_s hb_s hb_c hb_c hR
  dsimp at h
  rw [h]
  unfold sub
  rw [R.add_neg, R.zero_mul, R.zero_add]

/-- Corollary 3d (Shamir exact collapse): at `b = 1, c = 0`, the boundary term vanishes
identically, leaving the pure discrete Laplacian `2 - W - W*`. -/
theorem shamir_collapse {W : α} :
    let K := R.sub R.one W
    R.add K (R.star K) = R.sub (R.add R.one R.one) (R.add W (R.star W)) := by
  intro K
  dsimp [K]
  rw [R.star_sub, R.star_one]
  unfold sub
  rw [R.add_swap23 R.one (R.neg W) R.one (R.neg (R.star W)), R.neg_add_dist]

end StarRing

end AccretivityRP
