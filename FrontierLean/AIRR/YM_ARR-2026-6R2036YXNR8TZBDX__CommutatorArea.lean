/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6R2036YXNR8TZBDX/
  Paper: Exact L^infinity Plaquette Monotonicity, Non-Abelian Bianchi Breakdown, and Admissibility Retention for Lattice Yang-Mills Gradient Flows
  Source: papers/2026/12/6R/ARR-2026-6R2036YXNR8TZBDX/lean/GradientFlow/CommutatorArea.lean (2026-12-17)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Universal Non-Abelian Lie-Algebra 4-Term Commutator Factorization,
  2-Element Quadratic Product Identity, 3-Exponential Split Identity, and Exact Damping Completion-of-Squares
  (Pure Init, Zero Axioms).
-/
universe u

class AssocRing (R : Type u) where
  zero : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

namespace GradientFlow

section RingIds

variable {R : Type u} [AssocRing R]

local infixl:65 " ⊞ " => AssocRing.add
local prefix:75 "⊖ " => AssocRing.neg
local infixl:70 " ⊗ " => AssocRing.mul
local notation "O" => AssocRing.zero

private def subR (a b : R) : R := a ⊞ (⊖ b)
local infixl:65 " ⊟ " => subR

private def dbl (a : R) : R := a ⊞ a

/-- Ring commutator [a, b] = a⊗b - b⊗a. -/
def comm (a b : R) : R := (a ⊗ b) ⊟ (b ⊗ a)

private theorem add_zero_r (a : R) : a ⊞ O = a := by
  rw [AssocRing.add_comm, AssocRing.zero_add]

private theorem add_right_neg_r (a : R) : a ⊞ (⊖ a) = O := by
  rw [AssocRing.add_comm, AssocRing.add_left_neg]

private theorem neg_add_r (a b : R) : ⊖ (a ⊞ b) = (⊖ a) ⊞ (⊖ b) := by
  have h : (⊖ (a ⊞ b) ⊞ (a ⊞ b)) ⊞ ((⊖ a) ⊞ (⊖ b)) = (⊖ a) ⊞ (⊖ b) := by
    rw [AssocRing.add_left_neg, AssocRing.zero_add]
  have h2 : (a ⊞ b) ⊞ ((⊖ a) ⊞ (⊖ b)) = O := by
    calc (a ⊞ b) ⊞ ((⊖ a) ⊞ (⊖ b))
        = (a ⊞ (⊖ a)) ⊞ (b ⊞ (⊖ b)) := by
            rw [AssocRing.add_assoc, ← AssocRing.add_assoc b (⊖ a) (⊖ b),
                AssocRing.add_comm b (⊖ a), AssocRing.add_assoc (⊖ a) b (⊖ b),
                ← AssocRing.add_assoc a (⊖ a)]
      _ = O ⊞ O := by rw [add_right_neg_r, add_right_neg_r]
      _ = O := AssocRing.zero_add O
  rw [AssocRing.add_assoc, h2, add_zero_r] at h
  exact h

private theorem neg_neg_r (a : R) : ⊖ (⊖ a) = a := by
  have h : (⊖ (⊖ a) ⊞ (⊖ a)) ⊞ a = a := by
    rw [AssocRing.add_left_neg, AssocRing.zero_add]
  rw [AssocRing.add_assoc, AssocRing.add_left_neg, add_zero_r] at h
  exact h

private theorem mul_zero_r (a : R) : a ⊗ O = O := by
  have h : a ⊗ O = (a ⊗ O) ⊞ (a ⊗ O) := by
    rw [← AssocRing.left_distrib, AssocRing.zero_add]
  have h2 : (⊖ (a ⊗ O)) ⊞ (a ⊗ O) = (⊖ (a ⊗ O)) ⊞ ((a ⊗ O) ⊞ (a ⊗ O)) :=
    congrArg (AssocRing.add (⊖ (a ⊗ O))) h
  rw [AssocRing.add_left_neg, ← AssocRing.add_assoc, AssocRing.add_left_neg, AssocRing.zero_add] at h2
  exact h2.symm

private theorem zero_mul_r (a : R) : O ⊗ a = O := by
  have h : O ⊗ a = (O ⊗ a) ⊞ (O ⊗ a) := by
    rw [← AssocRing.right_distrib, AssocRing.zero_add]
  have h2 : (⊖ (O ⊗ a)) ⊞ (O ⊗ a) = (⊖ (O ⊗ a)) ⊞ ((O ⊗ a) ⊞ (O ⊗ a)) :=
    congrArg (AssocRing.add (⊖ (O ⊗ a))) h
  rw [AssocRing.add_left_neg, ← AssocRing.add_assoc, AssocRing.add_left_neg, AssocRing.zero_add] at h2
  exact h2.symm

private theorem mul_neg_r (a b : R) : a ⊗ (⊖ b) = ⊖ (a ⊗ b) := by
  have h : (a ⊗ b) ⊞ (a ⊗ (⊖ b)) = O := by
    rw [← AssocRing.left_distrib, add_right_neg_r, mul_zero_r]
  have h2 : (⊖ (a ⊗ b)) ⊞ ((a ⊗ b) ⊞ (a ⊗ (⊖ b))) = (⊖ (a ⊗ b)) ⊞ O :=
    congrArg (AssocRing.add (⊖ (a ⊗ b))) h
  rw [← AssocRing.add_assoc, AssocRing.add_left_neg, AssocRing.zero_add, add_zero_r] at h2
  exact h2

private theorem neg_mul_r (a b : R) : (⊖ a) ⊗ b = ⊖ (a ⊗ b) := by
  have h : (a ⊗ b) ⊞ ((⊖ a) ⊗ b) = O := by
    rw [← AssocRing.right_distrib, add_right_neg_r, zero_mul_r]
  have h2 : (⊖ (a ⊗ b)) ⊞ ((a ⊗ b) ⊞ ((⊖ a) ⊗ b)) = (⊖ (a ⊗ b)) ⊞ O :=
    congrArg (AssocRing.add (⊖ (a ⊗ b))) h
  rw [← AssocRing.add_assoc, AssocRing.add_left_neg, AssocRing.zero_add, add_zero_r] at h2
  exact h2

theorem comm_self (a : R) : comm a a = O := by
  unfold comm subR
  exact add_right_neg_r (a ⊗ a)

theorem comm_antisymm (a b : R) : comm a b = ⊖ (comm b a) := by
  unfold comm subR
  rw [neg_add_r, neg_neg_r, AssocRing.add_comm]

theorem comm_add_left (a b c : R) : comm (a ⊞ b) c = comm a c ⊞ comm b c := by
  unfold comm subR
  rw [AssocRing.right_distrib, AssocRing.left_distrib, neg_add_r]
  rw [AssocRing.add_assoc, ← AssocRing.add_assoc (b ⊗ c) (⊖ (c ⊗ a)) (⊖ (c ⊗ b)),
      AssocRing.add_comm (b ⊗ c) (⊖ (c ⊗ a)), AssocRing.add_assoc (⊖ (c ⊗ a)) (b ⊗ c) (⊖ (c ⊗ b)),
      ← AssocRing.add_assoc (a ⊗ c) (⊖ (c ⊗ a))]

theorem comm_add_right (a b c : R) : comm a (b ⊞ c) = comm a b ⊞ comm a c := by
  rw [comm_antisymm a (b ⊞ c), comm_add_left, neg_add_r, ← comm_antisymm, ← comm_antisymm]

theorem comm_neg_left (a b : R) : comm (⊖ a) b = ⊖ (comm a b) := by
  unfold comm subR
  rw [neg_mul_r, mul_neg_r, neg_add_r]

theorem comm_neg_right (a b : R) : comm a (⊖ b) = ⊖ (comm a b) := by
  rw [comm_antisymm a (⊖ b), comm_neg_left, ← comm_antisymm]

/--
  Universal 4-Term Commutator Factorization Identity (Theorem 5.2(a)):
  For ANY four elements y1, y2, y3, y4 of ANY associative ring (e.g. M_N(C), su(N)),
  with S = y1 + y2 + y3 + y4:
    2 * ( [y1,y2] + [y1,y3] + [y1,y4] + [y2,y3] + [y2,y4] + [y3,y4] )
    = [y1 - y3, y2 - y4] + [y1 - y3 - 2*y4, S].
-/
private theorem add_dbl_comm (x y : R) : (x ⊞ x) ⊞ (y ⊞ y) = (x ⊞ y) ⊞ (x ⊞ y) := by
  calc (x ⊞ x) ⊞ (y ⊞ y)
      = x ⊞ (x ⊞ (y ⊞ y)) := AssocRing.add_assoc _ _ _
    _ = x ⊞ ((x ⊞ y) ⊞ y) := by rw [← AssocRing.add_assoc x y y]
    _ = x ⊞ (y ⊞ (x ⊞ y)) := by rw [AssocRing.add_comm (x ⊞ y) y]
    _ = (x ⊞ y) ⊞ (x ⊞ y) := (AssocRing.add_assoc _ _ _).symm

theorem comm4_factorization (y1 y2 y3 y4 : R) :
    let S := ((y1 ⊞ y2) ⊞ y3) ⊞ y4
    let sum6 := (((((comm y1 y2 ⊞ comm y1 y3) ⊞ comm y1 y4) ⊞ comm y2 y3) ⊞ comm y2 y4) ⊞ comm y3 y4)
    dbl sum6 = comm (y1 ⊟ y3) (y2 ⊟ y4) ⊞ comm ((y1 ⊟ y3) ⊟ dbl y4) S := by
  intro S sum6
  have hstep1 :
      comm (y1 ⊟ y3) (y2 ⊟ y4) ⊞ comm ((y1 ⊟ y3) ⊟ dbl y4) S =
      comm (y1 ⊟ y3) ((y2 ⊟ y4) ⊞ S) ⊞ (⊖ (comm (dbl y4) S)) := by
    unfold subR
    rw [comm_add_left (y1 ⊞ ⊖ y3) (⊖ (dbl y4)) S, comm_neg_left (dbl y4) S,
        ← AssocRing.add_assoc, ← comm_add_right]
  have hstep2 : (y2 ⊟ y4) ⊞ S = (y1 ⊞ y3) ⊞ dbl y2 := by
    unfold subR dbl S
    have ha : (y2 ⊞ ⊖ y4) ⊞ (((y1 ⊞ y2) ⊞ y3) ⊞ y4) =
              y2 ⊞ (((y1 ⊞ y2) ⊞ y3) ⊞ (y4 ⊞ ⊖ y4)) := by
      rw [AssocRing.add_comm y2 (⊖ y4), AssocRing.add_assoc (⊖ y4) y2,
          AssocRing.add_comm (⊖ y4), AssocRing.add_assoc y2, AssocRing.add_assoc (((y1 ⊞ y2) ⊞ y3))]
    rw [ha, add_right_neg_r, add_zero_r]
    calc y2 ⊞ ((y1 ⊞ y2) ⊞ y3)
        = (y2 ⊞ (y1 ⊞ y2)) ⊞ y3 := (AssocRing.add_assoc _ _ _).symm
      _ = ((y1 ⊞ y2) ⊞ y2) ⊞ y3 := by rw [AssocRing.add_comm y2 (y1 ⊞ y2)]
      _ = (y1 ⊞ (y2 ⊞ y2)) ⊞ y3 := by rw [AssocRing.add_assoc y1 y2 y2]
      _ = y1 ⊞ ((y2 ⊞ y2) ⊞ y3) := AssocRing.add_assoc _ _ _
      _ = y1 ⊞ (y3 ⊞ (y2 ⊞ y2)) := by rw [AssocRing.add_comm (y2 ⊞ y2) y3]
      _ = (y1 ⊞ y3) ⊞ (y2 ⊞ y2) := (AssocRing.add_assoc _ _ _).symm
  have hstep3 : comm (y1 ⊟ y3) ((y1 ⊞ y3) ⊞ dbl y2) =
                dbl ((comm y1 y2 ⊞ comm y1 y3) ⊞ comm y2 y3) := by
    rw [comm_add_right]
    have hp1 : comm (y1 ⊟ y3) (y1 ⊞ y3) = dbl (comm y1 y3) := by
      unfold subR dbl
      rw [comm_add_left, comm_add_right, comm_add_right, comm_neg_left, comm_neg_left,
          comm_self, comm_self, AssocRing.zero_add, comm_antisymm y3 y1, neg_neg_r]
      have h0 : ⊖ (O : R) = O := by
        have hx := add_right_neg_r (O : R)
        rw [AssocRing.zero_add] at hx
        exact hx
      rw [h0, add_zero_r]
    have hp2 : comm (y1 ⊟ y3) (dbl y2) = dbl (comm y1 y2 ⊞ comm y2 y3) := by
      unfold subR dbl
      rw [comm_add_right, comm_add_left, comm_neg_left, comm_antisymm y3 y2, neg_neg_r]
    rw [hp1, hp2]
    unfold dbl
    have rearrange : ∀ a b c : R, (b ⊞ b) ⊞ ((a ⊞ c) ⊞ (a ⊞ c)) = ((a ⊞ b) ⊞ c) ⊞ ((a ⊞ b) ⊞ c) := by
      intro a b c
      have h1 : b ⊞ (a ⊞ c) = (a ⊞ b) ⊞ c := by
        rw [← AssocRing.add_assoc, AssocRing.add_comm b a]
      calc (b ⊞ b) ⊞ ((a ⊞ c) ⊞ (a ⊞ c))
          = (b ⊞ (a ⊞ c)) ⊞ (b ⊞ (a ⊞ c)) := add_dbl_comm b (a ⊞ c)
        _ = ((a ⊞ b) ⊞ c) ⊞ ((a ⊞ b) ⊞ c) := by rw [h1]
    exact rearrange (comm y1 y2) (comm y1 y3) (comm y2 y3)
  have hstep4 : ⊖ (comm (dbl y4) S) = dbl ((comm y1 y4 ⊞ comm y2 y4) ⊞ comm y3 y4) := by
    unfold dbl S
    rw [comm_add_left, neg_add_r, ← comm_antisymm, comm_add_left, comm_add_left, comm_add_left,
        comm_self, add_zero_r]
  rw [hstep1, hstep2, hstep3, hstep4]
  unfold dbl sum6
  have dbl_add : ∀ a b c d e f : R,
      (((a ⊞ b) ⊞ c) ⊞ ((a ⊞ b) ⊞ c)) ⊞ (((d ⊞ e) ⊞ f) ⊞ ((d ⊞ e) ⊞ f)) =
      (((((a ⊞ b) ⊞ d) ⊞ c) ⊞ e) ⊞ f) ⊞ (((((a ⊞ b) ⊞ d) ⊞ c) ⊞ e) ⊞ f) := by
    intro a b c d e f
    have hmerge : ((a ⊞ b) ⊞ c) ⊞ ((d ⊞ e) ⊞ f) = (((((a ⊞ b) ⊞ d) ⊞ c) ⊞ e) ⊞ f) := by
      calc ((a ⊞ b) ⊞ c) ⊞ ((d ⊞ e) ⊞ f)
          = (((a ⊞ b) ⊞ c) ⊞ (d ⊞ e)) ⊞ f := (AssocRing.add_assoc _ _ _).symm
        _ = ((((a ⊞ b) ⊞ c) ⊞ d) ⊞ e) ⊞ f := by rw [AssocRing.add_assoc ((a ⊞ b) ⊞ c) d e]
        _ = (((((a ⊞ b) ⊞ d) ⊞ c) ⊞ e) ⊞ f) := by
            have hswap : ((a ⊞ b) ⊞ c) ⊞ d = ((a ⊞ b) ⊞ d) ⊞ c := by
              rw [AssocRing.add_assoc, AssocRing.add_comm c d, ← AssocRing.add_assoc]
            rw [hswap]
    calc (((a ⊞ b) ⊞ c) ⊞ ((a ⊞ b) ⊞ c)) ⊞ (((d ⊞ e) ⊞ f) ⊞ ((d ⊞ e) ⊞ f))
        = (((a ⊞ b) ⊞ c) ⊞ ((d ⊞ e) ⊞ f)) ⊞ (((a ⊞ b) ⊞ c) ⊞ ((d ⊞ e) ⊞ f)) :=
            add_dbl_comm ((a ⊞ b) ⊞ c) ((d ⊞ e) ⊞ f)
      _ = (((((a ⊞ b) ⊞ d) ⊞ c) ⊞ e) ⊞ f) ⊞ (((((a ⊞ b) ⊞ d) ⊞ c) ⊞ e) ⊞ f) := by rw [hmerge]
  exact (dbl_add (comm y1 y2) (comm y1 y3) (comm y2 y3) (comm y1 y4) (comm y2 y4) (comm y3 y4)).symm

/-- Exact zero-sum corollary: when y1 + y2 + y3 + y4 = 0, 2 * sum_{j<k}[yj,yk] = [y1 - y3, y2 - y4]. -/
theorem comm4_zero_sum (y1 y2 y3 y4 : R) (hS : ((y1 ⊞ y2) ⊞ y3) ⊞ y4 = O) :
    let sum6 := (((((comm y1 y2 ⊞ comm y1 y3) ⊞ comm y1 y4) ⊞ comm y2 y3) ⊞ comm y2 y4) ⊞ comm y3 y4)
    dbl sum6 = comm (y1 ⊟ y3) (y2 ⊟ y4) := by
  intro sum6
  have h := comm4_factorization y1 y2 y3 y4
  dsimp only at h
  rw [hS] at h
  have hc0 : comm ((y1 ⊟ y3) ⊟ dbl y4) O = O := by
    unfold comm subR
    rw [mul_zero_r, zero_mul_r]
    exact add_right_neg_r O
  rw [hc0, add_zero_r] at h
  exact h

/-- Two-element quadratic identity: (a + b)^2 + [a, b] = a^2 + b^2 + 2*(a*b). -/
theorem quad_sum_two (a b : R) :
    ((a ⊞ b) ⊗ (a ⊞ b)) ⊞ comm a b = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ dbl (a ⊗ b) := by
  unfold comm subR dbl
  rw [AssocRing.right_distrib, AssocRing.left_distrib, AssocRing.left_distrib]
  -- ((a*a + a*b) + (b*a + b*b)) + (a*b + -(b*a)) = (a*a + b*b) + (a*b + a*b)
  have hcancel : ((a ⊗ b) ⊞ ((b ⊗ a) ⊞ (b ⊗ b))) ⊞ ((a ⊗ b) ⊞ (⊖ (b ⊗ a))) =
                 (b ⊗ b) ⊞ ((a ⊗ b) ⊞ (a ⊗ b)) := by
    calc ((a ⊗ b) ⊞ ((b ⊗ a) ⊞ (b ⊗ b))) ⊞ ((a ⊗ b) ⊞ (⊖ (b ⊗ a)))
        = ((a ⊗ b) ⊞ (a ⊗ b)) ⊞ (((b ⊗ a) ⊞ (b ⊗ b)) ⊞ (⊖ (b ⊗ a))) := by
            rw [AssocRing.add_assoc, ← AssocRing.add_assoc ((b ⊗ a) ⊞ (b ⊗ b)) (a ⊗ b) (⊖ (b ⊗ a)),
                AssocRing.add_comm ((b ⊗ a) ⊞ (b ⊗ b)) (a ⊗ b),
                AssocRing.add_assoc (a ⊗ b) ((b ⊗ a) ⊞ (b ⊗ b)) (⊖ (b ⊗ a)),
                ← AssocRing.add_assoc (a ⊗ b) (a ⊗ b)]
      _ = ((a ⊗ b) ⊞ (a ⊗ b)) ⊞ (b ⊗ b) := by
            have hz : ((b ⊗ a) ⊞ (b ⊗ b)) ⊞ (⊖ (b ⊗ a)) = b ⊗ b := by
              rw [AssocRing.add_comm (b ⊗ a) (b ⊗ b), AssocRing.add_assoc, add_right_neg_r, add_zero_r]
            rw [hz]
      _ = (b ⊗ b) ⊞ ((a ⊗ b) ⊞ (a ⊗ b)) := AssocRing.add_comm _ _
  calc (((a ⊗ a) ⊞ (a ⊗ b)) ⊞ ((b ⊗ a) ⊞ (b ⊗ b))) ⊞ ((a ⊗ b) ⊞ (⊖ (b ⊗ a)))
      = (a ⊗ a) ⊞ (((a ⊗ b) ⊞ ((b ⊗ a) ⊞ (b ⊗ b))) ⊞ ((a ⊗ b) ⊞ (⊖ (b ⊗ a)))) := by
          rw [AssocRing.add_assoc (a ⊗ a) (a ⊗ b), AssocRing.add_assoc (a ⊗ a)]
    _ = (a ⊗ a) ⊞ ((b ⊗ b) ⊞ ((a ⊗ b) ⊞ (a ⊗ b))) := by rw [hcancel]
    _ = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ ((a ⊗ b) ⊞ (a ⊗ b)) := (AssocRing.add_assoc _ _ _).symm


/-- Exact associative-ring rearrangement for the 3-exponential split e^{-Y2}e^{-Y1}e^{A5} = e^{A0}e^{Y3}e^{Y4}:
    [Y1 + Y2, A5] + [A0, Y3 + Y4] = [Y1 + Y2 - Y3 - Y4, A0] + [Y1 + Y2, A5 - A0]. -/
theorem split3_comm_identity (a0 a5 y1 y2 y3 y4 : R) :
    comm (y1 ⊞ y2) a5 ⊞ comm a0 (y3 ⊞ y4) =
    comm ((y1 ⊞ y2) ⊟ (y3 ⊞ y4)) a0 ⊞ comm (y1 ⊞ y2) (a5 ⊟ a0) := by
  have hsub : ∀ u v w : R, comm u (v ⊟ w) = comm u v ⊟ comm u w := by
    intro u v w
    unfold subR
    rw [comm_add_right, comm_neg_right]
  have hsubL : ∀ u v w : R, comm (u ⊟ v) w = comm u w ⊟ comm v w := by
    intro u v w
    unfold subR
    rw [comm_add_left, comm_neg_left]
  rw [hsubL, hsub]
  unfold subR
  have ha : comm (y3 ⊞ y4) a0 = ⊖ (comm a0 (y3 ⊞ y4)) := comm_antisymm (y3 ⊞ y4) a0
  rw [ha, neg_neg_r]
  -- Goal: comm (y1⊞y2) a5 ⊞ comm a0 (y3⊞y4) =
  --       (comm (y1⊞y2) a0 ⊞ comm a0 (y3⊞y4)) ⊞ (comm (y1⊞y2) a5 ⊞ ⊖ (comm (y1⊞y2) a0))
  have cancel : ∀ p q r : R, (p ⊞ q) ⊞ (r ⊞ ⊖ p) = r ⊞ q := by
    intro p q r
    calc (p ⊞ q) ⊞ (r ⊞ ⊖ p)
        = (q ⊞ p) ⊞ (⊖ p ⊞ r) := by rw [AssocRing.add_comm p q, AssocRing.add_comm r (⊖ p)]
      _ = q ⊞ ((p ⊞ ⊖ p) ⊞ r) := by
            rw [AssocRing.add_assoc, ← AssocRing.add_assoc p (⊖ p) r]
      _ = q ⊞ (O ⊞ r) := by rw [add_right_neg_r]
      _ = q ⊞ r := by rw [AssocRing.zero_add]
      _ = r ⊞ q := AssocRing.add_comm q r
  exact (cancel (comm (y1 ⊞ y2) a0) (comm a0 (y3 ⊞ y4)) (comm (y1 ⊞ y2) a5)).symm

end RingIds

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rwa [Int.neg_mul_neg] at hmul

private theorem int_sub_sq (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
  have h1 : (a - b) * (a - b) = a * a - a * b - (b * a - b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : b * a = a * b := Int.mul_comm b a
  have h3 : 2 * a * b = a * b + a * b := by
    rw [Int.mul_assoc, Int.two_mul]
  omega

/-- Operator-norm damping completion-of-squares (Theorem 5.2(b) & Theorem 5). -/
theorem op_damping_completion_sos (M u delta : Int) (hu : u * u ≤ 2 * M * delta) :
    0 ≤ 2 * M * (2 * M * M * M + delta - 2 * M * u) := by
  have hs := int_sub_sq (2 * M * M) u
  have h1 : (2 * M * M) * (2 * M * M) = 2 * M * (2 * M * M * M) := by
    calc (2 * M * M) * (2 * M * M)
        = (2 * M) * (M * (2 * M * M)) := by rw [Int.mul_assoc (2 * M) M (2 * M * M)]
      _ = (2 * M) * ((2 * M * M) * M) := by rw [Int.mul_comm M (2 * M * M)]
  have h2 : 2 * (2 * M * M) * u = 2 * M * (2 * M * u) := by
    have ha : 2 * (2 * M * M) = (2 * M) * (2 * M) := by
      calc 2 * (2 * M * M) = 2 * (2 * (M * M)) := by rw [Int.mul_assoc 2 M M]
        _ = (2 * 2) * (M * M) := (Int.mul_assoc 2 2 (M * M)).symm
        _ = ((2 * 2) * M) * M := (Int.mul_assoc (2 * 2) M M).symm
        _ = (2 * (2 * M)) * M := by rw [Int.mul_assoc 2 2 M]
        _ = (2 * (M * 2)) * M := by rw [Int.mul_comm 2 M]
        _ = ((2 * M) * 2) * M := by rw [← Int.mul_assoc 2 M 2]
        _ = (2 * M) * (2 * M) := Int.mul_assoc (2 * M) 2 M
    rw [ha, Int.mul_assoc (2 * M) (2 * M) u]
  have h3 : 2 * M * (2 * M * M * M + delta - 2 * M * u) =
            2 * M * (2 * M * M * M) + 2 * M * delta - 2 * M * (2 * M * u) := by
    rw [Int.mul_sub, Int.mul_add]
  have hsq : 0 ≤ (2 * M * M - u) * (2 * M * M - u) := int_sq_nonneg _
  omega

/-- Hilbert-Schmidt damping completion-of-squares (Theorem 5.2(b)). -/
theorem hs_damping_completion_sos (M u delta : Int) (hu : u * u ≤ M * delta) :
    0 ≤ M * (M * M * M + delta - 2 * M * u) := by
  have hs := int_sub_sq (M * M) u
  have h1 : (M * M) * (M * M) = M * (M * M * M) := by
    calc (M * M) * (M * M) = M * (M * (M * M)) := Int.mul_assoc M M (M * M)
      _ = M * (M * M * M) := by rw [← Int.mul_assoc M M M]
  have h2 : 2 * (M * M) * u = M * (2 * M * u) := by
    calc 2 * (M * M) * u = ((2 * M) * M) * u := by rw [← Int.mul_assoc 2 M M]
      _ = (M * (2 * M)) * u := by rw [Int.mul_comm (2 * M) M]
      _ = M * (2 * M * u) := Int.mul_assoc M (2 * M) u
  have h3 : M * (M * M * M + delta - 2 * M * u) =
            M * (M * M * M) + M * delta - M * (2 * M * u) := by
    rw [Int.mul_sub, Int.mul_add]
  have hsq : 0 ≤ (M * M - u) * (M * M - u) := int_sq_nonneg _
  omega


/-- Exact 3-exponential split operator-norm damping completion-of-squares (scaled by 2M):
    For any integers M, u, delta with u^2 <= 2 M delta:
      2 M (2 M u - delta) <= 4 M^4, i.e. -delta + 2 M sqrt(2 M delta) <= 2 M^3. -/
theorem split3_op_damping_sos (M delta u : Int) (hsq : u * u ≤ 2 * M * delta) :
    2 * M * (2 * M * u - delta) ≤ 4 * (M * M * M * M) := by
  have h0 : 0 ≤ (u - 2 * (M * M)) * (u - 2 * (M * M)) := by
    by_cases h : 0 ≤ u - 2 * (M * M)
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -(u - 2 * (M * M)) := by omega
      have hm := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at hm
  have hexp : (u - 2 * (M * M)) * (u - 2 * (M * M)) =
      u * u - 4 * (M * M * u) + 4 * (M * M * M * M) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : u * (2 * (M * M)) = 2 * (M * M * u) := by
      calc u * (2 * (M * M)) = (2 * (M * M)) * u := Int.mul_comm u _
        _ = 2 * (M * M * u) := Int.mul_assoc 2 (M * M) u
    have e2 : 2 * (M * M) * u = 2 * (M * M * u) := Int.mul_assoc 2 (M * M) u
    have e3 : 2 * (M * M) * (2 * (M * M)) = 4 * (M * M * M * M) := by
      calc 2 * (M * M) * (2 * (M * M))
          = (2 * 2) * ((M * M) * (M * M)) := by
              rw [Int.mul_assoc 2 (M * M), ← Int.mul_assoc (M * M) 2 (M * M),
                  Int.mul_comm (M * M) 2, Int.mul_assoc 2 (M * M) (M * M),
                  ← Int.mul_assoc 2 2]
        _ = 4 * (M * M * M * M) := by rw [← Int.mul_assoc (M * M) M M]; rfl
    omega
  have hlhs : 2 * M * (2 * M * u - delta) = 4 * (M * M * u) - 2 * M * delta := by
    rw [Int.mul_sub]
    have e4 : 2 * M * (2 * M * u) = 4 * (M * M * u) := by
      have h1 : 2 * M * u = 2 * (M * u) := Int.mul_assoc 2 M u
      rw [h1]
      calc 2 * M * (2 * (M * u)) = (2 * 2) * (M * (M * u)) := by
            rw [Int.mul_assoc 2 M, ← Int.mul_assoc M 2 (M * u), Int.mul_comm M 2,
                Int.mul_assoc 2 M (M * u), ← Int.mul_assoc 2 2]
        _ = 4 * (M * M * u) := by rw [← Int.mul_assoc M M u]; rfl
    omega
  omega

/-- Exact 3-exponential split HS-norm damping completion-of-squares (scaled by M):
    For any integers M, delta, v with v^2 <= M * delta:
      M * (2 * M * v - delta) <= M^4, i.e. -delta + 2 M sqrt(M delta) <= M^3. -/
theorem split3_hs_damping_sos (M delta v : Int) (hsq : v * v ≤ M * delta) :
    M * (2 * M * v - delta) ≤ M * M * M * M := by
  have h0 : 0 ≤ (v - M * M) * (v - M * M) := by
    by_cases h : 0 ≤ v - M * M
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -(v - M * M) := by omega
      have hm := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at hm
  have hexp : (v - M * M) * (v - M * M) = v * v - 2 * (M * M * v) + M * M * M * M := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : v * (M * M) = M * M * v := Int.mul_comm v (M * M)
    have e2 : (M * M) * (M * M) = M * M * M * M := (Int.mul_assoc (M * M) M M).symm
    omega
  have hlhs : M * (2 * M * v - delta) = 2 * (M * M * v) - M * delta := by
    rw [Int.mul_sub]
    have e3 : M * (2 * M * v) = 2 * (M * M * v) := by
      have h1 : 2 * M * v = 2 * (M * v) := Int.mul_assoc 2 M v
      rw [h1, ← Int.mul_assoc M 2 (M * v), Int.mul_comm M 2, Int.mul_assoc 2 M (M * v), ← Int.mul_assoc M M v]
    omega
  omega

end GradientFlow
