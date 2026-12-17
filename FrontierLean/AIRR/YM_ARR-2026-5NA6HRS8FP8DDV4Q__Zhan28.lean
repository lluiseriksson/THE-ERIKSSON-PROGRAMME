/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5NA6HRS8FP8DDV4Q/
  Paper: Sharp Spectral Phase Transitions, Two-by-Two Monotonicity, and Determinant Log-Convexity for the Heinz Singular-Value Function
  Source: papers/2026/12/5N/ARR-2026-5NA6HRS8FP8DDV4Q/src/lean/Zhan28.lean (2026-12-17)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Formal Algebraic & Certificate Verification for:
  Complete Spectral Classification of the Heinz Singular-Value Function
  (Xingzhi Zhan's Problem 28)

  Init-only Lean 4.36.0 (zero Mathlib, zero sorry/admit/native_decide).
  Standard axioms <= {propext, Quot.sound}.
-/

namespace Zhan28

/-! ## Section 1: Abstract Noncommutative Ring Identity (Theorem 3 Endpoint t = 3/4) -/

/-- Minimal noncommutative associative ring structure (e.g., M_n(C)). -/
class AssocRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  add_zero : ∀ a : R, add a zero = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

section RingIdentity
variable {R : Type} [AssocRing R]

local infixl:65 " ⊞ " => AssocRing.add
local infixl:70 " ⊠ " => AssocRing.mul
local prefix:75 "⊟" => AssocRing.neg
local notation "𝟎" => AssocRing.zero
local notation "𝟏" => AssocRing.one

private theorem r_zero_add (a : R) : 𝟎 ⊞ a = a := by
  rw [AssocRing.add_comm, AssocRing.add_zero]

private theorem r_neg_add (a : R) : (⊟a) ⊞ a = 𝟎 := by
  rw [AssocRing.add_comm, AssocRing.add_neg]

private theorem r_add_right_cancel {a b c : R} (h : a ⊞ c = b ⊞ c) : a = b := by
  have h1 : (a ⊞ c) ⊞ (⊟c) = (b ⊞ c) ⊞ (⊟c) := congrArg (· ⊞ (⊟c)) h
  rw [AssocRing.add_assoc, AssocRing.add_assoc, AssocRing.add_neg,
      AssocRing.add_zero, AssocRing.add_zero] at h1
  exact h1

private theorem r_mul_zero (a : R) : a ⊠ 𝟎 = 𝟎 := by
  apply r_add_right_cancel (c := a ⊠ 𝟎)
  rw [← AssocRing.left_distrib, AssocRing.add_zero, r_zero_add]

private theorem r_zero_mul (a : R) : 𝟎 ⊠ a = 𝟎 := by
  apply r_add_right_cancel (c := 𝟎 ⊠ a)
  rw [← AssocRing.right_distrib, AssocRing.add_zero, r_zero_add]

private theorem r_mul_neg (a b : R) : a ⊠ (⊟b) = ⊟(a ⊠ b) := by
  apply r_add_right_cancel (c := a ⊠ b)
  rw [← AssocRing.left_distrib, r_neg_add, r_mul_zero, r_neg_add]

private theorem r_neg_mul (a b : R) : (⊟a) ⊠ b = ⊟(a ⊠ b) := by
  apply r_add_right_cancel (c := a ⊠ b)
  rw [← AssocRing.right_distrib, r_neg_add, r_zero_mul, r_neg_add]

private theorem r_neg_neg (a : R) : ⊟(⊟a) = a := by
  apply r_add_right_cancel (c := ⊟a)
  rw [r_neg_add, AssocRing.add_neg]

/--
  Core noncommutative algebraic identity powering Theorem 3 at t = 3/4:
  For ANY elements P, Y of ANY associative ring (in particular, noncommuting
  Hermitian matrices P >= 0 and Y > 0):
    (1 + P + Y)^2 = (P + Y + (-1))^2 + 4 * P + 4 * Y.
-/
theorem noncomm_loewner_endpoint_identity (P Y : R) :
    ((𝟏 ⊞ P) ⊞ Y) ⊠ ((𝟏 ⊞ P) ⊞ Y) =
      (((P ⊞ Y) ⊞ (⊟𝟏)) ⊠ ((P ⊞ Y) ⊞ (⊟𝟏)))
      ⊞ (((P ⊞ P) ⊞ (P ⊞ P)) ⊞ ((Y ⊞ Y) ⊞ (Y ⊞ Y))) := by
  have rearrange : ∀ a b c d : R, (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
    intro a b c d
    rw [AssocRing.add_assoc, ← AssocRing.add_assoc b c d,
        AssocRing.add_comm b c, AssocRing.add_assoc c b d,
        ← AssocRing.add_assoc a c (b ⊞ d)]
  have h1 : (𝟏 ⊞ P) ⊞ Y = 𝟏 ⊞ (P ⊞ Y) := AssocRing.add_assoc 𝟏 P Y
  rw [h1]
  have h2 : (P ⊞ P) ⊞ (Y ⊞ Y) = (P ⊞ Y) ⊞ (P ⊞ Y) := rearrange P P Y Y
  have h4S : ((P ⊞ P) ⊞ (P ⊞ P)) ⊞ ((Y ⊞ Y) ⊞ (Y ⊞ Y)) =
      ((P ⊞ Y) ⊞ (P ⊞ Y)) ⊞ ((P ⊞ Y) ⊞ (P ⊞ Y)) := by
    rw [rearrange (P ⊞ P) (P ⊞ P) (Y ⊞ Y) (Y ⊞ Y), h2]
  rw [h4S]
  generalize P ⊞ Y = S
  have hL : (𝟏 ⊞ S) ⊠ (𝟏 ⊞ S) = (𝟏 ⊞ S) ⊞ (S ⊞ (S ⊠ S)) := by
    rw [AssocRing.right_distrib, AssocRing.left_distrib, AssocRing.left_distrib,
        AssocRing.one_mul, AssocRing.one_mul, AssocRing.mul_one]
  have hR1 : (S ⊞ (⊟𝟏)) ⊠ (S ⊞ (⊟𝟏)) = ((S ⊠ S) ⊞ (⊟S)) ⊞ ((⊟S) ⊞ 𝟏) := by
    rw [AssocRing.right_distrib, AssocRing.left_distrib, AssocRing.left_distrib,
        r_mul_neg, AssocRing.mul_one, r_neg_mul, AssocRing.one_mul,
        r_mul_neg, r_neg_mul, AssocRing.one_mul, r_neg_neg]
  rw [hL, hR1]
  have hA : ((S ⊠ S) ⊞ (⊟S)) ⊞ ((⊟S) ⊞ 𝟏) = ((S ⊠ S) ⊞ 𝟏) ⊞ ((⊟S) ⊞ (⊟S)) := by
    rw [AssocRing.add_comm (⊟S) 𝟏, rearrange (S ⊠ S) (⊟S) 𝟏 (⊟S)]
  have hcancel : (((S ⊠ S) ⊞ (⊟S)) ⊞ ((⊟S) ⊞ 𝟏)) ⊞ ((S ⊞ S) ⊞ (S ⊞ S))
      = (((S ⊠ S) ⊞ 𝟏) ⊞ (((⊟S) ⊞ S) ⊞ ((⊟S) ⊞ S))) ⊞ (S ⊞ S) := by
    rw [hA, ← AssocRing.add_assoc (((S ⊠ S) ⊞ 𝟏) ⊞ ((⊟S) ⊞ (⊟S))) (S ⊞ S) (S ⊞ S),
        AssocRing.add_assoc ((S ⊠ S) ⊞ 𝟏) ((⊟S) ⊞ (⊟S)) (S ⊞ S),
        rearrange (⊟S) (⊟S) S S]
  rw [hcancel, r_neg_add, AssocRing.add_zero, AssocRing.add_zero]
  rw [rearrange (S ⊠ S) 𝟏 S S, AssocRing.add_comm (S ⊠ S) S,
      AssocRing.add_comm (S ⊞ (S ⊠ S)) (𝟏 ⊞ S)]

end RingIdentity

/-! ## Section 2: Exact Ordered-Ring Lemmas for Polynomial Root Separation & Algebraic Proofs -/

/-- Minimal linearly ordered commutative ring axioms (satisfied by Int, Rat, and Real). -/
class LinOrdCommRing (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  lt : K → K → Prop
  le : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  add_zero : ∀ a : K, add a zero = a
  add_neg : ∀ a : K, add a (neg a) = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  le_iff_lt_or_eq : ∀ a b : K, le a b ↔ lt a b ∨ a = b
  lt_irrefl : ∀ a : K, ¬ lt a a
  lt_trans : ∀ a b c : K, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : K, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c : K, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : K, lt zero a → lt zero b → lt zero (mul a b)

section OrderedRingLemmas
variable {K : Type} [LinOrdCommRing K]

local infixl:65 " +₀ " => LinOrdCommRing.add
local infixl:70 " *₀ " => LinOrdCommRing.mul
local prefix:75 "-₀" => LinOrdCommRing.neg
local notation "z₀" => LinOrdCommRing.zero
local notation "o₀" => LinOrdCommRing.one
local infix:50 " <₀ " => LinOrdCommRing.lt
local infix:50 " ≤₀ " => LinOrdCommRing.le

private def sub₀ (a b : K) : K := a +₀ (-₀b)
local infixl:65 " -₀ " => sub₀

private theorem zero_add₀ (a : K) : z₀ +₀ a = a := by
  rw [LinOrdCommRing.add_comm, LinOrdCommRing.add_zero]

private theorem neg_add₀ (a : K) : (-₀a) +₀ a = z₀ := by
  rw [LinOrdCommRing.add_comm, LinOrdCommRing.add_neg]

private theorem add_right_cancel₀ {a b c : K} (h : a +₀ c = b +₀ c) : a = b := by
  have h1 : (a +₀ c) +₀ (-₀c) = (b +₀ c) +₀ (-₀c) := congrArg (· +₀ (-₀c)) h
  rw [LinOrdCommRing.add_assoc, LinOrdCommRing.add_assoc, LinOrdCommRing.add_neg,
      LinOrdCommRing.add_zero, LinOrdCommRing.add_zero] at h1
  exact h1

private theorem mul_zero₀ (a : K) : a *₀ z₀ = z₀ := by
  apply add_right_cancel₀ (c := a *₀ z₀)
  rw [← LinOrdCommRing.left_distrib, LinOrdCommRing.add_zero, zero_add₀]

private theorem zero_mul₀ (a : K) : z₀ *₀ a = z₀ := by
  rw [LinOrdCommRing.mul_comm, mul_zero₀]

private theorem mul_neg₀ (a b : K) : a *₀ (-₀b) = -₀(a *₀ b) := by
  apply add_right_cancel₀ (c := a *₀ b)
  rw [← LinOrdCommRing.left_distrib, neg_add₀, mul_zero₀, neg_add₀]

private theorem neg_mul₀ (a b : K) : (-₀a) *₀ b = -₀(a *₀ b) := by
  rw [LinOrdCommRing.mul_comm, mul_neg₀, LinOrdCommRing.mul_comm]

private theorem neg_neg₀ (a : K) : -₀(-₀a) = a := by
  apply add_right_cancel₀ (c := -₀a)
  rw [neg_add₀, LinOrdCommRing.add_neg]

private theorem sub_self₀ (a : K) : a -₀ a = z₀ :=
  LinOrdCommRing.add_neg a

private theorem sub_pos₀ {a b : K} (h : b <₀ a) : z₀ <₀ (a -₀ b) := by
  have h1 := LinOrdCommRing.add_lt_add_left b a (-₀b) h
  rw [neg_add₀, LinOrdCommRing.add_comm (-₀b) a] at h1
  exact h1

private theorem sub_neg₀ {a b : K} (h : a <₀ b) : (a -₀ b) <₀ z₀ := by
  have h1 := LinOrdCommRing.add_lt_add_left a b (-₀b) h
  rw [neg_add₀, LinOrdCommRing.add_comm (-₀b) a] at h1
  exact h1

private theorem neg_pos_of_neg₀ {a : K} (h : a <₀ z₀) : z₀ <₀ (-₀a) := by
  have h1 := LinOrdCommRing.add_lt_add_left a z₀ (-₀a) h
  rw [neg_add₀, LinOrdCommRing.add_zero] at h1
  exact h1

private theorem neg_neg_of_pos₀ {a : K} (h : z₀ <₀ a) : (-₀a) <₀ z₀ := by
  have h1 := LinOrdCommRing.add_lt_add_left z₀ a (-₀a) h
  rw [LinOrdCommRing.add_zero, neg_add₀] at h1
  exact h1

private theorem lt_asymm₀ {a b : K} (h1 : a <₀ b) (h2 : b <₀ a) : False :=
  LinOrdCommRing.lt_irrefl a (LinOrdCommRing.lt_trans a b a h1 h2)

private theorem le_trans₀ {a b c : K} (h1 : a ≤₀ b) (h2 : b ≤₀ c) : a ≤₀ c := by
  rw [LinOrdCommRing.le_iff_lt_or_eq] at h1 h2 ⊢
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (LinOrdCommRing.lt_trans a b c h1 h2)
    · exact Or.inl h1
  · exact h2

private theorem lt_of_le_of_lt₀ {a b c : K} (h1 : a ≤₀ b) (h2 : b <₀ c) : a <₀ c := by
  rw [LinOrdCommRing.le_iff_lt_or_eq] at h1
  rcases h1 with h1 | rfl
  · exact LinOrdCommRing.lt_trans a b c h1 h2
  · exact h2

private theorem lt_of_lt_of_le₀ {a b c : K} (h1 : a <₀ b) (h2 : b ≤₀ c) : a <₀ c := by
  rw [LinOrdCommRing.le_iff_lt_or_eq] at h2
  rcases h2 with h2 | rfl
  · exact LinOrdCommRing.lt_trans a b c h1 h2
  · exact h1

private theorem mul_neg_neg₀ {a b : K} (ha : a <₀ z₀) (hb : b <₀ z₀) : z₀ <₀ (a *₀ b) := by
  have h := LinOrdCommRing.mul_pos (-₀a) (-₀b) (neg_pos_of_neg₀ ha) (neg_pos_of_neg₀ hb)
  rw [neg_mul₀, mul_neg₀, neg_neg₀] at h
  exact h

private theorem mul_pos_neg₀ {a b : K} (ha : z₀ <₀ a) (hb : b <₀ z₀) : (a *₀ b) <₀ z₀ := by
  have h := LinOrdCommRing.mul_pos a (-₀b) ha (neg_pos_of_neg₀ hb)
  rw [mul_neg₀] at h
  have h2 := neg_neg_of_pos₀ h
  rw [neg_neg₀] at h2
  exact h2

private theorem mul_neg_pos₀ {a b : K} (ha : a <₀ z₀) (hb : z₀ <₀ b) : (a *₀ b) <₀ z₀ := by
  rw [LinOrdCommRing.mul_comm]
  exact mul_pos_neg₀ hb ha

/-- Monic quadratic root separation: if q(u) = (u - l1)*(u - l2) < 0 with l2 <= l1, then l2 < u < l1. -/
theorem quad_root_lt_of_neg {l1 l2 u : K} (hle : l2 ≤₀ l1)
    (hneg : (u -₀ l1) *₀ (u -₀ l2) <₀ z₀) : l2 <₀ u ∧ u <₀ l1 := by
  constructor
  · rcases LinOrdCommRing.lt_trichotomy l2 u with h | heq | h
    · exact h
    · exfalso
      rw [heq, sub_self₀, mul_zero₀] at hneg
      exact LinOrdCommRing.lt_irrefl z₀ hneg
    · exfalso
      have hu1 : u <₀ l1 := lt_of_lt_of_le₀ h hle
      have hp : z₀ <₀ (u -₀ l1) *₀ (u -₀ l2) := mul_neg_neg₀ (sub_neg₀ hu1) (sub_neg₀ h)
      exact lt_asymm₀ hneg hp
  · rcases LinOrdCommRing.lt_trichotomy u l1 with h | heq | h
    · exact h
    · exfalso
      rw [heq, sub_self₀, zero_mul₀] at hneg
      exact LinOrdCommRing.lt_irrefl z₀ hneg
    · exfalso
      have hu2 : l2 <₀ u := lt_of_le_of_lt₀ hle h
      have hp : z₀ <₀ (u -₀ l1) *₀ (u -₀ l2) := LinOrdCommRing.mul_pos _ _ (sub_pos₀ h) (sub_pos₀ hu2)
      exact lt_asymm₀ hneg hp

/-- Monic quadratic lower bound: if (l - l1)*(l - l2) > 0 and l + l < l1 + l2, then l < l2 (and symmetrically l < l1). -/
theorem quad_root_gt_of_pos {l1 l2 l : K}
    (hpos : z₀ <₀ (l -₀ l1) *₀ (l -₀ l2)) (hmid : l +₀ l <₀ l1 +₀ l2) : l <₀ l2 := by
  rcases LinOrdCommRing.lt_trichotomy l l2 with h | heq | h
  · exact h
  · exfalso
    rw [heq, sub_self₀, mul_zero₀] at hpos
    exact LinOrdCommRing.lt_irrefl z₀ hpos
  · exfalso
    rcases LinOrdCommRing.lt_trichotomy l l1 with hl1 | heq | hl1
    · have hn : (l -₀ l1) *₀ (l -₀ l2) <₀ z₀ := mul_neg_pos₀ (sub_neg₀ hl1) (sub_pos₀ h)
      exact lt_asymm₀ hpos hn
    · rw [heq, sub_self₀, zero_mul₀] at hpos
      exact LinOrdCommRing.lt_irrefl z₀ hpos
    · have s1 : l1 +₀ l2 <₀ l1 +₀ l := LinOrdCommRing.add_lt_add_left l2 l l1 h
      have s2 : l1 +₀ l <₀ l +₀ l := by
        rw [LinOrdCommRing.add_comm l1 l]
        exact LinOrdCommRing.add_lt_add_left l1 l l hl1
      exact lt_asymm₀ hmid (LinOrdCommRing.lt_trans _ _ _ s1 s2)

/--
  Monic cubic root-bracketing theorem (used for W3 and W4):
  If p(x) = (x - l1)*(x - l2)*(x - l3) with l3 <= l2 <= l1, and a < b satisfy
    p(a) > 0  and  p(b) < 0,
  then NECESSARILY l3 < a < l2 < b < l1!
-/
theorem cubic_bracket_from_pos_neg {l1 l2 l3 a b : K}
    (h32 : l3 ≤₀ l2) (h21 : l2 ≤₀ l1) (hab : a <₀ b)
    (hpa : z₀ <₀ ((a -₀ l1) *₀ (a -₀ l2)) *₀ (a -₀ l3))
    (hpb : ((b -₀ l1) *₀ (b -₀ l2)) *₀ (b -₀ l3) <₀ z₀) :
    l3 <₀ a ∧ a <₀ l2 ∧ l2 <₀ b ∧ b <₀ l1 := by
  have h31 : l3 ≤₀ l1 := le_trans₀ h32 h21
  have h_l3_a : l3 <₀ a := by
    rcases LinOrdCommRing.lt_trichotomy l3 a with h | heq | h
    · exact h
    · exfalso
      rw [heq, sub_self₀, mul_zero₀] at hpa
      exact LinOrdCommRing.lt_irrefl z₀ hpa
    · exfalso
      have ha2 : a <₀ l2 := lt_of_lt_of_le₀ h h32
      have ha1 : a <₀ l1 := lt_of_lt_of_le₀ h h31
      have h12 : z₀ <₀ (a -₀ l1) *₀ (a -₀ l2) := mul_neg_neg₀ (sub_neg₀ ha1) (sub_neg₀ ha2)
      have hn : ((a -₀ l1) *₀ (a -₀ l2)) *₀ (a -₀ l3) <₀ z₀ := mul_pos_neg₀ h12 (sub_neg₀ h)
      exact lt_asymm₀ hpa hn
  have h_b_l1 : b <₀ l1 := by
    rcases LinOrdCommRing.lt_trichotomy b l1 with h | heq | h
    · exact h
    · exfalso
      rw [heq, sub_self₀, zero_mul₀, zero_mul₀] at hpb
      exact LinOrdCommRing.lt_irrefl z₀ hpb
    · exfalso
      have hb2 : l2 <₀ b := lt_of_le_of_lt₀ h21 h
      have hb3 : l3 <₀ b := lt_of_le_of_lt₀ h31 h
      have h12 : z₀ <₀ (b -₀ l1) *₀ (b -₀ l2) := LinOrdCommRing.mul_pos _ _ (sub_pos₀ h) (sub_pos₀ hb2)
      have hp : z₀ <₀ ((b -₀ l1) *₀ (b -₀ l2)) *₀ (b -₀ l3) := LinOrdCommRing.mul_pos _ _ h12 (sub_pos₀ hb3)
      exact lt_asymm₀ hpb hp
  have h_a_l1 : a <₀ l1 := LinOrdCommRing.lt_trans a b l1 hab h_b_l1
  have h_a_l2 : a <₀ l2 := by
    rcases LinOrdCommRing.lt_trichotomy a l2 with h | heq | h
    · exact h
    · exfalso
      rw [heq, sub_self₀, mul_zero₀, zero_mul₀] at hpa
      exact LinOrdCommRing.lt_irrefl z₀ hpa
    · exfalso
      have h12 : (a -₀ l1) *₀ (a -₀ l2) <₀ z₀ := mul_neg_pos₀ (sub_neg₀ h_a_l1) (sub_pos₀ h)
      have hn : ((a -₀ l1) *₀ (a -₀ l2)) *₀ (a -₀ l3) <₀ z₀ := mul_neg_pos₀ h12 (sub_pos₀ h_l3_a)
      exact lt_asymm₀ hpa hn
  have h_l3_b : l3 <₀ b := LinOrdCommRing.lt_trans l3 a b h_l3_a hab
  have h_l2_b : l2 <₀ b := by
    rcases LinOrdCommRing.lt_trichotomy l2 b with h | heq | h
    · exact h
    · exfalso
      rw [heq, sub_self₀, mul_zero₀, zero_mul₀] at hpb
      exact LinOrdCommRing.lt_irrefl z₀ hpb
    · exfalso
      have h12 : z₀ <₀ (b -₀ l1) *₀ (b -₀ l2) := mul_neg_neg₀ (sub_neg₀ h_b_l1) (sub_neg₀ h)
      have hp : z₀ <₀ ((b -₀ l1) *₀ (b -₀ l2)) *₀ (b -₀ l3) := LinOrdCommRing.mul_pos _ _ h12 (sub_pos₀ h_l3_b)
      exact lt_asymm₀ hpb hp
  exact ⟨h_l3_a, h_a_l2, h_l2_b, h_b_l1⟩

/--
  Lower bound on smallest cubic root l3:
  If l3 < a < l2 <= l1 and x0 < a satisfies p(x0) < 0, then x0 < l3!
-/
theorem cubic_l3_gt_of_neg {l1 l2 l3 a x0 : K}
    (h_l3_a : l3 <₀ a) (h_a_l2 : a <₀ l2) (h21 : l2 ≤₀ l1) (hx0a : x0 <₀ a)
    (hpx0 : ((x0 -₀ l1) *₀ (x0 -₀ l2)) *₀ (x0 -₀ l3) <₀ z₀) : x0 <₀ l3 := by
  have _ := h_l3_a
  have hx02 : x0 <₀ l2 := LinOrdCommRing.lt_trans x0 a l2 hx0a h_a_l2
  have hx01 : x0 <₀ l1 := lt_of_lt_of_le₀ hx02 h21
  have h12 : z₀ <₀ (x0 -₀ l1) *₀ (x0 -₀ l2) := mul_neg_neg₀ (sub_neg₀ hx01) (sub_neg₀ hx02)
  rcases LinOrdCommRing.lt_trichotomy x0 l3 with h | heq | h
  · exact h
  · exfalso
    rw [heq, sub_self₀, mul_zero₀] at hpx0
    exact LinOrdCommRing.lt_irrefl z₀ hpx0
  · exfalso
    have hp : z₀ <₀ ((x0 -₀ l1) *₀ (x0 -₀ l2)) *₀ (x0 -₀ l3) := LinOrdCommRing.mul_pos _ _ h12 (sub_pos₀ h)
    exact lt_asymm₀ hpx0 hp

/--
  Theorem 2 spectral-projection sign lemma (Case (1, 0)):
  If 0 <= ck11v21 <= sk12v22, k12 > 0, d11 >= 0, and d11*k12 <= d12*k11,
  then (d12*k11)*sk12v22 - (d11*k12)*ck11v21 >= 0.
-/
theorem thm2_case10_sign {sk12v22 ck11v21 d12 d11 k11 k12 : K}
    (hv1 : z₀ ≤₀ ck11v21) (hv : ck11v21 ≤₀ sk12v22)
    (hk12 : z₀ <₀ k12) (hd11 : z₀ ≤₀ d11) (hd : d11 *₀ k12 ≤₀ d12 *₀ k11) :
    z₀ ≤₀ (d12 *₀ k11) *₀ sk12v22 -₀ (d11 *₀ k12) *₀ ck11v21 := by
  have h_le_mul : ∀ {x y z : K}, x ≤₀ y → z₀ ≤₀ z → x *₀ z ≤₀ y *₀ z := by
    intro x y z hxy hz
    rw [LinOrdCommRing.le_iff_lt_or_eq] at hxy hz ⊢
    rcases hxy with hxy | rfl
    · rcases hz with hz | rfl
      · left
        have hp := LinOrdCommRing.mul_pos (y -₀ x) z (sub_pos₀ hxy) hz
        have hexp : (y -₀ x) *₀ z = y *₀ z -₀ x *₀ z := by
          unfold sub₀
          rw [LinOrdCommRing.mul_comm, LinOrdCommRing.left_distrib,
              LinOrdCommRing.mul_comm z y, LinOrdCommRing.mul_comm z (-₀x), neg_mul₀]
        rw [hexp] at hp
        have h2 := LinOrdCommRing.add_lt_add_left z₀ (y *₀ z -₀ x *₀ z) (x *₀ z) hp
        rw [LinOrdCommRing.add_zero] at h2
        unfold sub₀ at h2
        rw [LinOrdCommRing.add_comm (x *₀ z) (y *₀ z +₀ (-₀(x *₀ z))),
            LinOrdCommRing.add_assoc, neg_add₀, LinOrdCommRing.add_zero] at h2
        exact h2
      · right; rw [mul_zero₀, mul_zero₀]
    · right; rfl
  have hsk_nn : z₀ ≤₀ sk12v22 := le_trans₀ hv1 hv
  have step1 : (d11 *₀ k12) *₀ sk12v22 ≤₀ (d12 *₀ k11) *₀ sk12v22 := h_le_mul hd hsk_nn
  have hd11k12_nn : z₀ ≤₀ d11 *₀ k12 := by
    rw [LinOrdCommRing.le_iff_lt_or_eq] at hd11 ⊢
    rcases hd11 with h | rfl
    · exact Or.inl (LinOrdCommRing.mul_pos d11 k12 h hk12)
    · exact Or.inr (zero_mul₀ k12).symm
  have step2 : (d11 *₀ k12) *₀ ck11v21 ≤₀ (d11 *₀ k12) *₀ sk12v22 := by
    rw [LinOrdCommRing.mul_comm (d11 *₀ k12) ck11v21, LinOrdCommRing.mul_comm (d11 *₀ k12) sk12v22]
    exact h_le_mul hv hd11k12_nn
  have step12 : (d11 *₀ k12) *₀ ck11v21 ≤₀ (d12 *₀ k11) *₀ sk12v22 := le_trans₀ step2 step1
  rw [LinOrdCommRing.le_iff_lt_or_eq] at step12 ⊢
  rcases step12 with h | heq
  · exact Or.inl (sub_pos₀ h)
  · right; unfold sub₀; rw [heq, LinOrdCommRing.add_neg]

end OrderedRingLemmas

/-! ## Section 3: Exact Integer-Scaled Certificates for Witnesses W1, W2, W3, W4 -/

/-- Witness W1 (Theorem 2, n=2 non-convexity & non-log-convexity):
    Q25 = [[24, -7], [7, 24]] / 25, a = (16, 1), b = (16, 256). -/
theorem W1_Q25_orth :
    24 * 24 + 7 * 7 = 625 ∧ 24 * (-7) + 7 * 24 = 0 := by decide

private def quadInt (T625 D625 x : Int) : Int :=
  390625 * x * x - 625 * T625 * x + D625 * D625

/-- W1 exact Hadamard matrix traces & determinants verified from (a^{1/4}, b^{1/4}) = ((2,1), (2,4)). -/
theorem W1_matrices_exact :
    let w_h00 : Int := 24 * 32; let w_h01 : Int := -7 * 128
    let w_h10 : Int := 7 * 8;   let w_h11 : Int := 24 * 32
    let w_300 : Int := 24 * 32; let w_301 : Int := -7 * 160
    let w_310 : Int := 7 * 10;  let w_311 : Int := 24 * 68
    let w_100 : Int := 24 * 32; let w_101 : Int := -7 * 272
    let w_110 : Int := 7 * 17;  let w_111 : Int := 24 * 257
    (w_h00 * w_h00 + w_h01 * w_h01 + w_h10 * w_h10 + w_h11 * w_h11 = 1985600 ∧
     w_h00 * w_h11 - w_h01 * w_h10 = 640000) ∧
    (w_300 * w_300 + w_301 * w_301 + w_310 * w_310 + w_311 * w_311 = 4512548 ∧
     w_300 * w_311 - w_301 * w_310 = 1331776) ∧
    (w_100 * w_100 + w_101 * w_101 + w_110 * w_110 + w_111 * w_111 = 42273425 ∧
     w_100 * w_111 - w_101 * w_110 = 4963600) := by decide

/-- W1 exact root-bracketing inequalities:
    s2(W(1/2)) < 20, s2(W(3/4)) > 26, s2(W(1)) < 31,
    refuting BOTH convexity (2*26 > 20 + 31) AND log-convexity (26^2 > 20 * 31). -/
theorem W1_convexity_and_logconvexity_refutation :
    quadInt 1985600 640000 400 < 0 ∧
    quadInt 4512548 1331776 676 > 0 ∧ 2 * 676 * 625 < 4512548 ∧
    quadInt 42273425 4963600 961 < 0 ∧
    (2 * 26 > 20 + 31) ∧ (26 * 26 > 20 * 31) := by decide

/-- Witness W2 (Theorem 2, n=2 failure of monotonicity outside [0, 1] at t = 2 vs t = 3):
    Q61 = [[11, -60], [60, 11]] / 61, a = (16, 1), b = (8, 32). -/
theorem W2_Q61_orth :
    11 * 11 + 60 * 60 = 3721 ∧ 11 * (-60) + 60 * 11 = 0 := by decide

/-- W2 exact integer root separation at tau = 25: s2(W(3)) < 25 < s2(W(2)). -/
theorem W2_nonmonotonicity_outside_unit_interval :
    let S : Int := 62464
    let S2 : Int := S * S
    let a00 : Int := 11 * (36 * 1024);    let a01 : Int := -60 * (72 * 1024)
    let a10 : Int := 60 * (513 * 128);    let a11 : Int := 11 * (32769 * 32)
    let T2 : Int := a00*a00 + a01*a01 + a10*a10 + a11*a11
    let D2 : Int := a00*a11 - a01*a10
    let b00 : Int := 11 * (66 * 1024);    let b01 : Int := -60 * (132 * 1024)
    let b10 : Int := 60 * (32769 * 16);   let b11 : Int := 11 * 33554433
    let T3 : Int := b00*b00 + b01*b01 + b10*b10 + b11*b11
    let D3 : Int := b00*b11 - b01*b10
    let x : Int := 625 * S2
    (2 * x < T2 ∧ x * x - T2 * x + D2 * D2 > 0) ∧
    (x * x - T3 * x + D3 * D3 < 0) := by decide

private def M3 := (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)

private def gram3 (W : M3) : M3 :=
  let ((a00, a01, a02), (a10, a11, a12), (a20, a21, a22)) := W
  ((a00*a00 + a10*a10 + a20*a20, a00*a01 + a10*a11 + a20*a21, a00*a02 + a10*a12 + a20*a22),
   (a01*a00 + a11*a10 + a21*a20, a01*a01 + a11*a11 + a21*a21, a01*a02 + a11*a12 + a21*a22),
   (a02*a00 + a12*a10 + a22*a20, a02*a01 + a12*a11 + a22*a21, a02*a02 + a12*a12 + a22*a22))

private def cp3 (G : M3) : Int × Int × Int :=
  let ((g00, g01, g02), (g10, g11, g12), (g20, g21, g22)) := G
  let e1 := g00 + g11 + g22
  let e2 := (g00*g11 - g01*g10) + (g00*g22 - g02*g20) + (g11*g22 - g12*g21)
  let e3 := g00*(g11*g22 - g12*g21) - g01*(g10*g22 - g12*g20) + g02*(g10*g21 - g11*g20)
  (e1, e2, e3)

private def sylvesterPD3 (G : M3) : Bool :=
  let ((g00, g01, g02), (g10, g11, g12), (g20, g21, g22)) := G
  let m1 := g00
  let m2 := g00*g11 - g01*g10
  let m3 := g00*(g11*g22 - g12*g21) - g01*(g10*g22 - g12*g20) + g02*(g10*g21 - g11*g20)
  decide (m1 > 0 ∧ m2 > 0 ∧ m3 > 0)

private def evalCP3Scaled (G : M3) (S p q : Int) : Int :=
  let (e1, e2, e3) := cp3 G
  let x := S * S * p
  x * x * x - e1 * q * x * x + e2 * q * q * x - e3 * q * q * q

/-- Witness W3 (Theorems 1 & 4, n=3, j=2 and 2-compound s1*s2 failure at t = 3/4):
    Q_half = [[2, 1, 2], [1, 2, -2], [-2, 2, 1]] / 3, a = b = (81, 1, 1/256). -/
theorem W3_Qhalf_orth :
    (2*2 + 1*1 + 2*2 = 9 ∧ 1*1 + 2*2 + (-2)*(-2) = 9 ∧ (-2)*(-2) + 2*2 + 1*1 = 9) ∧
    (2*1 + 1*2 + 2*(-2) = 0 ∧ 2*(-2) + 1*2 + 2*1 = 0 ∧ 1*(-2) + 2*2 + (-2)*1 = 0) := by decide

private def W3_half_384 : M3 :=
  ((2 * 20736, 1 * 2304, 2 * 144),
   (1 * 2304,  2 * 256,  (-2) * 16),
   ((-2) * 144, 2 * 16,  1 * 1))

private def W3_34_384 : M3 :=
  ((2 * 20736, 1 * 3840, 2 * 870),
   (1 * 3840,  2 * 256,  (-2) * 34),
   ((-2) * 870, 2 * 34,  1 * 1))

/-- W3 exact Sylvester positive definiteness and cubic root separation certifying BOTH:
    (a) s2(W(3/4))^2 < 4/5 < 1 < s2(W(1/2))^2, AND
    (b) (s1*s2)(W(3/4))^2 < e3_34 / (1/4) < e3_half / (3/5000) < (s1*s2)(W(1/2))^2. -/
theorem W3_j2_and_compound2_refutation :
    let Gh := gram3 W3_half_384
    let Gt := gram3 W3_34_384
    let S : Int := 384
    let (_, _, e3h) := cp3 Gh
    let (_, _, e3t) := cp3 Gt
    sylvesterPD3 Gh = true ∧ sylvesterPD3 Gt = true ∧
    evalCP3Scaled Gh S 3 5000 > 0 ∧
    evalCP3Scaled Gh S 1 1 > 0 ∧
    evalCP3Scaled Gh S 2 1 < 0 ∧
    evalCP3Scaled Gt S 1 4 < 0 ∧
    evalCP3Scaled Gt S 1 2 > 0 ∧
    evalCP3Scaled Gt S 4 5 < 0 ∧
    12 * e3t < 5000 * e3h := by decide

/-- Witness W4 (Theorem 3, n=3, j=3 smallest singular-value failure at t = 5/8 in (1/2, 3/4)):
    Q_rat = [[16, 12, 15], [12, 9, -20], [15, -20, 0]] / 25, a = b = (256, 1, 1/256). -/
theorem W4_Qrat_orth :
    (16*16 + 12*12 + 15*15 = 625 ∧ 12*12 + 9*9 + (-20)*(-20) = 625 ∧ 15*15 + (-20)*(-20) = 625) ∧
    (16*12 + 12*9 + 15*(-20) = 0 ∧ 16*15 + 12*(-20) = 0 ∧ 12*15 + 9*(-20) = 0) := by decide

private def W4_half_6400 : M3 :=
  ((16 * 131072, 12 * 8192,  15 * 512),
   (12 * 8192,   9 * 512,    (-20) * 32),
   (15 * 512,    (-20) * 32, 0))

private def W4_58_6400 : M3 :=
  ((16 * 131072, 12 * 10240, 15 * 1088),
   (12 * 10240,  9 * 512,    (-20) * 40),
   (15 * 1088,   (-20) * 40, 0))

/-- W4 exact Sylvester positive definiteness and cubic root separation certifying:
    s3(W(5/8))^2 < 1/50 < s3(W(1/2))^2. -/
theorem W4_j3_inner_regime_refutation :
    let Gh := gram3 W4_half_6400
    let Gt := gram3 W4_58_6400
    let S : Int := 6400
    sylvesterPD3 Gh = true ∧ sylvesterPD3 Gt = true ∧
    evalCP3Scaled Gh S 1 50 < 0 ∧
    evalCP3Scaled Gh S 3 125 > 0 ∧
    evalCP3Scaled Gh S 1 1 < 0 ∧
    evalCP3Scaled Gt S 1 50 > 0 ∧
    evalCP3Scaled Gt S 1 1 < 0 := by decide

/-! ## Section 4: Algebraic Skeletons for Theorems 3 & 5 (Cramer Identity & Curvature Rigidity) -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hm
    exact hm

/-- Exact Cramer determinant identity powering Theorem 3's Q_bot collapse:
    4 * (a * b) - (a + b)^2 = -(a - b)^2. -/
theorem thm3_cramer_det_identity (a b : Int) :
    4 * (a * b) - (a + b) * (a + b) = -((a - b) * (a - b)) := by
  have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_assoc, Int.add_assoc, Int.add_assoc]
  have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [h1, h2, Int.mul_comm b a]
  omega

/-- Exact j=1 Cauchy-Schwarz curvature nonnegativity skeleton (Theorem 5):
    s1 * (a^2 + b^2) - 2 * s1 * (a * b) = s1 * (a - b)^2 >= 0 for s1 >= 0. -/
theorem thm5_j1_curvature_nonneg (s1 a b : Int) (hs : 0 ≤ s1) :
    0 ≤ s1 * (a * a + b * b) - 2 * s1 * (a * b) := by
  have h1 : s1 * (a * a + b * b) - 2 * s1 * (a * b) = s1 * ((a - b) * (a - b)) := by
    have hsq : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    have hdiff : a * a + b * b - 2 * (a * b) = (a - b) * (a - b) := by
      rw [hsq, Int.mul_comm b a]
      omega
    have h2 : 2 * s1 * (a * b) = s1 * (2 * (a * b)) := by
      rw [Int.mul_comm 2 s1, Int.mul_assoc]
    rw [h2, ← Int.mul_sub, hdiff]
  rw [h1]
  exact Int.mul_nonneg hs (int_sq_nonneg (a - b))

/-- Exact n=2 sign-rigidity curvature nonnegativity skeleton (Theorem 5):
    If s1 >= 0, s2 >= 0, and c1 * d1 <= 0, then
    s2 * (c2 - d2)^2 + s2 * (c1^2 + d1^2) - 2 * s1 * (c1 * d1) >= 0. -/
theorem thm5_n2_sign_rigidity_nonneg (s1 s2 c1 d1 c2 d2 : Int)
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hcd : c1 * d1 ≤ 0) :
    0 ≤ s2 * ((c2 - d2) * (c2 - d2)) + s2 * (c1 * c1 + d1 * d1) - 2 * s1 * (c1 * d1) := by
  have t1 : 0 ≤ s2 * ((c2 - d2) * (c2 - d2)) :=
    Int.mul_nonneg hs2 (int_sq_nonneg (c2 - d2))
  have t2 : 0 ≤ s2 * (c1 * c1 + d1 * d1) :=
    Int.mul_nonneg hs2 (Int.add_nonneg (int_sq_nonneg c1) (int_sq_nonneg d1))
  have t3 : 0 ≤ -(2 * s1 * (c1 * d1)) := by
    have h2s : 0 ≤ 2 * s1 := by omega
    have hneg : 0 ≤ -(c1 * d1) := by omega
    have hm : 0 ≤ (2 * s1) * (-(c1 * d1)) := Int.mul_nonneg h2s hneg
    rw [Int.mul_neg] at hm
    exact hm
  omega

end Zhan28
