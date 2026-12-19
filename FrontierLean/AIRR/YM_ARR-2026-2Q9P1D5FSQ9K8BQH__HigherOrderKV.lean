/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2Q9P1D5FSQ9K8BQH/
  Paper: Sharp Higher-Order Katkova-Vishnyakova Criteria for Total Positivity via Gauge-Renormalized Octahedron Recurrences
  Source: papers/2026/12/2Q/ARR-2026-2Q9P1D5FSQ9K8BQH/src/lean/HigherOrderKV.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  HigherOrderKV.lean
  Pure Init-only Lean 4.36.0 formalization of the algebraic core of:
  "Sharp Higher-Order Katkova-Vishnyakova Criteria for Total Positivity
   via Gauge-Renormalized Octahedron Recurrences" (Lluis Eriksson, 2026)

  Axioms used: strictly subset of {propext, Quot.sound}
  (zero placeholder tactics, zero classical choice, zero native evaluation).
-/

namespace HigherOrderKV

/-! ## Section 1: Abstract Linearly Ordered Fields (`OrderedField`) -/

/-- Standard axioms of a linearly ordered field.
    Every theorem proved over `[OrderedField F]` instantiates directly over `R`
    (at irrational Chebyshev constants `c = 2 cos(pi / (L + 1))`, irrational `U_m`,
    and arbitrary real positive gauge factors `(R^{(k-2)})^{\tilde\alpha}`),
    as well as over `Q` (constructed below as `RatQ` to certify consistency). -/
class OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  lt : F → F → Prop
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  lt_trans : ∀ {a b c : F}, lt a b → lt b c → lt a c
  lt_irrefl : ∀ a : F, ¬ lt a a
  lt_trichotomy : ∀ a b : F, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ {a b : F}, lt a b → ∀ c : F, lt (add c a) (add c b)
  mul_pos : ∀ {a b : F}, lt zero a → lt zero b → lt zero (mul a b)

namespace OF

variable {F : Type} [OrderedField F]

def sub (a b : F) : F := OrderedField.add a (OrderedField.neg b)
def div (a b : F) : F := OrderedField.mul a (OrderedField.inv b)
def sq (a : F) : F := OrderedField.mul a a
def le (a b : F) : Prop := OrderedField.lt a b ∨ a = b

local infixl:65 " +ₒ " => OrderedField.add
local infixl:65 " -ₒ " => sub
local infixl:70 " *ₒ " => OrderedField.mul
local infixl:70 " /ₒ " => div
local prefix:75 "-ₒ" => OrderedField.neg
local infix:50 " <ₒ " => OrderedField.lt
local infix:50 " ≤ₒ " => le
local notation "zeroF" => OrderedField.zero
local notation "oneF" => OrderedField.one

theorem add_zero (a : F) : a +ₒ zeroF = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem add_right_neg (a : F) : a +ₒ (-ₒa) = zeroF := by
  rw [OrderedField.add_comm, OrderedField.add_left_neg]

theorem add_left_cancel {a b c : F} (h : c +ₒ a = c +ₒ b) : a = b := by
  have h1 : (-ₒc) +ₒ (c +ₒ a) = (-ₒc) +ₒ (c +ₒ b) := congrArg (OrderedField.add (-ₒc)) h
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc, OrderedField.add_left_neg,
      OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : a +ₒ c = b +ₒ c) : a = b := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : F} (h : a +ₒ b = zeroF) : -ₒa = b := by
  apply add_left_cancel (c := a)
  rw [add_right_neg, h]

theorem neg_zero : (-ₒ(zeroF : F)) = zeroF :=
  neg_eq_of_add_eq_zero (add_zero zeroF)

theorem neg_neg (a : F) : -ₒ(-ₒa) = a :=
  neg_eq_of_add_eq_zero (OrderedField.add_left_neg a)

theorem neg_add (a b : F) : -ₒ(a +ₒ b) = (-ₒa) +ₒ (-ₒb) := by
  apply neg_eq_of_add_eq_zero
  calc (a +ₒ b) +ₒ ((-ₒa) +ₒ (-ₒb))
      = a +ₒ (b +ₒ ((-ₒa) +ₒ (-ₒb))) := OrderedField.add_assoc _ _ _
    _ = a +ₒ (b +ₒ ((-ₒb) +ₒ (-ₒa))) := by rw [OrderedField.add_comm (-ₒa) (-ₒb)]
    _ = a +ₒ ((b +ₒ (-ₒb)) +ₒ (-ₒa)) := by rw [← OrderedField.add_assoc b (-ₒb) (-ₒa)]
    _ = a +ₒ (zeroF +ₒ (-ₒa)) := by rw [add_right_neg]
    _ = a +ₒ (-ₒa) := by rw [OrderedField.zero_add]
    _ = zeroF := add_right_neg a

theorem sub_self (a : F) : a -ₒ a = zeroF := add_right_neg a

theorem sub_add_cancel (a b : F) : (a -ₒ b) +ₒ b = a := by
  change (a +ₒ (-ₒb)) +ₒ b = a
  rw [OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]

theorem add_sub_cancel (a b : F) : (a +ₒ b) -ₒ b = a := by
  change (a +ₒ b) +ₒ (-ₒb) = a
  rw [OrderedField.add_assoc, add_right_neg, add_zero]

theorem sub_zero (a : F) : a -ₒ zeroF = a := by
  change a +ₒ (-ₒzeroF) = a
  rw [neg_zero, add_zero]

theorem zero_sub (a : F) : zeroF -ₒ a = -ₒa := by
  change zeroF +ₒ (-ₒa) = -ₒa
  exact OrderedField.zero_add _

theorem mul_one (a : F) : a *ₒ oneF = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem right_distrib (a b c : F) : (a +ₒ b) *ₒ c = (a *ₒ c) +ₒ (b *ₒ c) := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib,
      OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem mul_zero (a : F) : a *ₒ zeroF = zeroF := by
  have h : (a *ₒ zeroF) +ₒ (a *ₒ zeroF) = (a *ₒ zeroF) +ₒ zeroF := by
    rw [← OrderedField.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : zeroF *ₒ a = zeroF := by
  rw [OrderedField.mul_comm, mul_zero]

theorem mul_neg (a b : F) : a *ₒ (-ₒb) = -ₒ(a *ₒ b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← OrderedField.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : F) : (-ₒa) *ₒ b = -ₒ(a *ₒ b) := by
  rw [OrderedField.mul_comm, mul_neg, OrderedField.mul_comm]

theorem mul_sub (a b c : F) : a *ₒ (b -ₒ c) = (a *ₒ b) -ₒ (a *ₒ c) := by
  change a *ₒ (b +ₒ (-ₒc)) = (a *ₒ b) +ₒ (-ₒ(a *ₒ c))
  rw [OrderedField.left_distrib, mul_neg]

theorem sub_mul (a b c : F) : (a -ₒ b) *ₒ c = (a *ₒ c) -ₒ (b *ₒ c) := by
  rw [OrderedField.mul_comm, mul_sub, OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem inv_mul_cancel {a : F} (ha : a ≠ zeroF) : OrderedField.inv a *ₒ a = oneF := by
  rw [OrderedField.mul_comm, OrderedField.mul_inv_cancel a ha]

theorem div_mul_cancel {a b : F} (hb : b ≠ zeroF) : (a /ₒ b) *ₒ b = a := by
  change (a *ₒ OrderedField.inv b) *ₒ b = a
  rw [OrderedField.mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : F} (hb : b ≠ zeroF) : (a *ₒ b) /ₒ b = a := by
  change (a *ₒ b) *ₒ OrderedField.inv b = a
  rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel b hb, mul_one]

theorem div_self {a : F} (ha : a ≠ zeroF) : a /ₒ a = oneF :=
  OrderedField.mul_inv_cancel a ha

theorem ne_zero_of_pos {a : F} (ha : zeroF <ₒ a) : a ≠ zeroF := by
  intro heq
  rw [heq] at ha
  exact OrderedField.lt_irrefl zeroF ha

theorem lt_asymm {a b : F} (h : a <ₒ b) : ¬ (b <ₒ a) := by
  intro h2
  exact OrderedField.lt_irrefl a (OrderedField.lt_trans h h2)

theorem add_lt_add_right {a b : F} (h : a <ₒ b) (c : F) : a +ₒ c <ₒ b +ₒ c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_lt_add_left h c

theorem lt_iff_sub_pos {a b : F} : a <ₒ b ↔ zeroF <ₒ (b -ₒ a) := by
  constructor
  · intro h
    have h1 := add_lt_add_right h (-ₒa)
    rw [add_right_neg] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h a
    rw [OrderedField.zero_add, sub_add_cancel] at h1
    exact h1

theorem neg_pos_of_neg {a : F} (h : a <ₒ zeroF) : zeroF <ₒ (-ₒa) := by
  have h1 := lt_iff_sub_pos.mp h
  rw [zero_sub] at h1
  exact h1

theorem inv_pos {a : F} (ha : zeroF <ₒ a) : zeroF <ₒ OrderedField.inv a := by
  have hne : a ≠ zeroF := ne_zero_of_pos ha
  rcases OrderedField.lt_trichotomy zeroF (OrderedField.inv a) with hpos | heq | hneg
  · exact hpos
  · have h1 : (oneF : F) = zeroF := by
      calc oneF = a *ₒ OrderedField.inv a := (OrderedField.mul_inv_cancel a hne).symm
        _ = a *ₒ zeroF := by rw [← heq]
        _ = zeroF := mul_zero a
    have h01 : (zeroF : F) <ₒ oneF := OrderedField.zero_lt_one
    rw [h1] at h01
    exact absurd h01 (OrderedField.lt_irrefl zeroF)
  · have hnp : zeroF <ₒ (-ₒOrderedField.inv a) := neg_pos_of_neg hneg
    have hmp : zeroF <ₒ a *ₒ (-ₒOrderedField.inv a) := OrderedField.mul_pos ha hnp
    rw [mul_neg, OrderedField.mul_inv_cancel a hne] at hmp
    have h10 : (oneF : F) <ₒ zeroF := by
      have h2 := add_lt_add_right hmp oneF
      rw [OrderedField.zero_add, OrderedField.add_left_neg] at h2
      exact h2
    exact absurd (OrderedField.lt_trans OrderedField.zero_lt_one h10) (OrderedField.lt_irrefl zeroF)

theorem div_pos {a b : F} (ha : zeroF <ₒ a) (hb : zeroF <ₒ b) : zeroF <ₒ (a /ₒ b) :=
  OrderedField.mul_pos ha (inv_pos hb)

theorem le_refl (a : F) : a ≤ₒ a := Or.inr rfl

theorem le_of_lt {a b : F} (h : a <ₒ b) : a ≤ₒ b := Or.inl h

theorem lt_of_lt_of_le {a b c : F} (h1 : a <ₒ b) (h2 : b ≤ₒ c) : a <ₒ c := by
  rcases h2 with hlt | rfl
  · exact OrderedField.lt_trans h1 hlt
  · exact h1

theorem lt_of_le_of_lt {a b c : F} (h1 : a ≤ₒ b) (h2 : b <ₒ c) : a <ₒ c := by
  rcases h1 with hlt | rfl
  · exact OrderedField.lt_trans hlt h2
  · exact h2

theorem le_trans {a b c : F} (h1 : a ≤ₒ b) (h2 : b ≤ₒ c) : a ≤ₒ c := by
  rcases h1 with hlt | rfl
  · exact le_of_lt (lt_of_lt_of_le hlt h2)
  · exact h2

theorem add_le_add_left {a b : F} (h : a ≤ₒ b) (c : F) : c +ₒ a ≤ₒ c +ₒ b := by
  rcases h with hlt | rfl
  · exact Or.inl (OrderedField.add_lt_add_left hlt c)
  · exact Or.inr rfl

theorem add_le_add_right {a b : F} (h : a ≤ₒ b) (c : F) : a +ₒ c ≤ₒ b +ₒ c := by
  rcases h with hlt | rfl
  · exact Or.inl (add_lt_add_right hlt c)
  · exact Or.inr rfl

theorem mul_lt_mul_of_pos_left {a b c : F} (h : a <ₒ b) (hc : zeroF <ₒ c) : c *ₒ a <ₒ c *ₒ b := by
  apply lt_iff_sub_pos.mpr
  rw [← mul_sub]
  exact OrderedField.mul_pos hc (lt_iff_sub_pos.mp h)

theorem mul_lt_mul_of_pos_right {a b c : F} (h : a <ₒ b) (hc : zeroF <ₒ c) : a *ₒ c <ₒ b *ₒ c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a ≤ₒ b) (hc : zeroF ≤ₒ c) : c *ₒ a ≤ₒ c *ₒ b := by
  rcases h with hab | rfl
  · rcases hc with hcpos | hczero
    · exact Or.inl (mul_lt_mul_of_pos_left hab hcpos)
    · rw [← hczero, zero_mul, zero_mul]; exact Or.inr rfl
  · exact Or.inr rfl

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : a ≤ₒ b) (hc : zeroF ≤ₒ c) : a *ₒ c ≤ₒ b *ₒ c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul {a b c d : F} (ha : zeroF <ₒ a) (hc : zeroF <ₒ c) (hab : a <ₒ b) (hcd : c <ₒ d) :
    a *ₒ c <ₒ b *ₒ d := by
  have hb : zeroF <ₒ b := OrderedField.lt_trans ha hab
  exact OrderedField.lt_trans (mul_lt_mul_of_pos_right hab hc) (mul_lt_mul_of_pos_left hcd hb)

theorem mul_le_mul {a b c d : F} (hb : zeroF ≤ₒ b) (hc : zeroF ≤ₒ c) (hab : a ≤ₒ b) (hcd : c ≤ₒ d) :
    a *ₒ c ≤ₒ b *ₒ d :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

theorem div_lt_div_of_pos_right {a b c : F} (h : a <ₒ b) (hc : zeroF <ₒ c) : a /ₒ c <ₒ b /ₒ c :=
  mul_lt_mul_of_pos_right h (inv_pos hc)

theorem div_le_div_of_pos_right {a b c : F} (h : a ≤ₒ b) (hc : zeroF <ₒ c) : a /ₒ c ≤ₒ b /ₒ c :=
  mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

theorem inv_le_inv_of_pos {a b : F} (ha : zeroF <ₒ a) (hab : a ≤ₒ b) :
    OrderedField.inv b ≤ₒ OrderedField.inv a := by
  have hb : zeroF <ₒ b := lt_of_lt_of_le ha hab
  have h1 := mul_le_mul_of_nonneg_left hab (le_of_lt (inv_pos ha))
  rw [inv_mul_cancel (ne_zero_of_pos ha)] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hb))
  rw [OrderedField.one_mul, OrderedField.mul_assoc,
      OrderedField.mul_inv_cancel b (ne_zero_of_pos hb), mul_one] at h2
  exact h2

theorem inv_lt_inv_of_pos {a b : F} (ha : zeroF <ₒ a) (hab : a <ₒ b) :
    OrderedField.inv b <ₒ OrderedField.inv a := by
  have hb : zeroF <ₒ b := OrderedField.lt_trans ha hab
  have h1 := mul_lt_mul_of_pos_left hab (inv_pos ha)
  rw [inv_mul_cancel (ne_zero_of_pos ha)] at h1
  have h2 := mul_lt_mul_of_pos_right h1 (inv_pos hb)
  rw [OrderedField.one_mul, OrderedField.mul_assoc,
      OrderedField.mul_inv_cancel b (ne_zero_of_pos hb), mul_one] at h2
  exact h2

theorem inv_one : OrderedField.inv (oneF : F) = oneF := by
  have h := OrderedField.mul_inv_cancel (oneF : F) (ne_zero_of_pos OrderedField.zero_lt_one)
  rw [OrderedField.one_mul] at h
  exact h

theorem inv_le_one {a : F} (ha : oneF ≤ₒ a) : OrderedField.inv a ≤ₒ oneF := by
  have h := inv_le_inv_of_pos OrderedField.zero_lt_one ha
  rw [inv_one] at h
  exact h

theorem inv_mul_eq {a b : F} (ha : a ≠ zeroF) (hb : b ≠ zeroF) :
    OrderedField.inv (a *ₒ b) = OrderedField.inv a *ₒ OrderedField.inv b := by
  have hab : a *ₒ b ≠ zeroF := by
    intro h
    have h1 : (a *ₒ b) *ₒ OrderedField.inv b = zeroF *ₒ OrderedField.inv b := congrArg (· *ₒ _) h
    rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel b hb, mul_one, zero_mul] at h1
    exact ha h1
  have h1 : (a *ₒ b) *ₒ OrderedField.inv (a *ₒ b) =
            (a *ₒ b) *ₒ (OrderedField.inv a *ₒ OrderedField.inv b) := by
    rw [OrderedField.mul_inv_cancel (a *ₒ b) hab]
    calc oneF = oneF *ₒ oneF := (OrderedField.one_mul oneF).symm
      _ = (a *ₒ OrderedField.inv a) *ₒ (b *ₒ OrderedField.inv b) := by
          rw [OrderedField.mul_inv_cancel a ha, OrderedField.mul_inv_cancel b hb]
      _ = a *ₒ (OrderedField.inv a *ₒ (b *ₒ OrderedField.inv b)) := OrderedField.mul_assoc _ _ _
      _ = a *ₒ ((b *ₒ OrderedField.inv a) *ₒ OrderedField.inv b) := by
          rw [← OrderedField.mul_assoc (OrderedField.inv a) b, OrderedField.mul_comm (OrderedField.inv a) b]
      _ = a *ₒ (b *ₒ (OrderedField.inv a *ₒ OrderedField.inv b)) := by
          rw [OrderedField.mul_assoc b (OrderedField.inv a)]
      _ = (a *ₒ b) *ₒ (OrderedField.inv a *ₒ OrderedField.inv b) := (OrderedField.mul_assoc _ _ _).symm
  have h2 := congrArg (OrderedField.inv (a *ₒ b) *ₒ ·) h1
  rw [← OrderedField.mul_assoc, inv_mul_cancel hab, OrderedField.one_mul,
      ← OrderedField.mul_assoc, inv_mul_cancel hab, OrderedField.one_mul] at h2
  exact h2

theorem inv_inv {a : F} (ha : a ≠ zeroF) : OrderedField.inv (OrderedField.inv a) = a := by
  have hia : OrderedField.inv a ≠ zeroF := by
    intro h
    have h1 : a *ₒ OrderedField.inv a = a *ₒ zeroF := congrArg (a *ₒ ·) h
    rw [OrderedField.mul_inv_cancel a ha, mul_zero] at h1
    have h01 : (zeroF : F) <ₒ oneF := OrderedField.zero_lt_one
    rw [h1] at h01
    exact OrderedField.lt_irrefl zeroF h01
  have h1 : OrderedField.inv a *ₒ OrderedField.inv (OrderedField.inv a) = OrderedField.inv a *ₒ a := by
    rw [OrderedField.mul_inv_cancel (OrderedField.inv a) hia, inv_mul_cancel ha]
  have h2 := congrArg (a *ₒ ·) h1
  rw [← OrderedField.mul_assoc, OrderedField.mul_inv_cancel a ha, OrderedField.one_mul,
      ← OrderedField.mul_assoc, OrderedField.mul_inv_cancel a ha, OrderedField.one_mul] at h2
  exact h2

theorem sub_le_sub_left {a b : F} (h : a ≤ₒ b) (c : F) : c -ₒ b ≤ₒ c -ₒ a := by
  change c +ₒ (-ₒb) ≤ₒ c +ₒ (-ₒa)
  have hneg : -ₒb ≤ₒ -ₒa := by
    rcases h with hlt | rfl
    · apply Or.inl
      have h1 := add_lt_add_right (OrderedField.add_lt_add_left hlt (-ₒb)) (-ₒa)
      rw [OrderedField.add_left_neg, OrderedField.zero_add,
          OrderedField.add_assoc, add_right_neg, add_zero] at h1
      exact h1
    · exact Or.inr rfl
  exact add_le_add_left hneg c

theorem sub_lt_sub_left {a b : F} (h : a <ₒ b) (c : F) : c -ₒ b <ₒ c -ₒ a := by
  change c +ₒ (-ₒb) <ₒ c +ₒ (-ₒa)
  have hneg : -ₒb <ₒ -ₒa := by
    have h1 := add_lt_add_right (OrderedField.add_lt_add_left h (-ₒb)) (-ₒa)
    rw [OrderedField.add_left_neg, OrderedField.zero_add,
        OrderedField.add_assoc, add_right_neg, add_zero] at h1
    exact h1
  exact OrderedField.add_lt_add_left hneg c

theorem one_lt_sq {u : F} (hu : oneF <ₒ u) : oneF <ₒ sq u := by
  have hu_pos : zeroF <ₒ u := OrderedField.lt_trans OrderedField.zero_lt_one hu
  have h1 : oneF *ₒ u <ₒ u *ₒ u := mul_lt_mul_of_pos_right hu hu_pos
  rw [OrderedField.one_mul] at h1
  exact OrderedField.lt_trans hu h1

theorem sq_pos {u : F} (hu : zeroF <ₒ u) : zeroF <ₒ sq u :=
  OrderedField.mul_pos hu hu

theorem div_sub_one {x g : F} : (x -ₒ oneF) /ₒ g = (x /ₒ g) -ₒ OrderedField.inv g := by
  change (x -ₒ oneF) *ₒ OrderedField.inv g = (x *ₒ OrderedField.inv g) -ₒ OrderedField.inv g
  rw [sub_mul, OrderedField.one_mul]

theorem sub_div_self {x : F} (hx : x ≠ zeroF) : (x -ₒ oneF) /ₒ x = oneF -ₒ OrderedField.inv x := by
  rw [div_sub_one, div_self hx]

/-! ## Section 2: Chebyshev Polynomials and Universal Cassini Identity over `[OrderedField F]` -/

/-- Chebyshev polynomials of the second kind evaluated at `c / 2` over any ordered field `F`:
    `U_0 = 1`, `U_1 = c`, `U_{m+2} = c * U_{m+1} - U_m`. -/
def chebU (c : F) : Nat → F
  | 0 => oneF
  | 1 => c
  | m + 2 => (c *ₒ chebU c (m + 1)) -ₒ chebU c m

/-- Universal Cassini Identity over any ordered field `F` (including `R` at irrational `c = 2 cos(pi/(L+1))`):
    For every `m : Nat` and every `c : F`, `U_{m+1}(c/2)^2 - 1 = U_m(c/2) * U_{m+2}(c/2)`. -/
theorem cassini_identity (c : F) (m : Nat) :
    sq (chebU c (m + 1)) -ₒ oneF = chebU c m *ₒ chebU c (m + 2) := by
  induction m with
  | zero =>
    change sq c -ₒ oneF = oneF *ₒ ((c *ₒ c) -ₒ oneF)
    rw [OrderedField.one_mul]; rfl
  | succ k ih =>
    change sq (chebU c (k + 2)) -ₒ oneF = chebU c (k + 1) *ₒ chebU c (k + 3)
    have h3 : chebU c (k + 3) = (c *ₒ chebU c (k + 2)) -ₒ chebU c (k + 1) := rfl
    have h2 : chebU c (k + 2) = (c *ₒ chebU c (k + 1)) -ₒ chebU c k := rfl
    rw [h3, mul_sub]
    have hswap : chebU c (k + 1) *ₒ (c *ₒ chebU c (k + 2)) =
                 (c *ₒ chebU c (k + 1)) *ₒ chebU c (k + 2) := by
      rw [← OrderedField.mul_assoc, OrderedField.mul_comm (chebU c (k + 1)) c]
    rw [hswap]
    have hcp : c *ₒ chebU c (k + 1) = chebU c (k + 2) +ₒ chebU c k := by
      rw [h2, sub_add_cancel]
    rw [hcp, right_distrib]
    change sq (chebU c (k + 2)) +ₒ (-ₒoneF) =
           (sq (chebU c (k + 2)) +ₒ (chebU c k *ₒ chebU c (k + 2))) +ₒ (-ₒsq (chebU c (k + 1)))
    have hih : chebU c k *ₒ chebU c (k + 2) = sq (chebU c (k + 1)) +ₒ (-ₒoneF) := ih.symm
    rw [hih, OrderedField.add_assoc (sq (chebU c (k + 2))),
        OrderedField.add_assoc (sq (chebU c (k + 1))),
        OrderedField.add_comm (-ₒoneF) (-ₒsq (chebU c (k + 1))),
        ← OrderedField.add_assoc (sq (chebU c (k + 1))),
        add_right_neg, OrderedField.zero_add]

/-! ## Section 3: Form (II) implies Form (I) and Exact Real-Exponent Gauge Cancellation -/

/-- Form II implies Form I over any ordered field `F`:
    If `mu >= 0`, `g >= 1`, and `r >= (1 + mu) * g`, then `r >= 1 + mu * g`. -/
theorem form2_implies_form1 (r g mu : F)
    (hg : oneF ≤ₒ g)
    (hr : (oneF +ₒ mu) *ₒ g ≤ₒ r) :
    oneF +ₒ (mu *ₒ g) ≤ₒ r := by
  have hstep : oneF +ₒ (mu *ₒ g) ≤ₒ (oneF +ₒ mu) *ₒ g := by
    rw [right_distrib, OrderedField.one_mul]
    exact add_le_add_right hg (mu *ₒ g)
  exact le_trans hstep hr

/-- Exact Gauge Cancellation Identity over any ordered field `F`:
    For arbitrary non-zero elements `a, b, c, d : F` (covering arbitrary real normalized
    exponents `a = (R^{(k-2)}_{i,j})^{\tilde\alpha}`, `b = (R^{(k-2)}_{i+m,j+m})^{\tilde\beta}`,
    `c = (R^{(k-2)}_{i+1,j+1})^{\tilde\alpha}`, `d = (R^{(k-2)}_{i+m+1,j+m+1})^{\tilde\beta}`),
    `((a * b) * (c * d)) / (c * b) = a * d`. -/
theorem gauge_cancellation (a b c d : F) (hb : b ≠ zeroF) (hc : c ≠ zeroF) :
    ((a *ₒ b) *ₒ (c *ₒ d)) /ₒ (c *ₒ b) = a *ₒ d := by
  have hnum : (a *ₒ b) *ₒ (c *ₒ d) = (a *ₒ d) *ₒ (c *ₒ b) := by
    calc (a *ₒ b) *ₒ (c *ₒ d)
        = a *ₒ (b *ₒ (c *ₒ d)) := OrderedField.mul_assoc _ _ _
      _ = a *ₒ ((b *ₒ c) *ₒ d) := by rw [← OrderedField.mul_assoc b c d]
      _ = a *ₒ (d *ₒ (c *ₒ b)) := by rw [OrderedField.mul_comm (b *ₒ c) d, OrderedField.mul_comm b c]
      _ = (a *ₒ d) *ₒ (c *ₒ b) := (OrderedField.mul_assoc _ _ _).symm
  have hcb : c *ₒ b ≠ zeroF := by
    intro h
    have h1 : (c *ₒ b) *ₒ OrderedField.inv b = zeroF *ₒ OrderedField.inv b := congrArg (· *ₒ _) h
    rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel b hb, mul_one, zero_mul] at h1
    exact hc h1
  rw [hnum, mul_div_cancel hcb]

/-- Grid-level gauge cancellation for arbitrary positive real power profiles `pA, pB : Nat -> Nat -> F`. -/
def gaugeFactor (pA pB : Nat → Nat → F) (m i j : Nat) : F :=
  pA i j *ₒ pB (i + m) (j + m)

theorem gauge_cancellation_grid (pA pB : Nat → Nat → F)
    (hpA : ∀ i j, zeroF <ₒ pA i j) (hpB : ∀ i j, zeroF <ₒ pB i j)
    (m i j : Nat) (hm : 1 ≤ m) :
    (gaugeFactor pA pB m i j *ₒ gaugeFactor pA pB m (i + 1) (j + 1)) /ₒ
      gaugeFactor pA pB (m - 1) (i + 1) (j + 1) =
    gaugeFactor pA pB (m + 1) i j := by
  unfold gaugeFactor
  have hi1 : i + 1 + (m - 1) = i + m := by omega
  have hj1 : j + 1 + (m - 1) = j + m := by omega
  have hi2 : i + 1 + m = i + (m + 1) := by omega
  have hj2 : j + 1 + m = j + (m + 1) := by omega
  rw [hi1, hj1, hi2, hj2]
  exact gauge_cancellation
    (pA i j) (pB (i + m) (j + m)) (pA (i + 1) (j + 1)) (pB (i + (m + 1)) (j + (m + 1)))
    (ne_zero_of_pos (hpB (i + m) (j + m)))
    (ne_zero_of_pos (hpA (i + 1) (j + 1)))

/-! ## Section 4: Core Algebraic Engine of Theorem 1.1 over `[OrderedField F]` -/

/-- Key Chebyshev-Cassini monotonicity step over any ordered field `F`:
    If `u > 0`, `x > u^2`, and `u^2 - 1 = u_prev * u_next`,
    then `(x - 1) / x > (u_prev * u_next) / u^2`. -/
theorem one_minus_inv_gt (x u u_prev u_next : F)
    (hu : zeroF <ₒ u)
    (hx : sq u <ₒ x)
    (hcass : sq u -ₒ oneF = u_prev *ₒ u_next) :
    (u_prev *ₒ u_next) /ₒ sq u <ₒ (x -ₒ oneF) /ₒ x := by
  have hsq : zeroF <ₒ sq u := sq_pos hu
  have hxpos : zeroF <ₒ x := OrderedField.lt_trans hsq hx
  rw [← hcass, sub_div_self (ne_zero_of_pos hsq), sub_div_self (ne_zero_of_pos hxpos)]
  exact sub_lt_sub_left (inv_lt_inv_of_pos hsq hx) oneF

/-- Base Step `m = 1 -> 2` under Form (I) over any ordered field `F`:
    If `u1 > 1`, `u2 = u1^2 - 1`, `g1, g2 >= 1`, `r1 >= 1 + u2 * g1`, `r2 >= 1 + u2 * g2`,
    and `z > ((r1 - 1)/g1) * ((r2 - 1)/g2)`, then:
    (1) `z > u2^2`,
    (2) `z > (u2^2 / u1^2) * (r1 / g1)`,
    (3) `z > (u2^2 / u1^2) * (r2 / g2)`. -/
theorem base_step_form1 (u1 u2 g1 g2 r1 r2 z : F)
    (hu1 : oneF <ₒ u1)
    (hu2_def : u2 = sq u1 -ₒ oneF)
    (hg1 : oneF ≤ₒ g1)
    (hg2 : oneF ≤ₒ g2)
    (hr1 : oneF +ₒ (u2 *ₒ g1) ≤ₒ r1)
    (hr2 : oneF +ₒ (u2 *ₒ g2) ≤ₒ r2)
    (hz : ((r1 -ₒ oneF) /ₒ g1) *ₒ ((r2 -ₒ oneF) /ₒ g2) <ₒ z) :
    sq u2 <ₒ z ∧
    ((sq u2 /ₒ sq u1) *ₒ (r1 /ₒ g1)) <ₒ z ∧
    ((sq u2 /ₒ sq u1) *ₒ (r2 /ₒ g2)) <ₒ z := by
  have hu1_pos : zeroF <ₒ u1 := OrderedField.lt_trans OrderedField.zero_lt_one hu1
  have hsq1_gt1 : oneF <ₒ sq u1 := one_lt_sq hu1
  have hu2_pos : zeroF <ₒ u2 := by
    rw [hu2_def]
    exact lt_iff_sub_pos.mp hsq1_gt1
  have hsq1_pos : zeroF <ₒ sq u1 := sq_pos hu1_pos
  have hg1_pos : zeroF <ₒ g1 := lt_of_lt_of_le OrderedField.zero_lt_one hg1
  have hg2_pos : zeroF <ₒ g2 := lt_of_lt_of_le OrderedField.zero_lt_one hg2

  have exc_ge : ∀ (r g : F), zeroF <ₒ g → oneF +ₒ (u2 *ₒ g) ≤ₒ r → u2 ≤ₒ (r -ₒ oneF) /ₒ g := by
    intro r g hgpos hr
    have hsub : u2 *ₒ g ≤ₒ r -ₒ oneF := by
      have h1 := add_le_add_right hr (-ₒoneF)
      rw [OrderedField.add_comm oneF (u2 *ₒ g), OrderedField.add_assoc, add_right_neg, add_zero] at h1
      exact h1
    have hdiv := div_le_div_of_pos_right hsub hgpos
    rw [mul_div_cancel (ne_zero_of_pos hgpos)] at hdiv
    exact hdiv

  have ratio_ge : ∀ (r g : F), oneF ≤ₒ g → oneF +ₒ (u2 *ₒ g) ≤ₒ r →
      (u2 /ₒ sq u1) ≤ₒ (r -ₒ oneF) /ₒ r := by
    intro r g hg hr
    have h1u2 : oneF +ₒ u2 = sq u1 := by
      rw [hu2_def, OrderedField.add_comm, sub_add_cancel]
    have hge1 : sq u1 ≤ₒ r := by
      have hmul : u2 *ₒ oneF ≤ₒ u2 *ₒ g := mul_le_mul_of_nonneg_left hg (le_of_lt hu2_pos)
      rw [mul_one] at hmul
      have hadd := add_le_add_left hmul oneF
      rw [h1u2] at hadd
      exact le_trans hadd hr
    have hr_pos : zeroF <ₒ r := lt_of_lt_of_le hsq1_pos hge1
    rw [hu2_def, sub_div_self (ne_zero_of_pos hsq1_pos), sub_div_self (ne_zero_of_pos hr_pos)]
    exact sub_le_sub_left (inv_le_inv_of_pos hsq1_pos hge1) oneF

  have he1 := exc_ge r1 g1 hg1_pos hr1
  have he2 := exc_ge r2 g2 hg2_pos hr2
  have hrat1 := ratio_ge r1 g1 hg1 hr1
  have hrat2 := ratio_ge r2 g2 hg2 hr2

  have hr1_pos : zeroF <ₒ r1 := by
    have h1 : oneF ≤ₒ oneF +ₒ (u2 *ₒ g1) := by
      have hp := OrderedField.mul_pos hu2_pos hg1_pos
      have h0 := OrderedField.add_lt_add_left hp oneF
      rw [add_zero] at h0
      exact le_of_lt h0
    exact lt_of_lt_of_le OrderedField.zero_lt_one (le_trans h1 hr1)

  have hr2_pos : zeroF <ₒ r2 := by
    have h1 : oneF ≤ₒ oneF +ₒ (u2 *ₒ g2) := by
      have hp := OrderedField.mul_pos hu2_pos hg2_pos
      have h0 := OrderedField.add_lt_add_left hp oneF
      rw [add_zero] at h0
      exact le_of_lt h0
    exact lt_of_lt_of_le OrderedField.zero_lt_one (le_trans h1 hr2)

  have hpart1 : sq u2 <ₒ z := by
    have hle := mul_le_mul (le_of_lt (lt_of_lt_of_le hu2_pos he1)) (le_of_lt hu2_pos) he1 he2
    exact lt_of_le_of_lt hle hz

  have hcancel : ∀ (r g : F), zeroF <ₒ r → zeroF <ₒ g → ((r -ₒ oneF) /ₒ r) *ₒ (r /ₒ g) = (r -ₒ oneF) /ₒ g := by
    intro r g hrp _
    change ((r -ₒ oneF) *ₒ OrderedField.inv r) *ₒ (r *ₒ OrderedField.inv g) = (r -ₒ oneF) *ₒ OrderedField.inv g
    rw [← OrderedField.mul_assoc, OrderedField.mul_assoc (r -ₒ oneF) (OrderedField.inv r) r,
        inv_mul_cancel (ne_zero_of_pos hrp), mul_one]

  have hpart2 : ((sq u2 /ₒ sq u1) *ₒ (r1 /ₒ g1)) <ₒ z := by
    have hrg1_pos : zeroF <ₒ r1 /ₒ g1 := div_pos hr1_pos hg1_pos
    have h1 : (u2 /ₒ sq u1) *ₒ (r1 /ₒ g1) ≤ₒ (r1 -ₒ oneF) /ₒ g1 := by
      have hm := mul_le_mul_of_nonneg_right hrat1 (le_of_lt hrg1_pos)
      rw [hcancel r1 g1 hr1_pos hg1_pos] at hm
      exact hm
    have hpos1 : zeroF <ₒ (r1 -ₒ oneF) /ₒ g1 := lt_of_lt_of_le hu2_pos he1
    have h2 := mul_le_mul (le_of_lt hpos1) (le_of_lt hu2_pos) h1 he2
    have heq : (sq u2 /ₒ sq u1) *ₒ (r1 /ₒ g1) = ((u2 /ₒ sq u1) *ₒ (r1 /ₒ g1)) *ₒ u2 := by
      change ((u2 *ₒ u2) *ₒ OrderedField.inv (sq u1)) *ₒ (r1 /ₒ g1) =
             ((u2 *ₒ OrderedField.inv (sq u1)) *ₒ (r1 /ₒ g1)) *ₒ u2
      calc ((u2 *ₒ u2) *ₒ OrderedField.inv (sq u1)) *ₒ (r1 /ₒ g1)
          = (u2 *ₒ (u2 *ₒ OrderedField.inv (sq u1))) *ₒ (r1 /ₒ g1) := by
            rw [OrderedField.mul_assoc u2 u2 (OrderedField.inv (sq u1))]
        _ = ((u2 *ₒ OrderedField.inv (sq u1)) *ₒ u2) *ₒ (r1 /ₒ g1) := by
            rw [OrderedField.mul_comm u2 (u2 *ₒ OrderedField.inv (sq u1))]
        _ = (u2 *ₒ OrderedField.inv (sq u1)) *ₒ (u2 *ₒ (r1 /ₒ g1)) := OrderedField.mul_assoc _ _ _
        _ = (u2 *ₒ OrderedField.inv (sq u1)) *ₒ ((r1 /ₒ g1) *ₒ u2) := by
            rw [OrderedField.mul_comm u2 (r1 /ₒ g1)]
        _ = ((u2 *ₒ OrderedField.inv (sq u1)) *ₒ (r1 /ₒ g1)) *ₒ u2 := (OrderedField.mul_assoc _ _ _).symm
    rw [heq]
    exact lt_of_le_of_lt h2 hz

  have hpart3 : ((sq u2 /ₒ sq u1) *ₒ (r2 /ₒ g2)) <ₒ z := by
    have hrg2_pos : zeroF <ₒ r2 /ₒ g2 := div_pos hr2_pos hg2_pos
    have h1 : (u2 /ₒ sq u1) *ₒ (r2 /ₒ g2) ≤ₒ (r2 -ₒ oneF) /ₒ g2 := by
      have hm := mul_le_mul_of_nonneg_right hrat2 (le_of_lt hrg2_pos)
      rw [hcancel r2 g2 hr2_pos hg2_pos] at hm
      exact hm
    have hpos1 : zeroF <ₒ (r1 -ₒ oneF) /ₒ g1 := lt_of_lt_of_le hu2_pos he1
    have hpos_lhs : zeroF <ₒ (u2 /ₒ sq u1) *ₒ (r2 /ₒ g2) :=
      OrderedField.mul_pos (div_pos hu2_pos hsq1_pos) hrg2_pos
    have h2 := mul_le_mul (le_of_lt hpos1) (le_of_lt hpos_lhs) he1 h1
    have heq : (sq u2 /ₒ sq u1) *ₒ (r2 /ₒ g2) = u2 *ₒ ((u2 /ₒ sq u1) *ₒ (r2 /ₒ g2)) := by
      change ((u2 *ₒ u2) *ₒ OrderedField.inv (sq u1)) *ₒ (r2 /ₒ g2) =
             u2 *ₒ ((u2 *ₒ OrderedField.inv (sq u1)) *ₒ (r2 /ₒ g2))
      rw [OrderedField.mul_assoc u2 u2 (OrderedField.inv (sq u1)), OrderedField.mul_assoc]
    rw [heq]
    exact lt_of_le_of_lt h2 hz

  exact ⟨hpart1, hpart2, hpart3⟩

/-- General Inductive Step `m -> m + 1` of Theorem 1.1 over any ordered field `F`:
    Given `u_prev, u, u_next > 0` with `u^2 - 1 = u_prev * u_next` and `y > 0`,
    if `x1 > u^2`, `x2 > u^2`, `x1 > (u^2 / u_prev^2) * y`, `x2 > (u^2 / u_prev^2) * y`,
    and `z > (x1 - 1) * (x2 - 1) / y`, then:
    (1) `z > u_next^2`,
    (2) `z > (u_next^2 / u^2) * x1`,
    (3) `z > (u_next^2 / u^2) * x2`. -/
theorem inductive_step_chebyshev (u_prev u u_next x1 x2 y z : F)
    (hu_prev : zeroF <ₒ u_prev)
    (hu : zeroF <ₒ u)
    (hu_next : zeroF <ₒ u_next)
    (hy : zeroF <ₒ y)
    (hcass : sq u -ₒ oneF = u_prev *ₒ u_next)
    (hx1 : sq u <ₒ x1)
    (hx2 : sq u <ₒ x2)
    (hr1 : (sq u /ₒ sq u_prev) *ₒ y <ₒ x1)
    (hr2 : (sq u /ₒ sq u_prev) *ₒ y <ₒ x2)
    (hz : ((x1 -ₒ oneF) *ₒ (x2 -ₒ oneF)) /ₒ y <ₒ z) :
    sq u_next <ₒ z ∧
    ((sq u_next /ₒ sq u) *ₒ x1) <ₒ z ∧
    ((sq u_next /ₒ sq u) *ₒ x2) <ₒ z := by
  have hsq_p : zeroF <ₒ sq u_prev := sq_pos hu_prev
  have hsq_u : zeroF <ₒ sq u := sq_pos hu
  have hsq_n : zeroF <ₒ sq u_next := sq_pos hu_next
  have hx1_pos : zeroF <ₒ x1 := OrderedField.lt_trans hsq_u hx1
  have hx2_pos : zeroF <ₒ x2 := OrderedField.lt_trans hsq_u hx2
  have h1 := one_minus_inv_gt x1 u u_prev u_next hu hx1 hcass
  have h2 := one_minus_inv_gt x2 u u_prev u_next hu hx2 hcass
  have hrat_pos : zeroF <ₒ (u_prev *ₒ u_next) /ₒ sq u :=
    div_pos (OrderedField.mul_pos hu_prev hu_next) hsq_u
  have h12 : ((u_prev *ₒ u_next) /ₒ sq u) *ₒ ((u_prev *ₒ u_next) /ₒ sq u) <ₒ
             ((x1 -ₒ oneF) /ₒ x1) *ₒ ((x2 -ₒ oneF) /ₒ x2) :=
    mul_lt_mul hrat_pos hrat_pos h1 h2

  have hsq_rat : ((u_prev *ₒ u_next) /ₒ sq u) *ₒ ((u_prev *ₒ u_next) /ₒ sq u) =
                 (sq u_prev *ₒ sq u_next) /ₒ (sq u *ₒ sq u) := by
    change ((u_prev *ₒ u_next) *ₒ OrderedField.inv (sq u)) *ₒ
           ((u_prev *ₒ u_next) *ₒ OrderedField.inv (sq u)) =
           ((u_prev *ₒ u_prev) *ₒ (u_next *ₒ u_next)) *ₒ OrderedField.inv (sq u *ₒ sq u)
    rw [inv_mul_eq (ne_zero_of_pos hsq_u) (ne_zero_of_pos hsq_u)]
    have hA : (u_prev *ₒ u_next) *ₒ (u_prev *ₒ u_next) = (u_prev *ₒ u_prev) *ₒ (u_next *ₒ u_next) := by
      calc (u_prev *ₒ u_next) *ₒ (u_prev *ₒ u_next)
          = u_prev *ₒ (u_next *ₒ (u_prev *ₒ u_next)) := OrderedField.mul_assoc _ _ _
        _ = u_prev *ₒ ((u_next *ₒ u_prev) *ₒ u_next) := by rw [← OrderedField.mul_assoc u_next u_prev]
        _ = u_prev *ₒ ((u_prev *ₒ u_next) *ₒ u_next) := by rw [OrderedField.mul_comm u_next u_prev]
        _ = u_prev *ₒ (u_prev *ₒ (u_next *ₒ u_next)) := by rw [OrderedField.mul_assoc u_prev u_next]
        _ = (u_prev *ₒ u_prev) *ₒ (u_next *ₒ u_next) := (OrderedField.mul_assoc _ _ _).symm
    calc ((u_prev *ₒ u_next) *ₒ OrderedField.inv (sq u)) *ₒ ((u_prev *ₒ u_next) *ₒ OrderedField.inv (sq u))
        = (u_prev *ₒ u_next) *ₒ (OrderedField.inv (sq u) *ₒ ((u_prev *ₒ u_next) *ₒ OrderedField.inv (sq u))) :=
          OrderedField.mul_assoc _ _ _
      _ = (u_prev *ₒ u_next) *ₒ (((u_prev *ₒ u_next) *ₒ OrderedField.inv (sq u)) *ₒ OrderedField.inv (sq u)) := by
          rw [← OrderedField.mul_assoc (OrderedField.inv (sq u)),
              OrderedField.mul_comm (OrderedField.inv (sq u)) (u_prev *ₒ u_next)]
      _ = (u_prev *ₒ u_next) *ₒ ((u_prev *ₒ u_next) *ₒ (OrderedField.inv (sq u) *ₒ OrderedField.inv (sq u))) := by
          rw [OrderedField.mul_assoc (u_prev *ₒ u_next)]
      _ = ((u_prev *ₒ u_next) *ₒ (u_prev *ₒ u_next)) *ₒ (OrderedField.inv (sq u) *ₒ OrderedField.inv (sq u)) :=
          (OrderedField.mul_assoc _ _ _).symm
      _ = ((u_prev *ₒ u_prev) *ₒ (u_next *ₒ u_next)) *ₒ (OrderedField.inv (sq u) *ₒ OrderedField.inv (sq u)) := by
          rw [hA]

  have hfactor : ∀ (a b : F), zeroF <ₒ a → zeroF <ₒ b →
      (((a -ₒ oneF) /ₒ a) *ₒ ((b -ₒ oneF) /ₒ b)) *ₒ ((a *ₒ b) /ₒ y) =
      ((a -ₒ oneF) *ₒ (b -ₒ oneF)) /ₒ y := by
    intro a b ha hb
    change (((a -ₒ oneF) *ₒ OrderedField.inv a) *ₒ ((b -ₒ oneF) *ₒ OrderedField.inv b)) *ₒ
           ((a *ₒ b) *ₒ OrderedField.inv y) =
           ((a -ₒ oneF) *ₒ (b -ₒ oneF)) *ₒ OrderedField.inv y
    have hL : ((a -ₒ oneF) *ₒ OrderedField.inv a) *ₒ ((b -ₒ oneF) *ₒ OrderedField.inv b) =
              ((a -ₒ oneF) *ₒ (b -ₒ oneF)) *ₒ (OrderedField.inv a *ₒ OrderedField.inv b) := by
      calc ((a -ₒ oneF) *ₒ OrderedField.inv a) *ₒ ((b -ₒ oneF) *ₒ OrderedField.inv b)
          = (a -ₒ oneF) *ₒ (OrderedField.inv a *ₒ ((b -ₒ oneF) *ₒ OrderedField.inv b)) :=
            OrderedField.mul_assoc _ _ _
        _ = (a -ₒ oneF) *ₒ (((b -ₒ oneF) *ₒ OrderedField.inv a) *ₒ OrderedField.inv b) := by
            rw [← OrderedField.mul_assoc (OrderedField.inv a) (b -ₒ oneF),
                OrderedField.mul_comm (OrderedField.inv a) (b -ₒ oneF)]
        _ = (a -ₒ oneF) *ₒ ((b -ₒ oneF) *ₒ (OrderedField.inv a *ₒ OrderedField.inv b)) := by
            rw [OrderedField.mul_assoc (b -ₒ oneF)]
        _ = ((a -ₒ oneF) *ₒ (b -ₒ oneF)) *ₒ (OrderedField.inv a *ₒ OrderedField.inv b) :=
            (OrderedField.mul_assoc _ _ _).symm
    rw [hL, ← inv_mul_eq (ne_zero_of_pos ha) (ne_zero_of_pos hb)]
    have hab : a *ₒ b ≠ zeroF := ne_zero_of_pos (OrderedField.mul_pos ha hb)
    calc (((a -ₒ oneF) *ₒ (b -ₒ oneF)) *ₒ OrderedField.inv (a *ₒ b)) *ₒ ((a *ₒ b) *ₒ OrderedField.inv y)
        = ((((a -ₒ oneF) *ₒ (b -ₒ oneF)) *ₒ OrderedField.inv (a *ₒ b)) *ₒ (a *ₒ b)) *ₒ OrderedField.inv y :=
          (OrderedField.mul_assoc _ _ _).symm
      _ = (((a -ₒ oneF) *ₒ (b -ₒ oneF)) *ₒ (OrderedField.inv (a *ₒ b) *ₒ (a *ₒ b))) *ₒ OrderedField.inv y := by
          rw [OrderedField.mul_assoc ((a -ₒ oneF) *ₒ (b -ₒ oneF))]
      _ = ((a -ₒ oneF) *ₒ (b -ₒ oneF)) *ₒ OrderedField.inv y := by
          rw [inv_mul_cancel hab, mul_one]

  have halg_cancel : ((sq u_prev *ₒ sq u_next) /ₒ (sq u *ₒ sq u)) *ₒ (sq u /ₒ sq u_prev) =
                     sq u_next /ₒ sq u := by
    change ((sq u_prev *ₒ sq u_next) *ₒ OrderedField.inv (sq u *ₒ sq u)) *ₒ
           (sq u *ₒ OrderedField.inv (sq u_prev)) =
           sq u_next *ₒ OrderedField.inv (sq u)
    rw [inv_mul_eq (ne_zero_of_pos hsq_u) (ne_zero_of_pos hsq_u)]
    have hsp := ne_zero_of_pos hsq_p
    have hsu := ne_zero_of_pos hsq_u
    calc ((sq u_prev *ₒ sq u_next) *ₒ (OrderedField.inv (sq u) *ₒ OrderedField.inv (sq u))) *ₒ
           (sq u *ₒ OrderedField.inv (sq u_prev))
        = (sq u_prev *ₒ sq u_next) *ₒ
            ((OrderedField.inv (sq u) *ₒ OrderedField.inv (sq u)) *ₒ (sq u *ₒ OrderedField.inv (sq u_prev))) :=
          OrderedField.mul_assoc _ _ _
      _ = (sq u_prev *ₒ sq u_next) *ₒ
            (((OrderedField.inv (sq u) *ₒ OrderedField.inv (sq u)) *ₒ sq u) *ₒ OrderedField.inv (sq u_prev)) := by
          rw [← OrderedField.mul_assoc (OrderedField.inv (sq u) *ₒ OrderedField.inv (sq u))]
      _ = (sq u_prev *ₒ sq u_next) *ₒ
            ((OrderedField.inv (sq u) *ₒ (OrderedField.inv (sq u) *ₒ sq u)) *ₒ OrderedField.inv (sq u_prev)) := by
          rw [OrderedField.mul_assoc (OrderedField.inv (sq u)) (OrderedField.inv (sq u)) (sq u)]
      _ = (sq u_prev *ₒ sq u_next) *ₒ (OrderedField.inv (sq u) *ₒ OrderedField.inv (sq u_prev)) := by
          rw [inv_mul_cancel hsu, mul_one]
      _ = (sq u_next *ₒ sq u_prev) *ₒ (OrderedField.inv (sq u_prev) *ₒ OrderedField.inv (sq u)) := by
          rw [OrderedField.mul_comm (sq u_prev) (sq u_next),
              OrderedField.mul_comm (OrderedField.inv (sq u)) (OrderedField.inv (sq u_prev))]
      _ = sq u_next *ₒ (sq u_prev *ₒ (OrderedField.inv (sq u_prev) *ₒ OrderedField.inv (sq u))) :=
          OrderedField.mul_assoc _ _ _
      _ = sq u_next *ₒ ((sq u_prev *ₒ OrderedField.inv (sq u_prev)) *ₒ OrderedField.inv (sq u)) := by
          rw [← OrderedField.mul_assoc (sq u_prev)]
      _ = sq u_next *ₒ OrderedField.inv (sq u) := by
          rw [OrderedField.mul_inv_cancel (sq u_prev) hsp, OrderedField.one_mul]

  have hpart2 : (sq u_next /ₒ sq u) *ₒ x1 <ₒ z := by
    have hxy_gt : (sq u /ₒ sq u_prev) *ₒ x1 <ₒ (x1 *ₒ x2) /ₒ y := by
      have hdiv2 := div_lt_div_of_pos_right hr2 hy
      rw [mul_div_cancel (ne_zero_of_pos hy)] at hdiv2
      have hm := mul_lt_mul_of_pos_right hdiv2 hx1_pos
      have heqR : (x2 /ₒ y) *ₒ x1 = (x1 *ₒ x2) /ₒ y := by
        change (x2 *ₒ OrderedField.inv y) *ₒ x1 = (x1 *ₒ x2) *ₒ OrderedField.inv y
        rw [OrderedField.mul_comm (x2 *ₒ OrderedField.inv y) x1, ← OrderedField.mul_assoc]
      rw [heqR] at hm
      exact hm
    have hprod := mul_lt_mul (OrderedField.mul_pos hrat_pos hrat_pos)
      (OrderedField.mul_pos (div_pos hsq_u hsq_p) hx1_pos) h12 hxy_gt
    rw [hfactor x1 x2 hx1_pos hx2_pos, hsq_rat, ← OrderedField.mul_assoc, halg_cancel] at hprod
    exact OrderedField.lt_trans hprod hz

  have hpart3 : (sq u_next /ₒ sq u) *ₒ x2 <ₒ z := by
    have hxy_gt : (sq u /ₒ sq u_prev) *ₒ x2 <ₒ (x1 *ₒ x2) /ₒ y := by
      have hdiv1 := div_lt_div_of_pos_right hr1 hy
      rw [mul_div_cancel (ne_zero_of_pos hy)] at hdiv1
      have hm := mul_lt_mul_of_pos_right hdiv1 hx2_pos
      have heqR : (x1 /ₒ y) *ₒ x2 = (x1 *ₒ x2) /ₒ y := by
        change (x1 *ₒ OrderedField.inv y) *ₒ x2 = (x1 *ₒ x2) *ₒ OrderedField.inv y
        rw [OrderedField.mul_assoc, OrderedField.mul_comm (OrderedField.inv y) x2, ← OrderedField.mul_assoc]
      rw [heqR] at hm
      exact hm
    have hprod := mul_lt_mul (OrderedField.mul_pos hrat_pos hrat_pos)
      (OrderedField.mul_pos (div_pos hsq_u hsq_p) hx2_pos) h12 hxy_gt
    rw [hfactor x1 x2 hx1_pos hx2_pos, hsq_rat, ← OrderedField.mul_assoc, halg_cancel] at hprod
    exact OrderedField.lt_trans hprod hz

  have hpart1 : sq u_next <ₒ z := by
    have hlift : sq u_next <ₒ (sq u_next /ₒ sq u) *ₒ x1 := by
      have hm := mul_lt_mul_of_pos_left hx1 (div_pos hsq_n hsq_u)
      rw [div_mul_cancel (ne_zero_of_pos hsq_u)] at hm
      exact hm
    exact OrderedField.lt_trans hlift hpart2

  exact ⟨hpart1, hpart2, hpart3⟩

/-- Gauge-renormalization relaxation step (Eq. 3.10 of the manuscript):
    Given `g1 >= 1`, `g2 >= 1`, `g_prev > 0`, `g_next = (g1 * g2) / g_prev`,
    and raw octahedron super-solution `R_next > (R1 - 1) * (R2 - 1) / R_prev` with
    `R1 > g1`, `R2 > g2`, `R_prev > 0`, the gauge-renormalized ratios `rt = R / g`
    satisfy `rt_next > (rt1 - 1) * (rt2 - 1) / rt_prev`. -/
theorem octahedron_gauge_reduction (R1 R2 R_prev R_next g1 g2 g_prev g_next : F)
    (hg1 : oneF ≤ₒ g1) (hg2 : oneF ≤ₒ g2) (hgp : zeroF <ₒ g_prev)
    (hg_next : g_next = (g1 *ₒ g2) /ₒ g_prev)
    (hR1 : g1 <ₒ R1) (hR2 : g2 <ₒ R2) (hRp : zeroF <ₒ R_prev)
    (hraw : ((R1 -ₒ oneF) *ₒ (R2 -ₒ oneF)) /ₒ R_prev <ₒ R_next) :
    (((R1 /ₒ g1) -ₒ oneF) *ₒ ((R2 /ₒ g2) -ₒ oneF)) /ₒ (R_prev /ₒ g_prev) <ₒ R_next /ₒ g_next := by
  have hg1_pos : zeroF <ₒ g1 := lt_of_lt_of_le OrderedField.zero_lt_one hg1
  have hg2_pos : zeroF <ₒ g2 := lt_of_lt_of_le OrderedField.zero_lt_one hg2
  have hgn_pos : zeroF <ₒ g_next := by
    rw [hg_next]; exact div_pos (OrderedField.mul_pos hg1_pos hg2_pos) hgp
  have h1 : (R1 /ₒ g1) -ₒ oneF ≤ₒ (R1 -ₒ oneF) /ₒ g1 := by
    rw [div_sub_one]
    exact sub_le_sub_left (inv_le_one hg1) (R1 /ₒ g1)
  have h2 : (R2 /ₒ g2) -ₒ oneF ≤ₒ (R2 -ₒ oneF) /ₒ g2 := by
    rw [div_sub_one]
    exact sub_le_sub_left (inv_le_one hg2) (R2 /ₒ g2)
  have hrt1_gt1 : oneF <ₒ R1 /ₒ g1 := by
    have h := div_lt_div_of_pos_right hR1 hg1_pos
    rw [div_self (ne_zero_of_pos hg1_pos)] at h
    exact h
  have hrt2_gt1 : oneF <ₒ R2 /ₒ g2 := by
    have h := div_lt_div_of_pos_right hR2 hg2_pos
    rw [div_self (ne_zero_of_pos hg2_pos)] at h
    exact h
  have hpos1 : zeroF <ₒ (R1 /ₒ g1) -ₒ oneF := lt_iff_sub_pos.mp hrt1_gt1
  have hpos2 : zeroF <ₒ (R2 /ₒ g2) -ₒ oneF := lt_iff_sub_pos.mp hrt2_gt1
  have hpos1R : zeroF <ₒ (R1 -ₒ oneF) /ₒ g1 := lt_of_lt_of_le hpos1 h1
  have hmul := mul_le_mul (le_of_lt hpos1R) (le_of_lt hpos2) h1 h2
  have hdiv := div_le_div_of_pos_right hmul (div_pos hRp hgp)
  have hraw_div := div_lt_div_of_pos_right hraw hgn_pos
  have heq : (((R1 -ₒ oneF) /ₒ g1) *ₒ ((R2 -ₒ oneF) /ₒ g2)) /ₒ (R_prev /ₒ g_prev) =
             (((R1 -ₒ oneF) *ₒ (R2 -ₒ oneF)) /ₒ R_prev) /ₒ g_next := by
    rw [hg_next]
    change (((R1 -ₒ oneF) *ₒ OrderedField.inv g1) *ₒ ((R2 -ₒ oneF) *ₒ OrderedField.inv g2)) *ₒ
           OrderedField.inv (R_prev *ₒ OrderedField.inv g_prev) =
           (((R1 -ₒ oneF) *ₒ (R2 -ₒ oneF)) *ₒ OrderedField.inv R_prev) *ₒ
           OrderedField.inv ((g1 *ₒ g2) *ₒ OrderedField.inv g_prev)
    have h1n := ne_zero_of_pos hg1_pos
    have h2n := ne_zero_of_pos hg2_pos
    have hpn := ne_zero_of_pos hgp
    have hrn := ne_zero_of_pos hRp
    have hipn : OrderedField.inv g_prev ≠ zeroF := ne_zero_of_pos (inv_pos hgp)
    have h12n : g1 *ₒ g2 ≠ zeroF := ne_zero_of_pos (OrderedField.mul_pos hg1_pos hg2_pos)
    rw [inv_mul_eq hrn hipn, inv_mul_eq h12n hipn, inv_mul_eq h1n h2n, inv_inv hpn]
    have hA : ((R1 -ₒ oneF) *ₒ OrderedField.inv g1) *ₒ ((R2 -ₒ oneF) *ₒ OrderedField.inv g2) =
              ((R1 -ₒ oneF) *ₒ (R2 -ₒ oneF)) *ₒ (OrderedField.inv g1 *ₒ OrderedField.inv g2) := by
      calc ((R1 -ₒ oneF) *ₒ OrderedField.inv g1) *ₒ ((R2 -ₒ oneF) *ₒ OrderedField.inv g2)
          = (R1 -ₒ oneF) *ₒ (OrderedField.inv g1 *ₒ ((R2 -ₒ oneF) *ₒ OrderedField.inv g2)) :=
            OrderedField.mul_assoc _ _ _
        _ = (R1 -ₒ oneF) *ₒ (((R2 -ₒ oneF) *ₒ OrderedField.inv g1) *ₒ OrderedField.inv g2) := by
            rw [← OrderedField.mul_assoc (OrderedField.inv g1), OrderedField.mul_comm (OrderedField.inv g1)]
        _ = (R1 -ₒ oneF) *ₒ ((R2 -ₒ oneF) *ₒ (OrderedField.inv g1 *ₒ OrderedField.inv g2)) := by
            rw [OrderedField.mul_assoc (R2 -ₒ oneF)]
        _ = ((R1 -ₒ oneF) *ₒ (R2 -ₒ oneF)) *ₒ (OrderedField.inv g1 *ₒ OrderedField.inv g2) :=
            (OrderedField.mul_assoc _ _ _).symm
    rw [hA]
    calc (((R1 -ₒ oneF) *ₒ (R2 -ₒ oneF)) *ₒ (OrderedField.inv g1 *ₒ OrderedField.inv g2)) *ₒ
           (OrderedField.inv R_prev *ₒ g_prev)
        = ((R1 -ₒ oneF) *ₒ (R2 -ₒ oneF)) *ₒ
            ((OrderedField.inv g1 *ₒ OrderedField.inv g2) *ₒ (OrderedField.inv R_prev *ₒ g_prev)) :=
          OrderedField.mul_assoc _ _ _
      _ = ((R1 -ₒ oneF) *ₒ (R2 -ₒ oneF)) *ₒ
            ((OrderedField.inv R_prev *ₒ (OrderedField.inv g1 *ₒ OrderedField.inv g2)) *ₒ g_prev) := by
          rw [← OrderedField.mul_assoc (OrderedField.inv g1 *ₒ OrderedField.inv g2),
              OrderedField.mul_comm (OrderedField.inv g1 *ₒ OrderedField.inv g2) (OrderedField.inv R_prev)]
      _ = ((R1 -ₒ oneF) *ₒ (R2 -ₒ oneF)) *ₒ
            (OrderedField.inv R_prev *ₒ ((OrderedField.inv g1 *ₒ OrderedField.inv g2) *ₒ g_prev)) := by
          rw [OrderedField.mul_assoc (OrderedField.inv R_prev)]
      _ = (((R1 -ₒ oneF) *ₒ (R2 -ₒ oneF)) *ₒ OrderedField.inv R_prev) *ₒ
            ((OrderedField.inv g1 *ₒ OrderedField.inv g2) *ₒ g_prev) :=
          (OrderedField.mul_assoc _ _ _).symm
  rw [heq] at hdiv
  exact lt_of_le_of_lt hdiv hraw_div

/-- Full Arbitrary-Horizon Grid Induction over any ordered field `F` (including `R`). -/
theorem full_grid_induction (L : Nat) (U : Nat → F) (rtilde : Nat → Nat → Nat → F)
    (hU_pos : ∀ m, m + 1 ≤ L → zeroF <ₒ U m)
    (hU_cass : ∀ m, 1 ≤ m → m + 2 ≤ L → sq (U m) -ₒ oneF = U (m - 1) *ₒ U (m + 1))
    (hr1_pos : ∀ i j, zeroF <ₒ rtilde 1 i j)
    (hbase : ∀ i j,
      sq (U 2) <ₒ rtilde 2 i j ∧
      ((sq (U 2) /ₒ sq (U 1)) *ₒ rtilde 1 i j) <ₒ rtilde 2 i j ∧
      ((sq (U 2) /ₒ sq (U 1)) *ₒ rtilde 1 (i + 1) (j + 1)) <ₒ rtilde 2 i j)
    (hrec : ∀ m i j, 2 ≤ m → m + 2 ≤ L →
      ((rtilde m i j -ₒ oneF) *ₒ (rtilde m (i + 1) (j + 1) -ₒ oneF)) /ₒ rtilde (m - 1) (i + 1) (j + 1) <ₒ
      rtilde (m + 1) i j) :
    ∀ m, 2 ≤ m → m + 1 ≤ L → ∀ i j,
      sq (U m) <ₒ rtilde m i j ∧
      ((sq (U m) /ₒ sq (U (m - 1))) *ₒ rtilde (m - 1) i j) <ₒ rtilde m i j ∧
      ((sq (U m) /ₒ sq (U (m - 1))) *ₒ rtilde (m - 1) (i + 1) (j + 1)) <ₒ rtilde m i j := by
  have hstrong : ∀ m, 2 ≤ m → m + 1 ≤ L →
      (∀ i j, zeroF <ₒ rtilde (m - 1) i j) ∧
      (∀ i j,
        sq (U m) <ₒ rtilde m i j ∧
        ((sq (U m) /ₒ sq (U (m - 1))) *ₒ rtilde (m - 1) i j) <ₒ rtilde m i j ∧
        ((sq (U m) /ₒ sq (U (m - 1))) *ₒ rtilde (m - 1) (i + 1) (j + 1)) <ₒ rtilde m i j) := by
    intro m hm2 hmL
    induction m with
    | zero => exact absurd hm2 (Nat.not_le_of_gt (Nat.succ_pos 1))
    | succ k ih =>
      cases k with
      | zero => exact absurd hm2 (Nat.not_le_of_gt (Nat.lt_succ_self 1))
      | succ r =>
        cases r with
        | zero =>
          exact ⟨hr1_pos, hbase⟩
        | succ t =>
          let m' : Nat := t + 2
          have hm'2 : 2 ≤ m' := Nat.le_add_left 2 t
          have hm'1 : 1 ≤ m' := Nat.le_trans (Nat.le_succ 1) hm'2
          have hm'L2 : m' + 2 ≤ L := hmL
          have hm'L1 : m' + 1 ≤ L := Nat.le_trans (Nat.le_succ (m' + 1)) hm'L2
          have ih_m' := ih hm'2 hm'L1
          have hUm : zeroF <ₒ U m' := hU_pos m' hm'L1
          have hrt_m'_pos : ∀ i j, zeroF <ₒ rtilde m' i j := fun i j =>
            OrderedField.lt_trans (sq_pos hUm) (ih_m'.2 i j).1
          refine ⟨hrt_m'_pos, fun i j => ?_⟩
          have h_ij := ih_m'.2 i j
          have h_i1j1 := ih_m'.2 (i + 1) (j + 1)
          have hUp : zeroF <ₒ U (m' - 1) := hU_pos (m' - 1) (by omega)
          have hUn : zeroF <ₒ U (m' + 1) := hU_pos (m' + 1) hm'L2
          exact inductive_step_chebyshev
            (U (m' - 1)) (U m') (U (m' + 1))
            (rtilde m' i j) (rtilde m' (i + 1) (j + 1)) (rtilde (m' - 1) (i + 1) (j + 1))
            (rtilde (m' + 1) i j)
            hUp hUm hUn (ih_m'.1 (i + 1) (j + 1))
            (hU_cass m' hm'1 hm'L2)
            h_ij.1 h_i1j1.1
            h_ij.2.2 h_i1j1.2.1
            (hrec m' i j hm'2 hm'L2)
  exact fun m hm2 hmL => (hstrong m hm2 hmL).2

/-- Complete Algebraic Closure of Theorem 1.1 over any ordered field `F` (directly instantiating `R`
    at `c = 2 cos(pi / (L + 1))` and arbitrary real normalized exponents `(alpha~, beta~)`):
    Given `L`, `c : F` with `chebU c 1 > 1`, `chebU c m > 1` (`1 <= m <= L - 2`), `chebU c m > 0` (`m <= L - 1`),
    gauge profiles `pA, pB : Nat -> Nat -> F` with `gaugeFactor pA pB m i j >= 1`,
    and raw cross-ratio grid `R : Nat -> Nat -> Nat -> F` satisfying Form (I) at level `m = 1`
    and the raw octahedron super-solution inequalities at levels `1 <= m <= L - 2`,
    every level `2 <= m <= L - 1` satisfies `R m i j > (chebU c m)^2 * gaugeFactor pA pB m i j`. -/
theorem theorem1_algebraic_engine (L : Nat) (c : F)
    (pA pB : Nat → Nat → F) (R : Nat → Nat → Nat → F)
    (hc_gt1 : oneF <ₒ c)
    (hU_pos : ∀ m, m + 1 ≤ L → zeroF <ₒ chebU c m)
    (hU_gt1 : ∀ m, 1 ≤ m → m + 2 ≤ L → oneF <ₒ chebU c m)
    (hpA : ∀ i j, zeroF <ₒ pA i j)
    (hpB : ∀ i j, zeroF <ₒ pB i j)
    (hg_ge1 : ∀ m i j, 1 ≤ m → oneF ≤ₒ gaugeFactor pA pB m i j)
    (hform1 : ∀ i j, oneF +ₒ (chebU c 2 *ₒ gaugeFactor pA pB 1 i j) ≤ₒ R 1 i j)
    (hraw_base : ∀ i j,
      ((R 1 i j -ₒ oneF) *ₒ (R 1 (i + 1) (j + 1) -ₒ oneF)) /ₒ gaugeFactor pA pB 0 (i + 1) (j + 1) <ₒ
      R 2 i j)
    (hraw_step : ∀ m i j, 2 ≤ m → m + 2 ≤ L →
      ((R m i j -ₒ oneF) *ₒ (R m (i + 1) (j + 1) -ₒ oneF)) /ₒ R (m - 1) (i + 1) (j + 1) <ₒ
      R (m + 1) i j) :
    ∀ m, 2 ≤ m → m + 1 ≤ L → ∀ i j,
      sq (chebU c m) *ₒ gaugeFactor pA pB m i j <ₒ R m i j := by
  let g := gaugeFactor pA pB
  let rt : Nat → Nat → Nat → F := fun m i j => R m i j /ₒ g m i j
  have hg_pos : ∀ m i j, zeroF <ₒ g m i j := fun m i j => OrderedField.mul_pos (hpA i j) (hpB (i + m) (j + m))
  have hU2_def : chebU c 2 = sq (chebU c 1) -ₒ oneF := rfl
  have hU2_pos : zeroF <ₒ chebU c 2 := by
    rw [hU2_def]; exact lt_iff_sub_pos.mp (one_lt_sq hc_gt1)
  have hR1_pos : ∀ i j, zeroF <ₒ R 1 i j := by
    intro i j
    have hg1 := hg_ge1 1 i j (Nat.le_refl 1)
    have h1 := hform1 i j
    have hp : zeroF <ₒ chebU c 2 *ₒ g 1 i j :=
      OrderedField.mul_pos hU2_pos (lt_of_lt_of_le OrderedField.zero_lt_one hg1)
    have h0 : oneF <ₒ oneF +ₒ (chebU c 2 *ₒ g 1 i j) := by
      have h := OrderedField.add_lt_add_left hp oneF
      rw [add_zero] at h; exact h
    exact OrderedField.lt_trans OrderedField.zero_lt_one (lt_of_lt_of_le h0 h1)

  have hbase : ∀ i j,
      sq (chebU c 2) <ₒ rt 2 i j ∧
      ((sq (chebU c 2) /ₒ sq (chebU c 1)) *ₒ rt 1 i j) <ₒ rt 2 i j ∧
      ((sq (chebU c 2) /ₒ sq (chebU c 1)) *ₒ rt 1 (i + 1) (j + 1)) <ₒ rt 2 i j := by
    intro i j
    have hg12 : (g 1 i j *ₒ g 1 (i + 1) (j + 1)) /ₒ g 0 (i + 1) (j + 1) = g 2 i j :=
      gauge_cancellation_grid pA pB hpA hpB 1 i j (Nat.le_refl 1)
    have hz : ((R 1 i j -ₒ oneF) /ₒ g 1 i j) *ₒ ((R 1 (i + 1) (j + 1) -ₒ oneF) /ₒ g 1 (i + 1) (j + 1)) <ₒ
              rt 2 i j := by
      have hdiv := div_lt_div_of_pos_right (hraw_base i j) (hg_pos 2 i j)
      have heq : (((R 1 i j -ₒ oneF) *ₒ (R 1 (i + 1) (j + 1) -ₒ oneF)) /ₒ g 0 (i + 1) (j + 1)) /ₒ g 2 i j =
                 ((R 1 i j -ₒ oneF) /ₒ g 1 i j) *ₒ ((R 1 (i + 1) (j + 1) -ₒ oneF) /ₒ g 1 (i + 1) (j + 1)) := by
        rw [← hg12]
        change (((R 1 i j -ₒ oneF) *ₒ (R 1 (i + 1) (j + 1) -ₒ oneF)) *ₒ OrderedField.inv (g 0 (i + 1) (j + 1))) *ₒ
               OrderedField.inv ((g 1 i j *ₒ g 1 (i + 1) (j + 1)) *ₒ OrderedField.inv (g 0 (i + 1) (j + 1))) =
               ((R 1 i j -ₒ oneF) *ₒ OrderedField.inv (g 1 i j)) *ₒ
               ((R 1 (i + 1) (j + 1) -ₒ oneF) *ₒ OrderedField.inv (g 1 (i + 1) (j + 1)))
        have h0n := ne_zero_of_pos (hg_pos 0 (i + 1) (j + 1))
        have h1n := ne_zero_of_pos (hg_pos 1 i j)
        have h2n := ne_zero_of_pos (hg_pos 1 (i + 1) (j + 1))
        have hi0n : OrderedField.inv (g 0 (i + 1) (j + 1)) ≠ zeroF := ne_zero_of_pos (inv_pos (hg_pos 0 (i + 1) (j + 1)))
        have h12n : g 1 i j *ₒ g 1 (i + 1) (j + 1) ≠ zeroF := ne_zero_of_pos (OrderedField.mul_pos (hg_pos 1 i j) (hg_pos 1 (i + 1) (j + 1)))
        rw [inv_mul_eq h12n hi0n, inv_mul_eq h1n h2n, inv_inv h0n]
        have hcancel0 : (OrderedField.inv (g 0 (i + 1) (j + 1))) *ₒ
                        ((OrderedField.inv (g 1 i j) *ₒ OrderedField.inv (g 1 (i + 1) (j + 1))) *ₒ
                         g 0 (i + 1) (j + 1)) =
                        OrderedField.inv (g 1 i j) *ₒ OrderedField.inv (g 1 (i + 1) (j + 1)) := by
          rw [OrderedField.mul_comm (OrderedField.inv (g 1 i j) *ₒ OrderedField.inv (g 1 (i + 1) (j + 1))) (g 0 (i + 1) (j + 1)),
              ← OrderedField.mul_assoc, inv_mul_cancel h0n, OrderedField.one_mul]
        rw [OrderedField.mul_assoc, hcancel0]
        calc ((R 1 i j -ₒ oneF) *ₒ (R 1 (i + 1) (j + 1) -ₒ oneF)) *ₒ
               (OrderedField.inv (g 1 i j) *ₒ OrderedField.inv (g 1 (i + 1) (j + 1)))
            = (R 1 i j -ₒ oneF) *ₒ ((R 1 (i + 1) (j + 1) -ₒ oneF) *ₒ
                (OrderedField.inv (g 1 i j) *ₒ OrderedField.inv (g 1 (i + 1) (j + 1)))) :=
              OrderedField.mul_assoc _ _ _
          _ = (R 1 i j -ₒ oneF) *ₒ ((OrderedField.inv (g 1 i j) *ₒ (R 1 (i + 1) (j + 1) -ₒ oneF)) *ₒ
                OrderedField.inv (g 1 (i + 1) (j + 1))) := by
              rw [← OrderedField.mul_assoc (R 1 (i + 1) (j + 1) -ₒ oneF),
                  OrderedField.mul_comm (R 1 (i + 1) (j + 1) -ₒ oneF) (OrderedField.inv (g 1 i j))]
          _ = (R 1 i j -ₒ oneF) *ₒ (OrderedField.inv (g 1 i j) *ₒ
                ((R 1 (i + 1) (j + 1) -ₒ oneF) *ₒ OrderedField.inv (g 1 (i + 1) (j + 1)))) := by
              rw [OrderedField.mul_assoc (OrderedField.inv (g 1 i j))]
          _ = ((R 1 i j -ₒ oneF) *ₒ OrderedField.inv (g 1 i j)) *ₒ
                ((R 1 (i + 1) (j + 1) -ₒ oneF) *ₒ OrderedField.inv (g 1 (i + 1) (j + 1))) :=
              (OrderedField.mul_assoc _ _ _).symm
      rw [heq] at hdiv
      exact hdiv
    exact base_step_form1 (chebU c 1) (chebU c 2) (g 1 i j) (g 1 (i + 1) (j + 1))
      (R 1 i j) (R 1 (i + 1) (j + 1)) (rt 2 i j)
      hc_gt1 hU2_def (hg_ge1 1 i j (Nat.le_refl 1)) (hg_ge1 1 (i + 1) (j + 1) (Nat.le_refl 1))
      (hform1 i j) (hform1 (i + 1) (j + 1)) hz

  -- Induction simultaneously carrying positivity at level (m - 1) and the normalized bounds at level m
  have hmain : ∀ m, 2 ≤ m → m + 1 ≤ L →
      (∀ i j, zeroF <ₒ R (m - 1) i j) ∧
      (∀ i j,
        sq (chebU c m) <ₒ rt m i j ∧
        ((sq (chebU c m) /ₒ sq (chebU c (m - 1))) *ₒ rt (m - 1) i j) <ₒ rt m i j ∧
        ((sq (chebU c m) /ₒ sq (chebU c (m - 1))) *ₒ rt (m - 1) (i + 1) (j + 1)) <ₒ rt m i j) := by
    intro m hm2 hmL
    induction m with
    | zero => exact absurd hm2 (Nat.not_le_of_gt (Nat.succ_pos 1))
    | succ k ih =>
      cases k with
      | zero => exact absurd hm2 (Nat.not_le_of_gt (Nat.lt_succ_self 1))
      | succ r =>
        cases r with
        | zero => exact ⟨hR1_pos, hbase⟩
        | succ t =>
          let m' : Nat := t + 2
          have hm'2 : 2 ≤ m' := Nat.le_add_left 2 t
          have hm'1 : 1 ≤ m' := Nat.le_trans (Nat.le_succ 1) hm'2
          have hm'L2 : m' + 2 ≤ L := hmL
          have hm'L1 : m' + 1 ≤ L := Nat.le_trans (Nat.le_succ (m' + 1)) hm'L2
          have ih_m' := ih hm'2 hm'L1
          have hUm' : zeroF <ₒ chebU c m' := hU_pos m' hm'L1
          have hRm'_pos : ∀ i j, zeroF <ₒ R m' i j := by
            intro i j
            have hrt_p : zeroF <ₒ rt m' i j := OrderedField.lt_trans (sq_pos hUm') (ih_m'.2 i j).1
            have hm := OrderedField.mul_pos hrt_p (hg_pos m' i j)
            rw [div_mul_cancel (ne_zero_of_pos (hg_pos m' i j))] at hm
            exact hm
          refine ⟨hRm'_pos, fun i j => ?_⟩
          have h_ij := ih_m'.2 i j
          have h_i1j1 := ih_m'.2 (i + 1) (j + 1)
          have hU_m'_gt1 : oneF <ₒ chebU c m' := hU_gt1 m' hm'1 hm'L2
          have hsq_m'_gt1 : oneF <ₒ sq (chebU c m') := one_lt_sq hU_m'_gt1
          have hR_ij_gt_g : g m' i j <ₒ R m' i j := by
            have hgt1 : oneF <ₒ rt m' i j := OrderedField.lt_trans hsq_m'_gt1 h_ij.1
            have hm := mul_lt_mul_of_pos_right hgt1 (hg_pos m' i j)
            rw [OrderedField.one_mul, div_mul_cancel (ne_zero_of_pos (hg_pos m' i j))] at hm
            exact hm
          have hR_i1j1_gt_g : g m' (i + 1) (j + 1) <ₒ R m' (i + 1) (j + 1) := by
            have hgt1 : oneF <ₒ rt m' (i + 1) (j + 1) := OrderedField.lt_trans hsq_m'_gt1 h_i1j1.1
            have hm := mul_lt_mul_of_pos_right hgt1 (hg_pos m' (i + 1) (j + 1))
            rw [OrderedField.one_mul, div_mul_cancel (ne_zero_of_pos (hg_pos m' (i + 1) (j + 1)))] at hm
            exact hm
          have hRp_pos : zeroF <ₒ R (m' - 1) (i + 1) (j + 1) := ih_m'.1 (i + 1) (j + 1)
          have hred := octahedron_gauge_reduction
            (R m' i j) (R m' (i + 1) (j + 1)) (R (m' - 1) (i + 1) (j + 1)) (R (m' + 1) i j)
            (g m' i j) (g m' (i + 1) (j + 1)) (g (m' - 1) (i + 1) (j + 1)) (g (m' + 1) i j)
            (hg_ge1 m' i j hm'1) (hg_ge1 m' (i + 1) (j + 1) hm'1) (hg_pos (m' - 1) (i + 1) (j + 1))
            (gauge_cancellation_grid pA pB hpA hpB m' i j hm'1).symm
            hR_ij_gt_g hR_i1j1_gt_g hRp_pos
            (hraw_step m' i j hm'2 hm'L2)
          have hcass : sq (chebU c m') -ₒ oneF = chebU c (m' - 1) *ₒ chebU c (m' + 1) := by
            have h := cassini_identity c (m' - 1)
            have he1 : m' - 1 + 1 = m' := by omega
            have he2 : m' - 1 + 2 = m' + 1 := by omega
            rw [he1, he2] at h
            exact h
          exact inductive_step_chebyshev
            (chebU c (m' - 1)) (chebU c m') (chebU c (m' + 1))
            (rt m' i j) (rt m' (i + 1) (j + 1)) (rt (m' - 1) (i + 1) (j + 1)) (rt (m' + 1) i j)
            (hU_pos (m' - 1) (by omega)) hUm' (hU_pos (m' + 1) hm'L2)
            (div_pos hRp_pos (hg_pos (m' - 1) (i + 1) (j + 1)))
            hcass h_ij.1 h_i1j1.1 h_ij.2.2 h_i1j1.2.1 hred

  intro m hm2 hmL i j
  have h := ((hmain m hm2 hmL).2 i j).1
  have hm := mul_lt_mul_of_pos_right h (hg_pos m i j)
  rw [div_mul_cancel (ne_zero_of_pos (hg_pos m i j))] at hm
  exact hm

end OF

/-! ## Section 5: Constructive Model `RatQ` Certifying Consistency of `OrderedField` -/

structure RawRat where
  num : Int
  den : Int
  den_pos : 0 < den

namespace RawRat

def equiv (a b : RawRat) : Prop := a.num * b.den = b.num * a.den

def zero : RawRat := ⟨0, 1, by omega⟩
def one : RawRat := ⟨1, 1, by omega⟩

def add (a b : RawRat) : RawRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def neg (a : RawRat) : RawRat := ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def inv (a : RawRat) : RawRat :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else zero

def lt (a b : RawRat) : Prop := a.num * b.den < b.num * a.den

theorem add_resp {a₁ a₂ b₁ b₂ : RawRat} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (add a₁ b₁) (add a₂ b₂) := by
  simp only [equiv, add] at *
  have h1 : a₁.num * a₂.den * (b₁.den * b₂.den) = a₂.num * a₁.den * (b₁.den * b₂.den) :=
    congrArg (· * (b₁.den * b₂.den)) ha
  have h2 : b₁.num * b₂.den * (a₁.den * a₂.den) = b₂.num * b₁.den * (a₁.den * a₂.den) :=
    congrArg (· * (a₁.den * a₂.den)) hb
  rw [Int.add_mul, Int.add_mul]
  have e1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₁.num * a₂.den * (b₁.den * b₂.den) := by ac_rfl
  have e2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₁.num * b₂.den * (a₁.den * a₂.den) := by ac_rfl
  have e3 : a₂.num * b₂.den * (a₁.den * b₁.den) = a₂.num * a₁.den * (b₁.den * b₂.den) := by ac_rfl
  have e4 : b₂.num * a₂.den * (a₁.den * b₁.den) = b₂.num * b₁.den * (a₁.den * a₂.den) := by ac_rfl
  omega

theorem neg_resp {a₁ a₂ : RawRat} (ha : equiv a₁ a₂) : equiv (neg a₁) (neg a₂) := by
  simp only [equiv, neg, Int.neg_mul] at *
  omega

theorem mul_resp {a₁ a₂ b₁ b₂ : RawRat} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (mul a₁ b₁) (mul a₂ b₂) := by
  simp only [equiv, mul] at *
  have h1 : (a₁.num * a₂.den) * (b₁.num * b₂.den) = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by
    rw [ha, hb]
  have eL : a₁.num * b₁.num * (a₂.den * b₂.den) = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by ac_rfl
  have eR : a₂.num * b₂.num * (a₁.den * b₁.den) = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by ac_rfl
  omega

theorem inv_resp {a₁ a₂ : RawRat} (ha : equiv a₁ a₂) : equiv (inv a₁) (inv a₂) := by
  simp only [equiv] at ha
  unfold inv
  by_cases h1 : 0 < a₁.num
  · have h2 : 0 < a₂.num := by
      have hp : 0 < a₂.num * a₁.den := by rw [← ha]; exact Int.mul_pos h1 a₂.den_pos
      by_cases hc : 0 < a₂.num
      · exact hc
      · have hle : a₂.num ≤ 0 := by omega
        have hnp : a₂.num * a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt a₁.den_pos)
        omega
    simp only [h1, h2, dite_true, equiv]
    have eL : a₁.den * a₂.num = a₂.num * a₁.den := Int.mul_comm _ _
    have eR : a₂.den * a₁.num = a₁.num * a₂.den := Int.mul_comm _ _
    omega
  · by_cases h1n : a₁.num < 0
    · have h2pos : ¬ (0 < a₂.num) := by
        intro hc
        have hp : 0 < a₂.num * a₁.den := Int.mul_pos hc a₁.den_pos
        have hn : a₁.num * a₂.den < 0 := Int.mul_neg_of_neg_of_pos h1n a₂.den_pos
        omega
      have h2n : a₂.num < 0 := by
        have hn : a₂.num * a₁.den < 0 := by rw [← ha]; exact Int.mul_neg_of_neg_of_pos h1n a₂.den_pos
        by_cases hc : a₂.num < 0
        · exact hc
        · have hge : 0 ≤ a₂.num := by omega
          have hnn : 0 ≤ a₂.num * a₁.den := Int.mul_nonneg hge (Int.le_of_lt a₁.den_pos)
          omega
      simp only [h1, h1n, h2pos, h2n, dite_false, dite_true, equiv, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have eL : a₁.den * a₂.num = a₂.num * a₁.den := Int.mul_comm _ _
      have eR : a₂.den * a₁.num = a₁.num * a₂.den := Int.mul_comm _ _
      omega
    · have h1z : a₁.num = 0 := by omega
      have h2z : a₂.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        by_cases hc : a₂.num = 0
        · exact hc
        · by_cases hp : 0 < a₂.num
          · have := Int.mul_pos hp a₁.den_pos; omega
          · have hn : a₂.num < 0 := by omega
            have := Int.mul_neg_of_neg_of_pos hn a₁.den_pos; omega
      have h2p : ¬ (0 < a₂.num) := by omega
      have h2n : ¬ (a₂.num < 0) := by omega
      simp only [h1, h1n, h2p, h2n, dite_false, equiv, zero]

theorem lt_resp {a₁ a₂ b₁ b₂ : RawRat} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    lt a₁ b₁ = lt a₂ b₂ := by
  apply propext
  simp only [equiv, lt] at *
  have fwd : ∀ (x₁ x₂ y₁ y₂ : RawRat),
      x₁.num * x₂.den = x₂.num * x₁.den →
      y₁.num * y₂.den = y₂.num * y₁.den →
      x₁.num * y₁.den < y₁.num * x₁.den →
      x₂.num * y₂.den < y₂.num * x₂.den := by
    intro x₁ x₂ y₁ y₂ hx hy hlt
    have hpos : 0 < x₂.den * y₂.den := Int.mul_pos x₂.den_pos y₂.den_pos
    have h1 := Int.mul_lt_mul_of_pos_right hlt hpos
    have eL : x₁.num * y₁.den * (x₂.den * y₂.den) = (x₁.num * x₂.den) * (y₁.den * y₂.den) := by ac_rfl
    have eR : y₁.num * x₁.den * (x₂.den * y₂.den) = (y₁.num * y₂.den) * (x₁.den * x₂.den) := by ac_rfl
    rw [eL, eR, hx, hy] at h1
    have eL2 : x₂.num * x₁.den * (y₁.den * y₂.den) = (x₂.num * y₂.den) * (x₁.den * y₁.den) := by ac_rfl
    have eR2 : y₂.num * y₁.den * (x₁.den * x₂.den) = (y₂.num * x₂.den) * (x₁.den * y₁.den) := by ac_rfl
    rw [eL2, eR2] at h1
    exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt (Int.mul_pos x₁.den_pos y₁.den_pos))
  exact ⟨fwd a₁ a₂ b₁ b₂ ha hb, fwd a₂ a₁ b₂ b₁ ha.symm hb.symm⟩

end RawRat

/-- Exact rational field `RatQ = Quot RawRat.equiv`, proving consistency of `OrderedField`
    using strictly `{propext, Quot.sound}`. -/
def RatQ : Type := Quot RawRat.equiv

namespace RatQ

def mk (r : RawRat) : RatQ := Quot.mk RawRat.equiv r
def zero : RatQ := mk RawRat.zero
def one : RatQ := mk RawRat.one

def add (a b : RatQ) : RatQ :=
  Quot.lift
    (fun x => Quot.lift (fun y => mk (RawRat.add x y))
      (fun _ _ hb => Quot.sound (RawRat.add_resp rfl hb)) b)
    (fun _ _ ha => by
      induction b using Quot.ind with
      | _ y => exact Quot.sound (RawRat.add_resp ha rfl)) a

def neg : RatQ → RatQ :=
  Quot.lift (fun a => mk (RawRat.neg a)) (fun _ _ ha => Quot.sound (RawRat.neg_resp ha))

def mul (a b : RatQ) : RatQ :=
  Quot.lift
    (fun x => Quot.lift (fun y => mk (RawRat.mul x y))
      (fun _ _ hb => Quot.sound (RawRat.mul_resp rfl hb)) b)
    (fun _ _ ha => by
      induction b using Quot.ind with
      | _ y => exact Quot.sound (RawRat.mul_resp ha rfl)) a

def inv : RatQ → RatQ :=
  Quot.lift (fun a => mk (RawRat.inv a)) (fun _ _ ha => Quot.sound (RawRat.inv_resp ha))

def lt (a b : RatQ) : Prop :=
  Quot.lift
    (fun x => Quot.lift (fun y => RawRat.lt x y)
      (fun _ _ hb => RawRat.lt_resp rfl hb) b)
    (fun _ _ ha => by
      induction b using Quot.ind with
      | _ y => exact RawRat.lt_resp ha rfl) a

instance : OrderedField RatQ where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  inv := inv
  lt := lt
  add_assoc := by
    intro a b c
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply Quot.sound
    simp only [RawRat.equiv, RawRat.add, Int.add_mul]
    have e1 : x.num * y.den * z.den * (x.den * (y.den * z.den)) =
              x.num * (y.den * z.den) * (x.den * y.den * z.den) := by ac_rfl
    have e2 : y.num * x.den * z.den * (x.den * (y.den * z.den)) =
              y.num * z.den * x.den * (x.den * y.den * z.den) := by ac_rfl
    have e3 : z.num * (x.den * y.den) * (x.den * (y.den * z.den)) =
              z.num * y.den * x.den * (x.den * y.den * z.den) := by ac_rfl
    omega
  add_comm := by
    intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply Quot.sound
    simp only [RawRat.equiv, RawRat.add]
    have e1 : x.den * y.den = y.den * x.den := Int.mul_comm _ _
    have e2 : x.num * y.den + y.num * x.den = y.num * x.den + x.num * y.den := Int.add_comm _ _
    rw [e1, e2]
  zero_add := by
    intro a
    induction a using Quot.ind with | _ x =>
    apply Quot.sound
    simp only [RawRat.equiv, RawRat.add, RawRat.zero, Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_left_neg := by
    intro a
    induction a using Quot.ind with | _ x =>
    apply Quot.sound
    simp only [RawRat.equiv, RawRat.add, RawRat.neg, RawRat.zero, Int.neg_mul, Int.zero_mul, Int.mul_one]
    omega
  mul_assoc := by
    intro a b c
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply Quot.sound
    simp only [RawRat.equiv, RawRat.mul]
    ac_rfl
  mul_comm := by
    intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply Quot.sound
    simp only [RawRat.equiv, RawRat.mul]
    ac_rfl
  one_mul := by
    intro a
    induction a using Quot.ind with | _ x =>
    apply Quot.sound
    simp only [RawRat.equiv, RawRat.mul, RawRat.one, Int.one_mul]
  left_distrib := by
    intro a b c
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply Quot.sound
    simp only [RawRat.equiv, RawRat.add, RawRat.mul, Int.mul_add, Int.add_mul]
    have e1 : x.num * (y.num * z.den) * (x.den * y.den * (x.den * z.den)) =
              x.num * y.num * (x.den * z.den) * (x.den * (y.den * z.den)) := by ac_rfl
    have e2 : x.num * (z.num * y.den) * (x.den * y.den * (x.den * z.den)) =
              x.num * z.num * (x.den * y.den) * (x.den * (y.den * z.den)) := by ac_rfl
    omega
  mul_inv_cancel := by
    intro a hne
    induction a using Quot.ind with | _ x =>
    have hxne : x.num ≠ 0 := by
      intro hz
      apply hne
      apply Quot.sound
      simp only [RawRat.equiv, RawRat.zero, hz, Int.zero_mul]
    apply Quot.sound
    unfold RawRat.inv
    by_cases hp : 0 < x.num
    · simp only [hp, dite_true, RawRat.equiv, RawRat.mul, RawRat.one, Int.mul_one, Int.one_mul]
      exact Int.mul_comm _ _
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, dite_false, dite_true, RawRat.equiv, RawRat.mul, RawRat.one,
                 Int.mul_one, Int.one_mul, Int.mul_neg]
      rw [Int.mul_comm]
  zero_lt_one := by
    change RawRat.lt RawRat.zero RawRat.one
    simp only [RawRat.lt, RawRat.zero, RawRat.one]; omega
  lt_trans := by
    intro a b c h1 h2
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    change RawRat.lt x y at h1
    change RawRat.lt y z at h2
    change RawRat.lt x z
    simp only [RawRat.lt] at *
    have s1 := Int.mul_lt_mul_of_pos_right h1 z.den_pos
    have s2 := Int.mul_lt_mul_of_pos_right h2 x.den_pos
    have e1 : x.num * y.den * z.den = (x.num * z.den) * y.den := by ac_rfl
    have e2 : y.num * x.den * z.den = y.num * z.den * x.den := by ac_rfl
    have e3 : z.num * y.den * x.den = (z.num * x.den) * y.den := by ac_rfl
    have hcomb : (x.num * z.den) * y.den < (z.num * x.den) * y.den := by omega
    exact Int.lt_of_mul_lt_mul_right hcomb (Int.le_of_lt y.den_pos)
  lt_irrefl := by
    intro a h
    induction a using Quot.ind with | _ x =>
    change RawRat.lt x x at h
    simp only [RawRat.lt] at h; omega
  lt_trichotomy := by
    intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    by_cases h1 : x.num * y.den < y.num * x.den
    · exact Or.inl h1
    · by_cases h2 : x.num * y.den = y.num * x.den
      · exact Or.inr (Or.inl (Quot.sound h2))
      · exact Or.inr (Or.inr (by change RawRat.lt y x; simp only [RawRat.lt]; omega))
  add_lt_add_left := by
    intro a b h c
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    change RawRat.lt x y at h
    change RawRat.lt (RawRat.add z x) (RawRat.add z y)
    simp only [RawRat.lt, RawRat.add, Int.add_mul] at *
    have hmul := Int.mul_lt_mul_of_pos_right h (Int.mul_pos z.den_pos z.den_pos)
    have e1 : z.num * x.den * (z.den * y.den) = z.num * y.den * (z.den * x.den) := by ac_rfl
    have e2 : x.num * z.den * (z.den * y.den) = x.num * y.den * (z.den * z.den) := by ac_rfl
    have e3 : y.num * z.den * (z.den * x.den) = y.num * x.den * (z.den * z.den) := by ac_rfl
    omega
  mul_pos := by
    intro a b hx hy
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    change RawRat.lt RawRat.zero x at hx
    change RawRat.lt RawRat.zero y at hy
    change RawRat.lt RawRat.zero (RawRat.mul x y)
    simp only [RawRat.lt, RawRat.zero, RawRat.mul, Int.zero_mul, Int.mul_one] at *
    exact Int.mul_pos hx hy

end RatQ

/-! ## Section 6: Exact Determinant Formulas, Desnanot-Jacobi, and Integral Lift Identities -/

def det2 (a b c d : Int) : Int := a * d - b * c

def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11 * det2 a22 a23 a32 a33 - a12 * det2 a21 a23 a31 a33 + a13 * det2 a21 a22 a31 a32

def det4
    (a11 a12 a13 a14
     a21 a22 a23 a24
     a31 a32 a33 a34
     a41 a42 a43 a44 : Int) : Int :=
  a11 * det3 a22 a23 a24 a32 a33 a34 a42 a43 a44 -
  a12 * det3 a21 a23 a24 a31 a33 a34 a41 a43 a44 +
  a13 * det3 a21 a22 a24 a31 a32 a34 a41 a42 a44 -
  a14 * det3 a21 a22 a23 a31 a32 a33 a41 a42 a43

/-- Universal 3x3 Desnanot-Jacobi Identity over `Int`. -/
theorem desnanot_jacobi_3x3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) :
    det2 a11 a12 a21 a22 * det2 a22 a23 a32 a33 -
    det2 a12 a13 a22 a23 * det2 a21 a22 a31 a32 =
    a22 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
  unfold det3 det2
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add]
  have t1 : a11 * a22 * (a22 * a33) = a22 * (a11 * (a22 * a33)) := by ac_rfl
  have t2 : a11 * a22 * (a23 * a32) = a22 * (a11 * (a23 * a32)) := by ac_rfl
  have t3 : a12 * a21 * (a22 * a33) = a22 * (a12 * (a21 * a33)) := by ac_rfl
  have t4 : a12 * a21 * (a23 * a32) = a12 * a23 * (a21 * a32) := by ac_rfl
  have t5 : a12 * a23 * (a22 * a31) = a22 * (a12 * (a23 * a31)) := by ac_rfl
  have t6 : a13 * a22 * (a21 * a32) = a22 * (a13 * (a21 * a32)) := by ac_rfl
  have t7 : a13 * a22 * (a22 * a31) = a22 * (a13 * (a22 * a31)) := by ac_rfl
  omega

/-- Exact Universal Determinant Identity for 1-step Integral Lift `L_eps(T)` on 2x2 -> 3x3. -/
theorem lift_det_2_to_3 (t11 t12 t21 t22 e : Int) :
    det3
      1 1 1
      1 (1 + e * t11) (1 + e * (t11 + t12))
      1 (1 + e * (t11 + t21)) (1 + e * (t11 + t12 + t21 + t22)) =
    e * e * det2 t11 t12 t21 t22 := by
  unfold det3 det2
  simp only [Int.one_mul, Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_one]
  have s1 : e * t11 * (e * t22) = e * e * (t11 * t22) := by ac_rfl
  have s2 : e * t12 * (e * t21) = e * e * (t12 * t21) := by ac_rfl
  have s3 : e * t11 * (e * t12) = e * t12 * (e * t11) := by ac_rfl
  have s4 : e * t11 * (e * t21) = e * t21 * (e * t11) := by ac_rfl
  omega

/-- 4x4 Determinant-Cross-Ratio Obstruction Criterion (constructive):
    If `b22 > 0`, `m11 * m22 - m12 * m21 = b22 * detA`, and `m11 * m22 < m12 * m21`, then `detA < 0`. -/
theorem det4_neg_of_3x3_minor_gap (detA b22 m11 m12 m21 m22 : Int)
    (hb22 : 0 < b22)
    (hdj : m11 * m22 - m12 * m21 = b22 * detA)
    (hgap : m11 * m22 < m12 * m21) :
    detA < 0 := by
  have hprod : b22 * detA < 0 := by omega
  by_cases hlt : detA < 0
  · exact hlt
  · have hge : 0 ≤ detA := by omega
    have hmul : 0 ≤ b22 * detA := Int.mul_nonneg (Int.le_of_lt hb22) hge
    omega

/-! ## Section 7: Kernel-Checked Explicit Integer Witnesses for Theorems 1.2, 1.3, and Boundary `s = k` -/

def isContigTP3 (A : Fin 4 → Fin 4 → Int) : Bool :=
  let ok1 := (List.finRange 4).all fun i => (List.finRange 4).all fun j => 0 < A i j
  let ok2 := (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
    0 < det2 (A i.castSucc j.castSucc) (A i.castSucc j.succ)
             (A i.succ j.castSucc) (A i.succ j.succ)
  let ok3 := (List.finRange 2).all fun i => (List.finRange 2).all fun j =>
    0 < det3 (A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
             (A ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩)
             (A ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩)
             (A ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩)
             (A ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)
             (A ⟨i.val + 1, by omega⟩ ⟨j.val + 2, by omega⟩)
             (A ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩)
             (A ⟨i.val + 2, by omega⟩ ⟨j.val + 1, by omega⟩)
             (A ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩)
  ok1 && ok2 && ok3

def det4Mat (A : Fin 4 → Fin 4 → Int) : Int :=
  det4 (A 0 0) (A 0 1) (A 0 2) (A 0 3)
       (A 1 0) (A 1 1) (A 1 2) (A 1 3)
       (A 2 0) (A 2 1) (A 2 2) (A 2 3)
       (A 3 0) (A 3 1) (A 3 2) (A 3 3)

def contigM2 (A : Fin 4 → Fin 4 → Int) (i j : Fin 3) : Int :=
  det2 (A i.castSucc j.castSucc) (A i.castSucc j.succ)
       (A i.succ j.castSucc) (A i.succ j.succ)

def detM2 (A : Fin 4 → Fin 4 → Int) : Int :=
  det3 (contigM2 A 0 0) (contigM2 A 0 1) (contigM2 A 0 2)
       (contigM2 A 1 0) (contigM2 A 1 1) (contigM2 A 1 2)
       (contigM2 A 2 0) (contigM2 A 2 1) (contigM2 A 2 2)

/-- Explicit integer 4x4 unweighted obstruction witness (Theorem 1.3, Lambda = 100):
    Derived from `R1 = [[1001/1000, 2, 1001/1000], [2, 40000, 2], [1001/1000, 2, 1001/1000]]`
    via positive diagonal scaling (leaving all cross-ratios and minor signs invariant). -/
def A_obs_v : Fin 4 → Fin 4 → Int
  | 0, 0 => 1
  | 0, 1 => 1
  | 0, 2 => 1
  | 0, 3 => 1000000
  | 1, 0 => 1000
  | 1, 1 => 1001
  | 1, 2 => 2002
  | 1, 3 => 2004002000
  | 2, 0 => 1000
  | 2, 1 => 2002
  | 2, 2 => 160160000
  | 2, 3 => 320640320000000
  | 3, 0 => 1000000
  | 3, 1 => 2004002
  | 3, 2 => 320640320000
  | 3, 3 => 642563842561280000

/-- Kernel-checked 4x4 unweighted obstruction witness (Lambda = 100):
    strictly TP_3, Dodgson matrix M^(2)(A) itself strictly TP with all contiguous 2x2 cross-ratios > 100,
    yet det(A) < 0. -/
theorem obstruction_4x4_lambda100_witness :
    isContigTP3 A_obs_v = true ∧
    0 < detM2 A_obs_v ∧
    det4Mat A_obs_v < 0 ∧
    (∀ i j : Fin 2,
      100 * (contigM2 A_obs_v i.castSucc j.succ * contigM2 A_obs_v i.succ j.castSucc) <
      contigM2 A_obs_v i.castSucc j.castSucc * contigM2 A_obs_v i.succ j.succ) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Base 3x3 scaled Toeplitz matrix `10^7 * T_3(b=71/100, eta=1/1000)`. -/
def T3_71 : Fin 3 → Fin 3 → Int
  | 0, 0 => 10000000
  | 0, 1 => 7100000
  | 0, 2 => 5041
  | 1, 0 => 7100000
  | 1, 1 => 10000000
  | 1, 2 => 7100000
  | 2, 0 => 5041
  | 2, 1 => 7100000
  | 2, 2 => 10000000

def prefixSum3 (T : Fin 3 → Fin 3 → Int) (i j : Fin 4) : Int :=
  ((List.finRange 3).filter (fun r => r.val < i.val)).foldl
    (fun acc r => acc +
      ((List.finRange 3).filter (fun s => s.val < j.val)).foldl
        (fun acc2 s => acc2 + T r s) 0) 0

/-- Scaled integral lift `10^13 * L_{10^{-6}}(10^{-7} T3_71)`. -/
def A_sharp_k3_n4 (i j : Fin 4) : Int :=
  10000000000000 + prefixSum3 T3_71 i j

/-- Kernel-checked 4x4 sharpness witness for `(k=3, s=4, n=4)` at symmetric weights `(1/2, 1/2)`:
    strictly TP_3, det(A) < 0, and squared normalized ratios exceeding `(198/100)^2` (Form II)
    and `(98/100)^2` (Form I) versus sharp thresholds `2^2 = 4` and `1^2 = 1`. -/
theorem sharpness_k3_n4_witness :
    isContigTP3 A_sharp_k3_n4 = true ∧
    det4Mat A_sharp_k3_n4 < 0 ∧
    (∀ i j : Fin 2,
      let b00 := contigM2 A_sharp_k3_n4 i.castSucc j.castSucc
      let b01 := contigM2 A_sharp_k3_n4 i.castSucc j.succ
      let b10 := contigM2 A_sharp_k3_n4 i.succ j.castSucc
      let b11 := contigM2 A_sharp_k3_n4 i.succ j.succ
      let r1a_n := A_sharp_k3_n4 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *
                   A_sharp_k3_n4 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
      let r1a_d := A_sharp_k3_n4 ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩ *
                   A_sharp_k3_n4 ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩
      let r1b_n := A_sharp_k3_n4 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ *
                   A_sharp_k3_n4 ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
      let r1b_d := A_sharp_k3_n4 ⟨i.val + 1, by omega⟩ ⟨j.val + 2, by omega⟩ *
                   A_sharp_k3_n4 ⟨i.val + 2, by omega⟩ ⟨j.val + 1, by omega⟩
      let r2_n := b00 * b11
      let r2_d := b01 * b10
      (198 * 198) * (r2_d * r2_d) * (r1a_n * r1b_n) < (100 * 100) * (r2_n * r2_n) * (r1a_d * r1b_d) ∧
      (98 * 98) * (r2_d * r2_d) * (r1a_n * r1b_n) < (100 * 100) * ((r2_n - r2_d) * (r2_n - r2_d)) * (r1a_d * r1b_d)) := by
  refine ⟨by decide, by decide, by decide⟩

/-- Boundary `s = k` non-strict 3x3 witness: strictly TP_2, `R^{(2)}_{1,1} = 1`, `det(A) = 0`. -/
def A_boundary_3x3 : Fin 3 → Fin 3 → Int
  | 0, 0 => 2
  | 0, 1 => 2
  | 0, 2 => 2
  | 1, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 6
  | 2, 0 => 2
  | 2, 1 => 6
  | 2, 2 => 18

theorem boundary_s_eq_k_nonstrict_witness :
    (∀ i j : Fin 3, 0 < A_boundary_3x3 i j) ∧
    (∀ i j : Fin 2, 0 < det2 (A_boundary_3x3 i.castSucc j.castSucc) (A_boundary_3x3 i.castSucc j.succ)
                             (A_boundary_3x3 i.succ j.castSucc) (A_boundary_3x3 i.succ j.succ)) ∧
    det3 (A_boundary_3x3 0 0) (A_boundary_3x3 0 1) (A_boundary_3x3 0 2)
         (A_boundary_3x3 1 0) (A_boundary_3x3 1 1) (A_boundary_3x3 1 2)
         (A_boundary_3x3 2 0) (A_boundary_3x3 2 1) (A_boundary_3x3 2 2) = 0 := by
  refine ⟨by decide, by decide, by decide⟩

end HigherOrderKV
