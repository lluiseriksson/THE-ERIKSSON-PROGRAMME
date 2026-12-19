/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-4G2V3920G89PFAVZ/
  Paper: Complete Resolution of the Matthews-Winter Rank-One Conjecture for Pure-State PPT Entanglement Dilution and Exact Minimal Maximally Entangled Catalyst Dimension
  Source: papers/2026/12/4G/ARR-2026-4G2V3920G89PFAVZ/src/lean/BasicQ.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  MatthewsWinter.BasicQ
  Pure-Init constructive rational ordered field Q (zero Mathlib, zero Quotient,
  zero Classical.choice) + finite-sum engine + all-dimension Cauchy-Schwarz /
  Schur-complement PSD lemma.
-/

namespace MatthewsWinter

/-- Exact unreduced rational number num / den with den > 0. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def zero : Q := ofNat 0
def one : Q := ofNat 1
def mkRat (n : Int) (d : Nat) (hd : 0 < d) : Q := ⟨n, d, hd⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int),
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def eqv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def le (a b : Q) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : Q) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

infix:50 " ≈ " => eqv
infix:50 " ≤q " => le
infix:50 " <q " => lt
infixl:65 " +q " => add
infixl:65 " -q " => sub
infixl:70 " *q " => mul

theorem den_int_pos (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem den_int_ne_zero (a : Q) : (a.den : Int) ≠ 0 :=
  Int.ne_of_gt (den_int_pos a)

theorem zero_lt_iff (a : Q) : (zero <q a) ↔ (0 < a.num) := by
  unfold lt zero ofNat
  change (0 : Int) * (a.den : Int) < a.num * (1 : Int) ↔ 0 < a.num
  rw [Int.zero_mul, Int.mul_one]

theorem zero_le_iff (a : Q) : (zero ≤q a) ↔ (0 ≤ a.num) := by
  unfold le zero ofNat
  change (0 : Int) * (a.den : Int) ≤ a.num * (1 : Int) ↔ 0 ≤ a.num
  rw [Int.zero_mul, Int.mul_one]

def invPos (a : Q) (ha : zero <q a) : Q :=
  ⟨(a.den : Int), a.num.toNat, by
    have hnum : 0 < a.num := (zero_lt_iff a).mp ha
    omega⟩

def divPos (a b : Q) (hb : zero <q b) : Q :=
  a *q invPos b hb

theorem eqv_refl (a : Q) : a ≈ a := rfl
theorem eqv_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem eqv_trans {a b c : Q} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := den_int_ne_zero b
  apply Int.eq_of_mul_eq_mul_right hb
  calc
    a.num * ↑c.den * ↑b.den = (a.num * ↑b.den) * ↑c.den := by
      ac_rfl
    _ = (b.num * ↑a.den) * ↑c.den := by rw [hab]
    _ = (b.num * ↑c.den) * ↑a.den := by
      ac_rfl
    _ = (c.num * ↑b.den) * ↑a.den := by rw [hbc]
    _ = c.num * ↑a.den * ↑b.den := by
      ac_rfl

theorem le_refl (a : Q) : a ≤q a := Int.le_refl _

theorem le_trans {a b c : Q} (hab : a ≤q b) (hbc : b ≤q c) : a ≤q c := by
  unfold le at *
  have hb : (0 : Int) < ↑b.den := den_int_pos b
  have hc : (0 : Int) ≤ ↑c.den := Int.le_of_lt (den_int_pos c)
  have ha : (0 : Int) ≤ ↑a.den := Int.le_of_lt (den_int_pos a)
  have h1 := Int.mul_le_mul_of_nonneg_right hab hc
  have h2 := Int.mul_le_mul_of_nonneg_right hbc ha
  have e1 : a.num * ↑c.den * ↑b.den = a.num * ↑b.den * ↑c.den := by
    ac_rfl
  have e2 : b.num * ↑a.den * ↑c.den = b.num * ↑c.den * ↑a.den := by
    ac_rfl
  have e3 : c.num * ↑b.den * ↑a.den = c.num * ↑a.den * ↑b.den := by
    ac_rfl
  rw [e2] at h1; rw [e3] at h2
  have h3 : a.num * ↑c.den * ↑b.den ≤ c.num * ↑a.den * ↑b.den := by
    rw [e1]; exact Int.le_trans h1 h2
  exact Int.le_of_mul_le_mul_right h3 hb

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤q b) (hbc : b <q c) : a <q c := by
  unfold le lt at *
  have hb : (0 : Int) < ↑b.den := den_int_pos b
  have hc : (0 : Int) ≤ ↑c.den := Int.le_of_lt (den_int_pos c)
  have ha : (0 : Int) < ↑a.den := den_int_pos a
  have h1 := Int.mul_le_mul_of_nonneg_right hab hc
  have h2 := Int.mul_lt_mul_of_pos_right hbc ha
  have e1 : a.num * ↑c.den * ↑b.den = a.num * ↑b.den * ↑c.den := by
    ac_rfl
  have e2 : b.num * ↑a.den * ↑c.den = b.num * ↑c.den * ↑a.den := by
    ac_rfl
  have e3 : c.num * ↑b.den * ↑a.den = c.num * ↑a.den * ↑b.den := by
    ac_rfl
  rw [e2] at h1; rw [e3] at h2
  have h3 : a.num * ↑c.den * ↑b.den < c.num * ↑a.den * ↑b.den := by
    rw [e1]; exact Int.lt_of_le_of_lt h1 h2
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem lt_of_lt_of_le {a b c : Q} (hab : a <q b) (hbc : b ≤q c) : a <q c := by
  unfold le lt at *
  have hb : (0 : Int) < ↑b.den := den_int_pos b
  have hc : (0 : Int) < ↑c.den := den_int_pos c
  have ha : (0 : Int) ≤ ↑a.den := Int.le_of_lt (den_int_pos a)
  have h1 := Int.mul_lt_mul_of_pos_right hab hc
  have h2 := Int.mul_le_mul_of_nonneg_right hbc ha
  have e1 : a.num * ↑c.den * ↑b.den = a.num * ↑b.den * ↑c.den := by
    ac_rfl
  have e2 : b.num * ↑a.den * ↑c.den = b.num * ↑c.den * ↑a.den := by
    ac_rfl
  have e3 : c.num * ↑b.den * ↑a.den = c.num * ↑a.den * ↑b.den := by
    ac_rfl
  rw [e2] at h1; rw [e3] at h2
  have h3 : a.num * ↑c.den * ↑b.den < c.num * ↑a.den * ↑b.den := by
    rw [e1]; exact Int.lt_of_lt_of_le h1 h2
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem le_of_lt {a b : Q} (h : a <q b) : a ≤q b := Int.le_of_lt h
theorem le_of_eqv {a b : Q} (h : a ≈ b) : a ≤q b := Int.le_of_eq h
theorem le_of_eqv_left {a b c : Q} (hab : a ≈ b) (hbc : b ≤q c) : a ≤q c :=
  le_trans (le_of_eqv hab) hbc
theorem le_of_eqv_right {a b c : Q} (hab : a ≤q b) (hbc : b ≈ c) : a ≤q c :=
  le_trans hab (le_of_eqv hbc)
theorem lt_of_eqv_left {a b c : Q} (hab : a ≈ b) (hbc : b <q c) : a <q c :=
  lt_of_le_of_lt (le_of_eqv hab) hbc
theorem lt_of_eqv_right {a b c : Q} (hab : a <q b) (hbc : b ≈ c) : a <q c :=
  lt_of_lt_of_le hab (le_of_eqv hbc)

instance : Trans eqv eqv eqv := ⟨eqv_trans⟩
instance : Trans le le le := ⟨le_trans⟩
instance : Trans eqv le le := ⟨le_of_eqv_left⟩
instance : Trans le eqv le := ⟨le_of_eqv_right⟩
instance : Trans eqv lt lt := ⟨lt_of_eqv_left⟩
instance : Trans lt eqv lt := ⟨lt_of_eqv_right⟩
instance : Trans le lt lt := ⟨lt_of_le_of_lt⟩
instance : Trans lt le lt := ⟨lt_of_lt_of_le⟩

theorem add_comm (a b : Q) : a +q b ≈ b +q a := by
  unfold eqv add
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * ↑b.den), Int.mul_comm (↑b.den : Int)]

theorem add_assoc (a b c : Q) : (a +q b) +q c ≈ a +q (b +q c) := by
  unfold eqv add
  simp only [Int.natCast_mul]
  have h1 : (a.num * ↑b.den + b.num * ↑a.den) * ↑c.den + c.num * (↑a.den * ↑b.den)
          = a.num * (↑b.den * ↑c.den) + (b.num * ↑c.den + c.num * ↑b.den) * ↑a.den := by
    rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    have e1 : c.num * (↑a.den * ↑b.den) = c.num * ↑b.den * ↑a.den := by
      ac_rfl
    have e2 : b.num * (↑a.den * ↑c.den) = b.num * (↑c.den * ↑a.den) := by
      ac_rfl
    rw [e1, e2, Int.add_assoc]
  rw [h1, Int.mul_assoc]

theorem add_zero (a : Q) : a +q zero ≈ a := by
  unfold eqv add zero ofNat; simp

theorem zero_add (a : Q) : zero +q a ≈ a :=
  eqv_trans (add_comm zero a) (add_zero a)

theorem neg_congr {a b : Q} (h : a ≈ b) : neg a ≈ neg b := by
  unfold eqv neg at *
  rw [Int.neg_mul, Int.neg_mul, h]

theorem neg_neg (a : Q) : neg (neg a) ≈ a := by
  unfold eqv neg; simp

theorem add_neg_cancel (a : Q) : a +q neg a ≈ zero := by
  unfold eqv add neg zero ofNat
  change (a.num * ↑a.den + -a.num * ↑a.den) * (1 : Int) = (0 : Int) * ↑(a.den * a.den)
  rw [Int.neg_mul, Int.mul_one, Int.zero_mul]; omega

theorem neg_add (a b : Q) : neg (a +q b) ≈ neg a +q neg b := by
  unfold eqv neg add
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem mul_comm (a b : Q) : a *q b ≈ b *q a := by
  unfold eqv mul; simp only [Int.natCast_mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm (↑b.den : Int)]

theorem mul_assoc (a b c : Q) : (a *q b) *q c ≈ a *q (b *q c) := by
  unfold eqv mul; simp only [Int.natCast_mul]
  rw [Int.mul_assoc a.num, Int.mul_assoc (↑a.den : Int)]

theorem mul_one (a : Q) : a *q one ≈ a := by
  unfold eqv mul one ofNat; simp

theorem one_mul (a : Q) : one *q a ≈ a :=
  eqv_trans (mul_comm one a) (mul_one a)

theorem mul_zero (a : Q) : a *q zero ≈ zero := by
  unfold eqv mul zero ofNat; simp

theorem zero_mul (a : Q) : zero *q a ≈ zero :=
  eqv_trans (mul_comm zero a) (mul_zero a)

theorem mul_neg (a b : Q) : a *q neg b ≈ neg (a *q b) := by
  unfold eqv mul neg; simp [Int.mul_neg]

theorem neg_mul (a b : Q) : neg a *q b ≈ neg (a *q b) := by
  unfold eqv mul neg; simp [Int.neg_mul]

theorem add_congr {a b c d : Q} (hab : a ≈ b) (hcd : c ≈ d) : a +q c ≈ b +q d := by
  unfold eqv add at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a.num * ↑c.den * (↑b.den * ↑d.den) = b.num * ↑d.den * (↑a.den * ↑c.den) := by
    calc
      a.num * ↑c.den * (↑b.den * ↑d.den)
        = (a.num * ↑b.den) * (↑c.den * ↑d.den) := by ac_rfl
      _ = (b.num * ↑a.den) * (↑c.den * ↑d.den) := by rw [hab]
      _ = b.num * ↑d.den * (↑a.den * ↑c.den) := by ac_rfl
  have h2 : c.num * ↑a.den * (↑b.den * ↑d.den) = d.num * ↑b.den * (↑a.den * ↑c.den) := by
    calc
      c.num * ↑a.den * (↑b.den * ↑d.den)
        = (c.num * ↑d.den) * (↑a.den * ↑b.den) := by ac_rfl
      _ = (d.num * ↑c.den) * (↑a.den * ↑b.den) := by rw [hcd]
      _ = d.num * ↑b.den * (↑a.den * ↑c.den) := by ac_rfl
  rw [h1, h2]

theorem sub_congr {a b c d : Q} (hab : a ≈ b) (hcd : c ≈ d) : a -q c ≈ b -q d :=
  add_congr hab (neg_congr hcd)

theorem mul_congr {a b c d : Q} (hab : a ≈ b) (hcd : c ≈ d) : a *q c ≈ b *q d := by
  unfold eqv mul at *
  simp only [Int.natCast_mul]
  calc
    a.num * c.num * (↑b.den * ↑d.den)
      = (a.num * ↑b.den) * (c.num * ↑d.den) := by ac_rfl
    _ = (b.num * ↑a.den) * (d.num * ↑c.den) := by rw [hab, hcd]
    _ = b.num * d.num * (↑a.den * ↑c.den) := by ac_rfl

theorem left_distrib (a b c : Q) : a *q (b +q c) ≈ (a *q b) +q (a *q c) := by
  unfold eqv add mul; simp only [Int.natCast_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.num * ↑c.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den))
          = a.num * b.num * (↑a.den * ↑c.den) * (↑a.den * (↑b.den * ↑c.den)) := by
    ac_rfl
  have h2 : a.num * (c.num * ↑b.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den))
          = a.num * c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) := by
    ac_rfl
  rw [h1, h2]

theorem right_distrib (a b c : Q) : (a +q b) *q c ≈ (a *q c) +q (b *q c) :=
  eqv_trans (mul_comm _ _) (eqv_trans (left_distrib _ _ _) (add_congr (mul_comm _ _) (mul_comm _ _)))

theorem left_distrib_sub (a b c : Q) : a *q (b -q c) ≈ (a *q b) -q (a *q c) := by
  unfold sub
  exact eqv_trans (left_distrib a b (neg c)) (add_congr (eqv_refl _) (mul_neg a c))

theorem right_distrib_sub (a b c : Q) : (a -q b) *q c ≈ (a *q c) -q (b *q c) := by
  unfold sub
  exact eqv_trans (right_distrib a (neg b) c) (add_congr (eqv_refl _) (neg_mul b c))

theorem add_le_add {a b c d : Q} (hab : a ≤q b) (hcd : c ≤q d) : a +q c ≤q b +q d := by
  unfold le add at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have hcd_pos : (0 : Int) ≤ ↑c.den * ↑d.den :=
    Int.mul_nonneg (Int.le_of_lt (den_int_pos c)) (Int.le_of_lt (den_int_pos d))
  have hab_pos : (0 : Int) ≤ ↑a.den * ↑b.den :=
    Int.mul_nonneg (Int.le_of_lt (den_int_pos a)) (Int.le_of_lt (den_int_pos b))
  have h1 : a.num * ↑c.den * (↑b.den * ↑d.den) ≤ b.num * ↑d.den * (↑a.den * ↑c.den) := by
    have t := Int.mul_le_mul_of_nonneg_right hab hcd_pos
    have e1 : a.num * ↑c.den * (↑b.den * ↑d.den) = (a.num * ↑b.den) * (↑c.den * ↑d.den) := by
      ac_rfl
    have e2 : b.num * ↑d.den * (↑a.den * ↑c.den) = (b.num * ↑a.den) * (↑c.den * ↑d.den) := by
      ac_rfl
    rw [e1, e2]; exact t
  have h2 : c.num * ↑a.den * (↑b.den * ↑d.den) ≤ d.num * ↑b.den * (↑a.den * ↑c.den) := by
    have t := Int.mul_le_mul_of_nonneg_right hcd hab_pos
    have e1 : c.num * ↑a.den * (↑b.den * ↑d.den) = (c.num * ↑d.den) * (↑a.den * ↑b.den) := by
      ac_rfl
    have e2 : d.num * ↑b.den * (↑a.den * ↑c.den) = (d.num * ↑c.den) * (↑a.den * ↑b.den) := by
      ac_rfl
    rw [e1, e2]; exact t
  exact Int.add_le_add h1 h2

theorem mul_nonneg {a b : Q} (ha : zero ≤q a) (hb : zero ≤q b) : zero ≤q a *q b := by
  rw [zero_le_iff] at *; exact Int.mul_nonneg ha hb

theorem mul_pos {a b : Q} (ha : zero <q a) (hb : zero <q b) : zero <q a *q b := by
  rw [zero_lt_iff] at *; exact Int.mul_pos ha hb

theorem add_pos {a b : Q} (ha : zero <q a) (hb : zero <q b) : zero <q a +q b := by
  rw [zero_lt_iff] at *; dsimp [add]
  have h1 : 0 < a.num * (b.den : Int) := Int.mul_pos ha (den_int_pos b)
  have h2 : 0 < b.num * (a.den : Int) := Int.mul_pos hb (den_int_pos a)
  omega

theorem add_nonneg {a b : Q} (ha : zero ≤q a) (hb : zero ≤q b) : zero ≤q a +q b := by
  rw [zero_le_iff] at *; dsimp [add]
  have h1 : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg ha (Int.le_of_lt (den_int_pos b))
  have h2 : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hb (Int.le_of_lt (den_int_pos a))
  omega

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  match Int.le_total 0 z with
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
    have hn : 0 ≤ -z := by omega
    have h1 : 0 ≤ (-z) * (-z) := Int.mul_nonneg hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h1
    exact h1

theorem sq_nonneg (a : Q) : zero ≤q a *q a := by
  rw [zero_le_iff]; unfold mul; exact int_sq_nonneg a.num

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hbc : b ≤q c) (ha : zero ≤q a) :
    a *q b ≤q a *q c := by
  rw [zero_le_iff] at ha; unfold le mul at *; simp only [Int.natCast_mul]
  have h1 : (0 : Int) ≤ a.num * ↑a.den := Int.mul_nonneg ha (Int.le_of_lt (den_int_pos a))
  have h2 := Int.mul_le_mul_of_nonneg_left hbc h1
  have e1 : a.num * b.num * (↑a.den * ↑c.den) = (a.num * ↑a.den) * (b.num * ↑c.den) := by
    ac_rfl
  have e2 : a.num * c.num * (↑a.den * ↑b.den) = (a.num * ↑a.den) * (c.num * ↑b.den) := by
    ac_rfl
  rw [e1, e2]; exact h2

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : a ≤q b) (hc : zero ≤q c) :
    a *q c ≤q b *q c :=
  le_of_eqv_left (mul_comm _ _) (le_of_eqv_right (mul_le_mul_of_nonneg_left hab hc) (mul_comm _ _))

theorem mul_nonneg_cancel_left {a b : Q} (ha : zero <q a) (hab : zero ≤q a *q b) :
    zero ≤q b := by
  rw [zero_lt_iff] at ha; rw [zero_le_iff] at hab ⊢
  dsimp [mul] at hab
  match Int.le_total 0 b.num with
  | Or.inl h => exact h
  | Or.inr h =>
    have hlt : b.num = 0 ∨ b.num < 0 := by omega
    cases hlt with
    | inl hz => omega
    | inr hneg =>
      have hprod : a.num * b.num < 0 := Int.mul_neg_of_pos_of_neg ha hneg
      omega

theorem invPos_pos (a : Q) (ha : zero <q a) : zero <q invPos a ha := by
  rw [zero_lt_iff]; exact den_int_pos a

theorem mul_invPos_cancel (a : Q) (ha : zero <q a) : a *q invPos a ha ≈ one := by
  unfold eqv mul invPos one ofNat
  have hnum : 0 < a.num := (zero_lt_iff a).mp ha
  have hcast : (a.num.toNat : Int) = a.num := by omega
  change a.num * ↑a.den * (1 : Int) = (1 : Int) * ↑(a.den * a.num.toNat)
  rw [Int.natCast_mul, hcast, Int.mul_one, Int.one_mul, Int.mul_comm]

theorem invPos_mul_cancel (a : Q) (ha : zero <q a) : invPos a ha *q a ≈ one :=
  eqv_trans (mul_comm _ _) (mul_invPos_cancel a ha)

theorem sub_nonneg_iff (a b : Q) : (zero ≤q a -q b) ↔ (b ≤q a) := by
  unfold le sub add neg zero ofNat
  change (0 : Int) * ↑(a.den * b.den) ≤ (a.num * ↑b.den + -b.num * ↑a.den) * (1 : Int) ↔
         b.num * ↑a.den ≤ a.num * ↑b.den
  rw [Int.zero_mul, Int.mul_one, Int.neg_mul]; constructor <;> (intro h; omega)

theorem sub_pos_iff (a b : Q) : (zero <q a -q b) ↔ (b <q a) := by
  unfold lt sub add neg zero ofNat
  change (0 : Int) * ↑(a.den * b.den) < (a.num * ↑b.den + -b.num * ↑a.den) * (1 : Int) ↔
         b.num * ↑a.den < a.num * ↑b.den
  rw [Int.zero_mul, Int.mul_one, Int.neg_mul]; constructor <;> (intro h; omega)

theorem le_iff_sub_nonneg (a b : Q) : (a ≤q b) ↔ (zero ≤q b -q a) :=
  (sub_nonneg_iff b a).symm

theorem add_rearr4 (a b c d : Q) : (a +q b) +q (c +q d) ≈ (a +q c) +q (b +q d) := by
  calc
    (a +q b) +q (c +q d) ≈ a +q (b +q (c +q d)) := add_assoc a b (c +q d)
    _ ≈ a +q ((b +q c) +q d) := add_congr (eqv_refl a) (eqv_symm (add_assoc b c d))
    _ ≈ a +q ((c +q b) +q d) := add_congr (eqv_refl a) (add_congr (add_comm b c) (eqv_refl d))
    _ ≈ a +q (c +q (b +q d)) := add_congr (eqv_refl a) (add_assoc c b d)
    _ ≈ (a +q c) +q (b +q d) := eqv_symm (add_assoc a c (b +q d))

theorem sq_sub_eqv (u v : Q) :
    (u -q v) *q (u -q v) ≈ (u *q u +q v *q v) -q ((u *q v) +q (u *q v)) := by
  have h1 : (u -q v) *q (u -q v) ≈ ((u *q u) -q (u *q v)) -q ((v *q u) -q (v *q v)) := by
    calc
      (u -q v) *q (u -q v) ≈ (u *q (u -q v)) -q (v *q (u -q v)) := right_distrib_sub u v (u -q v)
      _ ≈ ((u *q u) -q (u *q v)) -q ((v *q u) -q (v *q v)) :=
            sub_congr (left_distrib_sub u u v) (left_distrib_sub v u v)
  have h2 : ((u *q u) -q (u *q v)) -q ((v *q u) -q (v *q v)) ≈
            (u *q u +q v *q v) -q ((u *q v) +q (u *q v)) := by
    unfold sub
    calc
      (u *q u +q neg (u *q v)) +q neg (v *q u +q neg (v *q v))
        ≈ (u *q u +q neg (u *q v)) +q (neg (v *q u) +q neg (neg (v *q v))) :=
            add_congr (eqv_refl _) (neg_add _ _)
      _ ≈ (u *q u +q neg (u *q v)) +q (v *q v +q neg (u *q v)) :=
            add_congr (eqv_refl _) (eqv_trans (add_comm _ _) (add_congr (neg_neg _) (neg_congr (mul_comm v u))))
      _ ≈ (u *q u +q v *q v) +q (neg (u *q v) +q neg (u *q v)) := add_rearr4 _ _ _ _
      _ ≈ (u *q u +q v *q v) +q neg ((u *q v) +q (u *q v)) :=
            add_congr (eqv_refl _) (eqv_symm (neg_add _ _))
  exact eqv_trans h1 h2

theorem quad_cancel (u v w z : Q) (hvz : v *q v ≈ z) :
    (u -q v) *q (u -q v) +q (w -q z) ≈ (u *q u +q w) -q ((u *q v) +q (u *q v)) := by
  have h1 := add_congr (sq_sub_eqv u v) (eqv_refl (w -q z))
  apply eqv_trans h1
  unfold sub
  calc
    ((u *q u +q v *q v) +q neg (u *q v +q u *q v)) +q (w +q neg z)
      ≈ ((u *q u +q v *q v) +q w) +q (neg (u *q v +q u *q v) +q neg z) := add_rearr4 _ _ _ _
    _ ≈ (u *q u +q (v *q v +q w)) +q (neg z +q neg (u *q v +q u *q v)) :=
          add_congr (add_assoc _ _ _) (add_comm _ _)
    _ ≈ (u *q u +q (w +q v *q v)) +q (neg z +q neg (u *q v +q u *q v)) :=
          add_congr (add_congr (eqv_refl _) (add_comm _ _)) (eqv_refl _)
    _ ≈ ((u *q u +q w) +q v *q v) +q (neg z +q neg (u *q v +q u *q v)) :=
          add_congr (eqv_symm (add_assoc _ _ _)) (eqv_refl _)
    _ ≈ (u *q u +q w) +q (v *q v +q (neg z +q neg (u *q v +q u *q v))) := add_assoc _ _ _
    _ ≈ (u *q u +q w) +q ((v *q v +q neg z) +q neg (u *q v +q u *q v)) :=
          add_congr (eqv_refl _) (eqv_symm (add_assoc _ _ _))
    _ ≈ (u *q u +q w) +q (zero +q neg (u *q v +q u *q v)) :=
          add_congr (eqv_refl _) (add_congr (eqv_trans (add_congr hvz (eqv_refl _)) (add_neg_cancel z)) (eqv_refl _))
    _ ≈ (u *q u +q w) +q neg (u *q v +q u *q v) :=
          add_congr (eqv_refl _) (zero_add _)

/-- Finite sum over i = 0 .. n - 1. -/
def finSum : (n : Nat) → (Fin n → Q) → Q
  | 0, _ => zero
  | n + 1, f => finSum n (fun i => f i.castSucc) +q f (Fin.last n)

theorem finSum_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i ≈ g i) :
    finSum n f ≈ finSum n g := by
  induction n with
  | zero => exact eqv_refl zero
  | succ n ih => unfold finSum; exact add_congr (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_le {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i ≤q g i) :
    finSum n f ≤q finSum n g := by
  induction n with
  | zero => exact le_refl zero
  | succ n ih => unfold finSum; exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_nonneg {n : Nat} {f : Fin n → Q} (h : ∀ i, zero ≤q f i) :
    zero ≤q finSum n f := by
  induction n with
  | zero => exact le_refl zero
  | succ n ih => unfold finSum; exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_add {n : Nat} (f g : Fin n → Q) :
    finSum n (fun i => f i +q g i) ≈ finSum n f +q finSum n g := by
  induction n with
  | zero => exact eqv_symm (add_zero zero)
  | succ n ih =>
    unfold finSum
    exact eqv_trans (add_congr (ih (fun i => f i.castSucc) (fun i => g i.castSucc)) (eqv_refl _))
      (add_rearr4 _ _ _ _)

theorem finSum_mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    c *q finSum n f ≈ finSum n (fun i => c *q f i) := by
  induction n with
  | zero => exact mul_zero c
  | succ n ih =>
    unfold finSum
    exact eqv_trans (left_distrib c _ _) (add_congr (ih (fun i => f i.castSucc)) (eqv_refl _))

theorem finSum_mul_right {n : Nat} (f : Fin n → Q) (c : Q) :
    finSum n f *q c ≈ finSum n (fun i => f i *q c) :=
  eqv_trans (mul_comm _ _) (eqv_trans (finSum_mul_left c f) (finSum_congr (fun i => mul_comm c (f i))))

theorem finSum_const {n : Nat} (c : Q) :
    finSum n (fun _ => c) ≈ ofNat n *q c := by
  induction n with
  | zero => exact eqv_symm (zero_mul c)
  | succ n ih =>
    unfold finSum
    have hstep : ofNat (n + 1) ≈ ofNat n +q one := by
      unfold eqv ofNat add one
      change ((n + 1 : Nat) : Int) * ↑(1 * 1) = ((n : Int) * (1 : Int) + (1 : Int) * (1 : Int)) * (1 : Int)
      omega
    calc
      finSum n (fun _ => c) +q c ≈ (ofNat n *q c) +q (one *q c) :=
        add_congr ih (eqv_symm (one_mul c))
      _ ≈ (ofNat n +q one) *q c := eqv_symm (right_distrib (ofNat n) one c)
      _ ≈ ofNat (n + 1) *q c := mul_congr (eqv_symm hstep) (eqv_refl c)

/-- Constructive inductive step of Cauchy-Schwarz over Q without square roots. -/
theorem cauchy_schwarz_step (A B S x d y : Q)
    (hA : zero ≤q A) (hB : zero ≤q B) (hd : zero <q d)
    (hIH : S *q S ≤q A *q B) :
    (S +q x *q y) *q (S +q x *q y) ≤q
      (A +q divPos (x *q x) d hd) *q (B +q d *q (y *q y)) := by
  unfold divPos
  have hlast : (x *q x *q invPos d hd) *q (d *q (y *q y)) ≈ (x *q y) *q (x *q y) := by
    have hassoc : (x *q x *q invPos d hd) *q (d *q (y *q y)) ≈
                  ((x *q x) *q (invPos d hd *q d)) *q (y *q y) := by
      calc
        (x *q x *q invPos d hd) *q (d *q (y *q y))
          ≈ ((x *q x *q invPos d hd) *q d) *q (y *q y) := eqv_symm (mul_assoc _ _ _)
        _ ≈ ((x *q x) *q (invPos d hd *q d)) *q (y *q y) := mul_congr (mul_assoc _ _ _) (eqv_refl _)
    calc
      (x *q x *q invPos d hd) *q (d *q (y *q y))
        ≈ ((x *q x) *q (invPos d hd *q d)) *q (y *q y) := hassoc
      _ ≈ ((x *q x) *q one) *q (y *q y) :=
            mul_congr (mul_congr (eqv_refl _) (invPos_mul_cancel d hd)) (eqv_refl _)
      _ ≈ (x *q x) *q (y *q y) := mul_congr (mul_one _) (eqv_refl _)
      _ ≈ (x *q y) *q (x *q y) := by
            unfold eqv mul; simp only [Int.natCast_mul]
            ac_rfl
  have hcross : (S *q (x *q y)) +q (S *q (x *q y)) ≤q
      (A *q (d *q (y *q y))) +q ((x *q x *q invPos d hd) *q B) := by
    have hA_num : 0 ≤ A.num := (zero_le_iff A).mp hA
    if hAz : A.num = 0 then
      have hS0 : S.num = 0 := by
        unfold le mul at hIH
        simp only [Int.natCast_mul] at hIH
        rw [hAz, Int.zero_mul, Int.zero_mul] at hIH
        have hpos : (0 : Int) < ↑A.den * ↑B.den :=
          Int.mul_pos (den_int_pos A) (den_int_pos B)
        have hnn : 0 ≤ S.num * S.num := int_sq_nonneg S.num
        have h0 : S.num * S.num = 0 := by
          match Int.le_total (S.num * S.num) 0 with
          | Or.inl hle => omega
          | Or.inr hge =>
            if hgt : 0 < S.num * S.num then
              have hp := Int.mul_pos hgt hpos
              omega
            else omega
        exact (Int.mul_eq_zero.mp h0).elim id id
      have hLHS0 : (S *q (x *q y)) +q (S *q (x *q y)) ≈ zero := by
        have hSz : S ≈ zero := by unfold eqv zero ofNat; rw [hS0]; simp
        have ht : S *q (x *q y) ≈ zero := eqv_trans (mul_congr hSz (eqv_refl _)) (zero_mul _)
        exact eqv_trans (add_congr ht ht) (add_zero zero)
      have hRHS_nn : zero ≤q (A *q (d *q (y *q y))) +q ((x *q x *q invPos d hd) *q B) :=
        add_nonneg (mul_nonneg hA (mul_nonneg (le_of_lt hd) (sq_nonneg y)))
                   (mul_nonneg (mul_nonneg (sq_nonneg x) (le_of_lt (invPos_pos d hd))) hB)
      exact le_of_eqv_left hLHS0 hRHS_nn
    else
      have hApos : zero <q A := (zero_lt_iff A).mpr (by omega)
      have hAd_pos : zero <q A *q d := mul_pos hApos hd
      have hsum_nn : zero ≤q
          (A *q d *q y -q S *q x) *q (A *q d *q y -q S *q x) +q
          ((x *q x) *q (A *q B) -q (x *q x) *q (S *q S)) :=
        add_nonneg (sq_nonneg _)
          (le_of_eqv_right (mul_nonneg (sq_nonneg x) ((le_iff_sub_nonneg _ _).mp hIH))
                           (left_distrib_sub _ _ _))
      have hP1 : (A *q d *q y) *q (A *q d *q y) ≈ (A *q d) *q (A *q (d *q (y *q y))) := by
        unfold eqv mul; simp only [Int.natCast_mul]
        ac_rfl
      have hP2 : (S *q x) *q (S *q x) ≈ (x *q x) *q (S *q S) := by
        unfold eqv mul; simp only [Int.natCast_mul]
        ac_rfl
      have hP12 : ((A *q d *q y) *q (S *q x)) +q ((A *q d *q y) *q (S *q x)) ≈
                  (A *q d) *q ((S *q (x *q y)) +q (S *q (x *q y))) := by
        have h12 : (A *q d *q y) *q (S *q x) ≈ (A *q d) *q (S *q (x *q y)) := by
          unfold eqv mul; simp only [Int.natCast_mul]
          ac_rfl
        exact eqv_trans (add_congr h12 h12) (eqv_symm (left_distrib _ _ _))
      have h_term2 : (A *q d) *q ((x *q x *q invPos d hd) *q B) ≈ (x *q x) *q (A *q B) := by
        have hd_num : 0 < d.num := (zero_lt_iff d).mp hd
        unfold eqv mul invPos
        have hcast : (d.num.toNat : Int) = d.num := by omega
        simp only [Int.natCast_mul, hcast]
        ac_rfl
      have hid : (A *q d *q y -q S *q x) *q (A *q d *q y -q S *q x) +q
                 ((x *q x) *q (A *q B) -q (x *q x) *q (S *q S)) ≈
                 (A *q d) *q (((A *q (d *q (y *q y))) +q ((x *q x *q invPos d hd) *q B)) -q
                              ((S *q (x *q y)) +q (S *q (x *q y)))) := by
        calc
          (A *q d *q y -q S *q x) *q (A *q d *q y -q S *q x) +q
          ((x *q x) *q (A *q B) -q (x *q x) *q (S *q S))
            ≈ ((A *q d *q y) *q (A *q d *q y) +q (x *q x) *q (A *q B)) -q
              (((A *q d *q y) *q (S *q x)) +q ((A *q d *q y) *q (S *q x))) :=
                quad_cancel _ _ _ _ hP2
          _ ≈ ((A *q d) *q (A *q (d *q (y *q y))) +q (A *q d) *q ((x *q x *q invPos d hd) *q B)) -q
              ((A *q d) *q ((S *q (x *q y)) +q (S *q (x *q y)))) :=
                sub_congr (add_congr hP1 (eqv_symm h_term2)) hP12
          _ ≈ ((A *q d) *q ((A *q (d *q (y *q y))) +q ((x *q x *q invPos d hd) *q B))) -q
              ((A *q d) *q ((S *q (x *q y)) +q (S *q (x *q y)))) :=
                sub_congr (eqv_symm (left_distrib _ _ _)) (eqv_refl _)
          _ ≈ (A *q d) *q (((A *q (d *q (y *q y))) +q ((x *q x *q invPos d hd) *q B)) -q
                           ((S *q (x *q y)) +q (S *q (x *q y)))) :=
                eqv_symm (left_distrib_sub _ _ _)
      have hprod_nn := le_of_eqv_right hsum_nn hid
      exact (le_iff_sub_nonneg _ _).mpr (mul_nonneg_cancel_left hAd_pos hprod_nn)
  have hLHS : (S +q x *q y) *q (S +q x *q y) ≈
              (S *q S +q ((S *q (x *q y)) +q (S *q (x *q y)))) +q (x *q y) *q (x *q y) := by
    calc
      (S +q x *q y) *q (S +q x *q y)
        ≈ (S *q (S +q x *q y)) +q ((x *q y) *q (S +q x *q y)) := right_distrib _ _ _
      _ ≈ (S *q S +q S *q (x *q y)) +q ((x *q y) *q S +q (x *q y) *q (x *q y)) :=
            add_congr (left_distrib _ _ _) (left_distrib _ _ _)
      _ ≈ (S *q S +q S *q (x *q y)) +q (S *q (x *q y) +q (x *q y) *q (x *q y)) :=
            add_congr (eqv_refl _) (add_congr (mul_comm _ _) (eqv_refl _))
      _ ≈ ((S *q S +q S *q (x *q y)) +q S *q (x *q y)) +q (x *q y) *q (x *q y) :=
            eqv_symm (add_assoc _ _ _)
      _ ≈ (S *q S +q (S *q (x *q y) +q S *q (x *q y))) +q (x *q y) *q (x *q y) :=
            add_congr (add_assoc _ _ _) (eqv_refl _)
  have hRHS : (A +q x *q x *q invPos d hd) *q (B +q d *q (y *q y)) ≈
              (A *q B +q (A *q (d *q (y *q y)) +q (x *q x *q invPos d hd) *q B)) +q
              (x *q x *q invPos d hd) *q (d *q (y *q y)) := by
    calc
      (A +q x *q x *q invPos d hd) *q (B +q d *q (y *q y))
        ≈ (A *q (B +q d *q (y *q y))) +q ((x *q x *q invPos d hd) *q (B +q d *q (y *q y))) :=
            right_distrib _ _ _
      _ ≈ (A *q B +q A *q (d *q (y *q y))) +q
          ((x *q x *q invPos d hd) *q B +q (x *q x *q invPos d hd) *q (d *q (y *q y))) :=
            add_congr (left_distrib _ _ _) (left_distrib _ _ _)
      _ ≈ ((A *q B +q A *q (d *q (y *q y))) +q (x *q x *q invPos d hd) *q B) +q
          (x *q x *q invPos d hd) *q (d *q (y *q y)) := eqv_symm (add_assoc _ _ _)
      _ ≈ (A *q B +q (A *q (d *q (y *q y)) +q (x *q x *q invPos d hd) *q B)) +q
          (x *q x *q invPos d hd) *q (d *q (y *q y)) :=
            add_congr (add_assoc _ _ _) (eqv_refl _)
  exact le_of_eqv_left hLHS
    (le_of_eqv_right
      (add_le_add (add_le_add hIH hcross) (le_of_eqv (eqv_symm hlast)))
      (eqv_symm hRHS))

/--
  All-Dimension Cauchy-Schwarz / Schur-Complement Bound over Q:
  For every dimension n, every positive diagonal vector d_i > 0, and every x, y : Fin n -> Q:
    (sum_i x_i y_i)^2 <= (sum_i x_i^2 / d_i) * (sum_i d_i y_i^2).
-/
theorem cauchy_schwarz_all_dim (n : Nat) (x d y : Fin n → Q) (hd : ∀ i, zero <q d i) :
    (finSum n (fun i => x i *q y i)) *q (finSum n (fun i => x i *q y i)) ≤q
      (finSum n (fun i => divPos (x i *q x i) (d i) (hd i))) *q
      (finSum n (fun i => d i *q (y i *q y i))) := by
  induction n with
  | zero => unfold finSum; exact le_of_eqv (eqv_refl _)
  | succ n ih =>
    unfold finSum
    have hA : zero ≤q finSum n (fun i => divPos (x i.castSucc *q x i.castSucc) (d i.castSucc) (hd i.castSucc)) :=
      finSum_nonneg (fun i => mul_nonneg (sq_nonneg _) (le_of_lt (invPos_pos _ _)))
    have hB : zero ≤q finSum n (fun i => d i.castSucc *q (y i.castSucc *q y i.castSucc)) :=
      finSum_nonneg (fun i => mul_nonneg (le_of_lt (hd i.castSucc)) (sq_nonneg _))
    exact cauchy_schwarz_step _ _ _ (x (Fin.last n)) (d (Fin.last n)) (y (Fin.last n))
      hA hB (hd (Fin.last n))
      (ih (fun i => x i.castSucc) (fun i => d i.castSucc) (fun i => y i.castSucc)
          (fun i => hd i.castSucc))

/--
  All-Dimension PSD Criterion for D - x x^T:
  If d_i > 0 for all i and sum_{i=0}^{n-1} x_i^2 / d_i <= 1, then for every y : Fin n -> Q:
    y^T (diag(d) - x x^T) y = (sum_i d_i y_i^2) - (sum_i x_i y_i)^2 >= 0.
-/
theorem schur_psd_all_dim (n : Nat) (x d y : Fin n → Q) (hd : ∀ i, zero <q d i)
    (hsum : finSum n (fun i => divPos (x i *q x i) (d i) (hd i)) ≤q one) :
    zero ≤q finSum n (fun i => d i *q (y i *q y i)) -q
            (finSum n (fun i => x i *q y i)) *q (finSum n (fun i => x i *q y i)) := by
  rw [sub_nonneg_iff]
  have hB : zero ≤q finSum n (fun i => d i *q (y i *q y i)) :=
    finSum_nonneg (fun i => mul_nonneg (le_of_lt (hd i)) (sq_nonneg _))
  have h1 := cauchy_schwarz_all_dim n x d y hd
  have h2 := mul_le_mul_of_nonneg_right hsum hB
  exact le_trans h1 (le_of_eqv_right h2 (one_mul _))

end Q
end MatthewsWinter
