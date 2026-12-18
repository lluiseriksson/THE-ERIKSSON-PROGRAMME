import Init

/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-0PJXP5QBFV9ZMS81/
  Paper: Log concavity for step TASEP
  Source: papers/2026/12/0P/ARR-2026-0PJXP5QBFV9ZMS81/src/lean/Corners.lean (2026-12-17)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
The backwards row operator, with integer weights for the two outcomes.
Coordinates are numbered from zero. We use decreasing sequences of natural numbers,
including all padded partitions.
-/
namespace Corners

abbrev State := Nat → Nat
abbrev Weight := State → Nat

def Under (x y : State) : Prop := ∀ j, x j ≤ y j
def lo (x y : State) : State := fun j => (x j + y j) / 2
def hi (x y : State) : State := fun j => (x j + y j + 1) / 2
def dropRow (i : Nat) (x : State) : State := fun j =>
  if j = i then max (x j - 1) (x (j+1)) else x j

def Shape (x : State) : Prop := ∀ j, x (j+1) ≤ x j
def Falling (f : Weight) : Prop := ∀ x y, Under x y → f y ≤ f x
def Mid (f : Weight) : Prop := ∀ x y, Shape x → Shape y → f x * f y ≤ f (lo x y) * f (hi x y)
def Good (f : Weight) : Prop := Falling f ∧ Mid f

theorem lo_comm (x y : State) : lo x y = lo y x := by
  funext j
  simp only [lo, Nat.add_comm (x j) (y j)]

theorem hi_comm (x y : State) : hi x y = hi y x := by
  funext j
  simp only [hi, Nat.add_comm (x j) (y j)]

theorem drop_mono (i : Nat) (x y : State) (h : Under x y) :
    Under (dropRow i x) (dropRow i y) := by
  intro j
  have ha := h j
  have hb := h (j+1)
  simp only [dropRow]
  split <;> omega

theorem drop_shape (i : Nat) (x : State) (hx : Shape x) : Shape (dropRow i x) := by
  intro j
  have ha := hx j
  have hb := hx (j+1)
  simp only [dropRow]
  split <;> split <;> omega

theorem rounds_shape (x y : State) (hx : Shape x) (hy : Shape y) :
    Shape (lo x y) ∧ Shape (hi x y) := by
  constructor <;> intro j <;> have ha := hx j <;> have hb := hy j <;>
    simp only [lo, hi] <;> omega

theorem double_drop (i : Nat) (x y : State) :
    Under (dropRow i (lo x y)) (lo (dropRow i x) (dropRow i y)) ∧
    Under (dropRow i (hi x y)) (hi (dropRow i x) (dropRow i y)) := by
  constructor <;> intro j <;> by_cases h : j = i <;>
    simp only [lo, hi, dropRow, h, ↓reduceIte] <;> omega

theorem single_even (i : Nat) (x y : State) (hy : Shape y) (h : (x i + y i) % 2 = 0) :
    Under (dropRow i (lo x y)) (lo (dropRow i x) y) ∧
    Under (hi x y) (hi (dropRow i x) y) := by
  have hyi := hy i
  constructor <;> intro j <;> by_cases hj : j = i <;>
    simp only [lo, hi, dropRow, hj, ↓reduceIte] <;> omega

theorem single_odd (i : Nat) (x y : State) (hy : Shape y) (h : (x i + y i) % 2 = 1) :
    Under (lo x y) (lo (dropRow i x) y) ∧
    Under (dropRow i (hi x y)) (hi (dropRow i x) y) := by
  have hyi := hy i
  constructor <;> intro j <;> by_cases hj : j = i <;>
    simp only [lo, hi, dropRow, hj, ↓reduceIte] <;> omega

theorem transport (f : Weight) (h : Good f) (x y u v : State) (hx : Shape x) (hy : Shape y)
    (a : Under u (lo x y)) (b : Under v (hi x y)) :
    f x * f y ≤ f u * f v :=
  Nat.le_trans (h.2 x y hx hy) (Nat.mul_le_mul (h.1 u _ a) (h.1 v _ b))

theorem both_bound (f : Weight) (h : Good f) (i : Nat) (x y : State) (hx : Shape x) (hy : Shape y) :
    f (dropRow i x) * f (dropRow i y) ≤
    f (dropRow i (lo x y)) * f (dropRow i (hi x y)) :=
  transport f h _ _ _ _ (drop_shape i x hx) (drop_shape i y hy) (double_drop i x y).1 (double_drop i x y).2

theorem mixed_bound (f : Weight) (h : Good f) (i : Nat) (x y : State) (hx : Shape x) (hy : Shape y) :
    f (dropRow i x) * f y ≤
    max (f (dropRow i (lo x y)) * f (hi x y)) (f (lo x y) * f (dropRow i (hi x y))) := by
  rcases Nat.mod_two_eq_zero_or_one (x i + y i) with he|ho
  · obtain ⟨a,b⟩ := single_even i x y hy he
    exact Nat.le_trans (transport f h _ _ _ _ (drop_shape i x hx) hy a b) (Nat.le_max_left _ _)
  · obtain ⟨a,b⟩ := single_odd i x y hy ho
    exact Nat.le_trans (transport f h _ _ _ _ (drop_shape i x hx) hy a b) (Nat.le_max_right _ _)

/- Product and maximum comparison. No division by a kernel value. -/
theorem sum_cap_aux (x y u v : Nat) (a : x ≤ u) (b : y ≤ u)
    (p : x*y ≤ u*v) : x+y ≤ u+v := by
  by_cases hu : u = 0
  · omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u by omega)
  have h := Nat.mul_le_mul_left (u-x) b
  rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm x u] at h
  have e := Nat.mul_le_mul_left u a
  rw [Nat.mul_add, Nat.mul_add]
  omega

theorem sum_cap (x y u v : Nat) (a : x ≤ max u v) (b : y ≤ max u v)
    (p : x*y ≤ u*v) : x+y ≤ u+v := by
  rcases Nat.le_total u v with hv|hu
  · rw [Nat.max_eq_right hv] at a b
    rw [Nat.add_comm u v]
    rw [Nat.mul_comm u v] at p
    exact sum_cap_aux x y v u a b p
  · rw [Nat.max_eq_left hu] at a b
    exact sum_cap_aux x y u v a b p

theorem cross_product (a b c d e g m n : Nat)
    (p : a*b ≤ m*n) (q : c*d ≤ e*g) :
    (c*b)*(a*d) ≤ (e*n)*(m*g) := by
  calc
    _ = (a*b)*(c*d) := by ac_rfl
    _ ≤ (m*n)*(e*g) := Nat.mul_le_mul p q
    _ = _ := by ac_rfl

theorem cross_sum (f : Weight) (h : Good f) (i : Nat) (x y : State) (hx : Shape x) (hy : Shape y) :
    f (dropRow i x) * f y + f x * f (dropRow i y) ≤
    f (dropRow i (lo x y)) * f (hi x y) + f (lo x y) * f (dropRow i (hi x y)) := by
  have b := mixed_bound f h i y x hy hx
  rw [lo_comm y x, hi_comm y x, Nat.mul_comm (f (dropRow i y)) (f x)] at b
  exact sum_cap _ _ _ _ (mixed_bound f h i x y hx hy) b
    (cross_product _ _ _ _ _ _ _ _ (h.2 x y hx hy) (both_bound f h i x y hx hy))

theorem expansion (r s a b c d : Nat) :
    (r*a + s*c)*(r*b + s*d) = (r*r)*(a*b) + (r*s)*(c*b + a*d) + (s*s)*(c*d) := by
  simp only [Nat.add_mul, Nat.mul_add]
  ac_rfl

def toss (i r s : Nat) (f : Weight) : Weight :=
  fun x => r*f x + s*f (dropRow i x)

theorem toss_good (i r s : Nat) (f : Weight) (h : Good f) : Good (toss i r s f) := by
  constructor
  · intro x y le
    exact Nat.add_le_add (Nat.mul_le_mul_left r (h.1 x y le))
      (Nat.mul_le_mul_left s (h.1 _ _ (drop_mono i x y le)))
  · intro x y hx hy
    simp only [toss, expansion]
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ (h.2 x y hx hy))
        (Nat.mul_le_mul_left _ (cross_sum f h i x y hx hy)))
      (Nat.mul_le_mul_left _ (both_bound f h i x y hx hy))

theorem product_good (f g : Weight) (hf : Good f) (hg : Good g) :
    Good (fun x => f x * g x) := by
  constructor
  · intro x y le
    exact Nat.mul_le_mul (hf.1 x y le) (hg.1 x y le)
  · intro x y hx hy
    dsimp only
    calc
      _ = (f x * f y) * (g x * g y) := by ac_rfl
      _ ≤ (f (lo x y) * f (hi x y)) * (g (lo x y) * g (hi x y)) :=
        Nat.mul_le_mul (hf.2 x y hx hy) (hg.2 x y hx hy)
      _ = _ := by ac_rfl

def cap (i k : Nat) : Weight := fun x => if x i ≤ k then 1 else 0

theorem cap_good (i k : Nat) : Good (cap i k) := by
  constructor
  · intro x y h
    have := h i
    simp only [cap]
    split <;> split <;> omega
  · intro x y _ _
    by_cases a : x i ≤ k
    · by_cases b : y i ≤ k
      · have c : lo x y i ≤ k := by unfold lo; omega
        have d : hi x y i ≤ k := by unfold hi; omega
        simp [cap, a, b, c, d]
      · simp [cap, b]
    · simp [cap, a]

inductive Op where
  | coin (i r s : Nat)
  | check (i k : Nat)

def run : List Op → Weight
  | [] => cap 0 0
  | .coin i r s :: rest => toss i r s (run rest)
  | .check i k :: rest => fun x => cap i k x * run rest x

theorem word_good (w : List Op) : Good (run w) := by
  induction w with
  | nil => exact cap_good 0 0
  | cons op rest ih =>
    cases op with
    | coin i r s => exact toss_good i r s (run rest) ih
    | check i k => exact product_good _ _ (cap_good i k) ih

theorem word_midpoint (w : List Op) (x y : State) (hx : Shape x) (hy : Shape y) :
    run w x * run w y ≤ run w (lo x y) * run w (hi x y) :=
  (word_good w).2 x y hx hy

theorem empty_test (x : State) (hx : Shape x) :
    run [] x = 1 ↔ ∀ i, x i = 0 := by
  simp only [run, cap]
  constructor
  · intro h i
    induction i with
    | zero => split at h <;> omega
    | succ i ih => have := hx i; omega
  · intro h
    rw [h 0, ite_eq_left (Nat.le_refl _)]

theorem word_even (w : List Op) (x y z : State) (hx : Shape x) (hy : Shape y)
    (hz : ∀ i, x i + y i = 2 * z i) : run w x * run w y ≤ run w z * run w z := by
  have a : lo x y = z := by funext i; have := hz i; simp only [lo]; omega
  have b : hi x y = z := by funext i; have := hz i; simp only [hi]; omega
  rw [← a]
  have h := word_midpoint w x y hx hy
  rwa [b, ← a] at h

/- Equality of the sums in the scalar comparison forces equality of the
   products. This is the arithmetic step in the contact argument. -/
theorem sum_tight_aux (x y u v : Nat) (a : x ≤ u) (b : y ≤ u)
    (p : x*y ≤ u*v) (e : x+y = u+v) : x*y = u*v := by
  have h := Nat.mul_le_mul_left (u-x) b
  rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm x u] at h
  have l := Nat.mul_le_mul_left u a
  have eq := congrArg (fun k => u*k) e
  rw [Nat.mul_add, Nat.mul_add] at eq
  omega

theorem sum_tight (x y u v : Nat) (a : x ≤ max u v) (b : y ≤ max u v)
    (p : x*y ≤ u*v) (e : x+y = u+v) : x*y = u*v := by
  rcases Nat.le_total u v with hv|hu
  · rw [Nat.max_eq_right hv] at a b
    rw [Nat.mul_comm u v] at p ⊢
    rw [Nat.add_comm u v] at e
    exact sum_tight_aux x y v u a b p e
  · rw [Nat.max_eq_left hu] at a b
    exact sum_tight_aux x y u v a b p e

/- If a relation is propagated by synchronous deletions and rules out a
   flat row opposite a gap of at least two, it only relates neighbours. -/
def Stable (E : State → State → Prop) : Prop :=
  ∀ x y, Shape x → Shape y → E x y → ∀ i, E (dropRow i x) (dropRow i y)

def NoSplit (E : State → State → Prop) : Prop :=
  ∀ x y, Shape x → Shape y → E x y → ∀ i, y i = y (i+1) → x i ≤ x (i+1) + 1

def lowerMany (i : Nat) : Nat → State → State
  | 0, x => x
  | n+1, x => dropRow i (lowerMany i n x)

theorem lower_shape (x : State) (hx : Shape x) (i n : Nat) : Shape (lowerMany i n x) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact drop_shape _ _ ih

theorem lower_other (x : State) (i j n : Nat) (ne : j ≠ i) :
    lowerMany i n x j = x j := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [lowerMany, dropRow, ne, ↓reduceIte, ih]

theorem lower_at (x : State) (hx : Shape x) (i n : Nat) :
    lowerMany i n x i = max (x i - n) (x (i+1)) := by
  induction n with
  | zero => simp [lowerMany, Nat.max_eq_left (hx i)]
  | succ n ih =>
    rw [lowerMany, dropRow, ite_eq_left rfl, ih, lower_other x i (i+1) n (by omega)]
    omega

theorem lower_stable (E : State → State → Prop) (s : Stable E)
    (x y : State) (hx : Shape x) (hy : Shape y) (e : E x y) (i n : Nat) :
    E (lowerMany i n x) (lowerMany i n y) := by
  induction n with
  | zero => exact e
  | succ n ih => exact s _ _ (lower_shape x hx i n) (lower_shape y hy i n) ih i

theorem adjacent (E : State → State → Prop) (s : Stable E) (g : NoSplit E)
    (x y : State) (hx : Shape x) (hy : Shape y) (e : E x y) (i : Nat) :
    x i + y (i+1) ≤ y i + x (i+1) + 1 := by
  let k := y i - y (i+1)
  have he := lower_stable E s x y hx hy e i k
  have heq : lowerMany i k y i = lowerMany i k y (i+1) := by
    rw [lower_at y hy, lower_other y i (i+1) k (by omega)]
    unfold k
    omega
  have h := g _ _ (lower_shape x hx i k) (lower_shape y hy i k) he i heq
  rw [lower_at x hx, lower_other x i (i+1) k (by omega)] at h
  have := hy i
  unfold k at h
  omega

theorem separated (E : State → State → Prop) (s : Stable E) (g : NoSplit E)
    (x y : State) (hx : Shape x) (hy : Shape y) (e : E x y) (i d : Nat) :
    x i + y (i+d+1) ≤ y i + x (i+d+1) + 1 := by
  induction d generalizing x y with
  | zero => exact adjacent E s g x y hx hy e i
  | succ d ih =>
    let j := i+d+1
    let k := x j + y j
    have ax : lowerMany j k x j = x (j+1) := by
      rw [lower_at x hx]; unfold k; omega
    have ay : lowerMany j k y j = y (j+1) := by
      rw [lower_at y hy]; unfold k; omega
    have h := ih _ _ (lower_shape x hx j k) (lower_shape y hy j k)
      (lower_stable E s x y hx hy e j k)
    have ne : i ≠ j := by unfold j; omega
    change lowerMany j k x i + lowerMany j k y j ≤
           lowerMany j k y i + lowerMany j k x j + 1 at h
    rw [lower_other x _ _ _ ne, lower_other y _ _ _ ne, ax, ay] at h
    exact h

def SymmetricPair (E : State → State → Prop) : Prop := ∀ x y, E x y → E y x
def Neighbours (x y : State) : Prop := ∀ i, x i ≤ y i ∧ y i ≤ x i + 1

theorem oscillation (E : State → State → Prop) (s : Stable E) (g : NoSplit E)
    (sym : SymmetricPair E) (x y : State) (hx : Shape x) (hy : Shape y)
    (e : E x y) (i j : Nat) : x i + y j ≤ y i + x j + 1 := by
  rcases Nat.lt_trichotomy i j with l|m|r
  · have h := separated E s g x y hx hy e i (j-i-1)
    rwa [show i+(j-i-1)+1 = j by omega] at h
  · rw [m]; omega
  · have h := separated E s g y x hy hx (sym _ _ e) j (i-j-1)
    rw [show j+(i-j-1)+1 = i by omega] at h
    omega

theorem finite_test (x y : State) (k : Nat) :
    (∀ i, i < k → x i ≤ y i) ∨ ∃ i, y i < x i := by
  induction k with
  | zero => left; intro i h; omega
  | succ k ih =>
    rcases ih with a|b
    · rcases Nat.lt_or_ge (y k) (x k) with l|r
      · exact Or.inr ⟨k,l⟩
      · left
        intro i hi
        rcases Nat.lt_or_ge i k with l|e
        · exact a i l
        · rwa [show i = k by omega]
    · exact Or.inr b

theorem zero_tail (x : State) (hx : Shape x) (k : Nat) (pad : x k = 0)
    (j : Nat) (hj : k ≤ j) : x j = 0 := by
  induction j with
  | zero => have hk : k = 0 := (by omega); subst k; exact pad
  | succ j ih =>
    rcases Nat.lt_or_ge j k with a|b
    · rwa [show j+1 = k by omega]
    · have := hx j
      have := ih b
      omega

theorem classify (E : State → State → Prop) (s : Stable E) (g : NoSplit E)
    (sym : SymmetricPair E) (x y : State) (hx : Shape x) (hy : Shape y) (e : E x y)
    (k : Nat) (px : x k = 0) (py : y k = 0) : Neighbours x y ∨ Neighbours y x := by
  have h := oscillation E s g sym x y hx hy e
  rcases finite_test x y k with le|⟨j,l⟩
  · left
    intro i
    have := h k i
    rcases Nat.lt_or_ge i k with a|b
    · exact ⟨le i a, by omega⟩
    · have := zero_tail x hx k px i b
      constructor <;> omega
  · right
    intro i
    have a := h i k
    have b := h j i
    constructor <;> omega

theorem ordered_tight (f : Weight) (x y : State) (h : Neighbours x y) :
    f x * f y = f (lo x y) * f (hi x y) := by
  have a : lo x y = x := by funext i; have := h i; unfold lo; omega
  have b : hi x y = y := by funext i; have := h i; unfold hi; omega
  rw [a,b]

theorem split_gaps (x y : State) (i : Nat)
    (a : x (i+1) + 2 ≤ x i) (b : y i = y (i+1)) :
    lo x y (i+1) < lo x y i ∧ hi x y (i+1) < hi x y i := by
  simp only [lo, hi]
  constructor <;> omega

/- A single forward attempt is adjoint, in the order sense, to dropping
   a corner. The first particle has a free site ahead. -/
def grow (i : Nat) (z : State) : State := fun j =>
  if j = i then
    match i with
    | 0 => z 0 + 1
    | k+1 => min (z (k+1)+1) (z k)
  else z j

theorem grow_other (z : State) (i j : Nat) (ne : j ≠ i) : grow i z j = z j := by
  simp only [grow, ne, ↓reduceIte]

theorem grow_own (z : State) (i : Nat) (hz : Shape z) :
    z i ≤ grow i z i ∧ grow i z i ≤ z i+1 := by
  cases i with
  | zero => simp [grow]
  | succ k => have := hz k; simp only [grow, ↓reduceIte]; constructor <;> omega

theorem adjunction (x z : State) (i : Nat) (hx : Shape x) (hz : Shape z) :
    Under x (grow i z) ↔ Under (dropRow i x) z := by
  constructor
  · intro h j
    by_cases hj : j = i
    · subst j
      have a := h i
      have b := h (i+1)
      rw [grow_other z i _ (by omega)] at b
      have c := (grow_own z i hz).2
      have := hz i
      simp only [dropRow, ↓reduceIte]
      omega
    · have a := h j
      rw [grow_other z i j hj] at a
      simpa only [dropRow, hj, ↓reduceIte] using a
  · intro h j
    by_cases hj : j = i
    · subst j
      have a := h i
      simp only [dropRow, ↓reduceIte] at a
      cases i with
      | zero => simp only [grow, ↓reduceIte]; omega
      | succ k =>
        have b := h k
        have := hx k
        simp only [dropRow, Nat.ne_of_lt (Nat.lt_succ_self k), ↓reduceIte] at b
        simp only [grow, ↓reduceIte]
        omega
    · have a := h j
      rw [grow_other z i j hj]
      simpa only [dropRow, hj, ↓reduceIte] using a

theorem grow_shape (z : State) (i : Nat) (hz : Shape z) : Shape (grow i z) := by
  intro j
  have a := (grow_own z i hz).1
  have b := hz j
  by_cases ne : j+1 = i
  · subst i
    rw [grow_other z _ j (by omega)]
    simp only [grow, ↓reduceIte]
    omega
  · rw [grow_other z i (j+1) ne]
    by_cases hj : j = i
    · subst j
      omega
    · rw [grow_other z i j hj]
      exact b

/-- Process the letters in chronological order. -/
def forward : List Nat → State → State
  | [], z => z
  | i :: w, z => forward w (grow i z)

/-- Process the same letters from the end back to the start. -/
def backward : List Nat → State → State
  | [], x => x
  | i :: w, x => dropRow i (backward w x)

theorem backward_shape (w : List Nat) (x : State) (hx : Shape x) : Shape (backward w x) := by
  induction w with
  | nil => exact hx
  | cons i w ih => exact drop_shape _ _ ih

theorem word_adjoint (w : List Nat) (x z : State) (hx : Shape x) (hz : Shape z) :
    Under x (forward w z) ↔ Under (backward w x) z := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih =>
    rw [forward, backward, ih _ (grow_shape z i hz)]
    exact adjunction _ _ _ (backward_shape w x hx) hz

theorem word_from_step (w : List Nat) (x : State) (hx : Shape x) :
    Under x (forward w (fun _ => 0)) ↔ ∀ i, backward w x i = 0 := by
  rw [word_adjoint w x _ hx (fun _ => Nat.le_refl 0)]
  constructor
  · intro h i
    exact Nat.eq_zero_of_le_zero (h i)
  · intro h i
    exact Nat.le_of_eq (h i)

/- Equality of sums and products singles out the unordered pair. -/
theorem match_aux (x y u v : Nat) (a : x ≤ u) (b : y ≤ u)
    (p : x*y = u*v) (e : x+y = u+v) : x = u ∧ y = v ∨ x = v ∧ y = u := by
  rcases Nat.eq_or_lt_of_le a with h|h
  · exact Or.inl ⟨h,by omega⟩
  rcases Nat.eq_or_lt_of_le b with k|k
  · exact Or.inr ⟨by omega,k⟩
  exfalso
  have t := Nat.mul_lt_mul_of_pos_left k (show 0 < u-x by omega)
  rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm x u] at t
  have l := Nat.mul_le_mul_left u a
  have r := Nat.mul_le_mul_right y a
  rw [Nat.mul_comm u y] at r
  have eq := congrArg (fun z => u*z) e
  rw [Nat.mul_add, Nat.mul_add] at eq
  omega

theorem sum_match (x y u v : Nat) (a : x ≤ max u v) (b : y ≤ max u v)
    (p : x*y ≤ u*v) (e : x+y = u+v) : x = u ∧ y = v ∨ x = v ∧ y = u := by
  have h := sum_tight x y u v a b p e
  rcases Nat.le_total u v with hv|hu
  · rw [Nat.max_eq_right hv] at a b
    rw [Nat.mul_comm u v] at h
    rw [Nat.add_comm u v] at e
    exact Or.symm (match_aux x y v u a b h e)
  · rw [Nat.max_eq_left hu] at a b
    exact match_aux x y u v a b h e

/- Count the free front and the starts below the first k rows. -/
def corners (x : State) : Nat → Nat
  | 0 => 0
  | i+1 => corners x i + if x (i+1) < x i then 1 else 0

def starts (x : State) : Nat → Nat
  | 0 => 1
  | i+1 => starts x i + if x (i+1) < x i then 1 else 0

theorem excess (x : State) (k : Nat) : starts x k = corners x k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [starts, corners, ih]; omega

end Corners
