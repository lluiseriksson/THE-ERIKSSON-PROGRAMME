import Init

/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5Z9EVGHH3R98T9CN/
  Paper: The cutoff profile of Kac's walk on the sphere
  Source: papers/2026/12/5Z/ARR-2026-5Z9EVGHH3R98T9CN/src/lean/Kac.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/- Algebra for the coupling on arbitrary finite rational histories.
   Histories have the newest update at the head. Roots and sites have
   arbitrary type. No probabilistic limit is part of this module. -/
namespace Kac

/- Nonnegative fractions. Cross multiplication avoids any use of
   canonical representatives or imported normalization algorithms. -/
structure Pair where
  n : Nat
  d : Nat
  pos : 0 < d

def eqFrac (x y : Pair) : Prop := x.n * y.d = y.n * x.d

theorem eq_trans {x y z : Pair} (h : eqFrac x y) (k : eqFrac y z) : eqFrac x z := by
  apply Nat.mul_left_cancel y.pos
  unfold eqFrac at h k
  calc
    _ = (x.n*y.d)*z.d := by ac_rfl
    _ = (y.n*z.d)*x.d := by rw [h]; ac_rfl
    _ = _ := by rw [k]; ac_rfl

instance pairEq : Setoid Pair := ⟨eqFrac, ⟨fun _ => rfl, fun h => Eq.symm h, eq_trans⟩⟩
abbrev Q := Quotient pairEq
def mk (a : Pair) : Q := Quotient.mk pairEq a

def addP (a b : Pair) : Pair :=
  ⟨a.n*b.d + b.n*a.d, a.d*b.d, Nat.mul_pos a.pos b.pos⟩
def mulP (a b : Pair) : Pair := ⟨a.n*b.n, a.d*b.d, Nat.mul_pos a.pos b.pos⟩
def invP (a : Pair) : Pair :=
  if h : 0 < a.n then ⟨a.d, a.n, h⟩ else ⟨0, 1, by decide⟩

theorem add_ok (x y a b : Pair) (h : x ≈ a) (k : y ≈ b) :
    mk (addP x y) = mk (addP a b) := by
  apply Quotient.sound
  change x.n*a.d = a.n*x.d at h
  change y.n*b.d = b.n*y.d at k
  change eqFrac _ _
  simp only [eqFrac, addP, Nat.add_mul]
  calc
    _ = x.n*a.d*(y.d*b.d) + y.n*b.d*(x.d*a.d) := by ac_rfl
    _ = _ := by rw [h,k]; ac_rfl

theorem mul_ok (x y a b : Pair) (h : x ≈ a) (k : y ≈ b) :
    mk (mulP x y) = mk (mulP a b) := by
  apply Quotient.sound
  change x.n*a.d = a.n*x.d at h
  change y.n*b.d = b.n*y.d at k
  change eqFrac _ _
  simp only [eqFrac, mulP]
  calc
    _ = x.n*a.d*(y.n*b.d) := by ac_rfl
    _ = _ := by rw [h,k]; ac_rfl

theorem inv_ok (x y : Pair) (e : x ≈ y) : mk (invP x) = mk (invP y) := by
  change x.n*y.d = y.n*x.d at e
  have pos : 0 < x.n ↔ 0 < y.n := by
    constructor
    · intro h
      have hh := Nat.mul_pos h y.pos
      rw [e] at hh
      exact Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.zero_mul] at hh; exact Nat.lt_irrefl _ hh)
    · intro h
      have hh := Nat.mul_pos h x.pos
      rw [← e] at hh
      exact Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.zero_mul] at hh; exact Nat.lt_irrefl _ hh)
  by_cases h : 0 < x.n
  · simp only [invP, dite_eq_left h, dite_eq_left (pos.mp h)]
    apply Quotient.sound
    change x.d*y.n = y.d*x.n
    rw [Nat.mul_comm, ← e, Nat.mul_comm]
  · simp only [invP, dite_eq_right h, dite_eq_right (mt pos.mpr h)]

instance : OfNat Q 0 := ⟨mk ⟨0,1,by decide⟩⟩
instance : OfNat Q 1 := ⟨mk ⟨1,1,by decide⟩⟩
instance : Add Q := ⟨Quotient.lift₂ (fun x y => mk (addP x y)) add_ok⟩
instance : Mul Q := ⟨Quotient.lift₂ (fun x y => mk (mulP x y)) mul_ok⟩
def inverse : Q → Q := Quotient.lift (fun x => mk (invP x)) inv_ok
instance : Div Q := ⟨fun a b => a * inverse b⟩
instance : LE Q := ⟨fun a b => ∃ c : Q, b = a+c⟩
instance : LT Q := ⟨fun a b => a ≤ b ∧ a ≠ b⟩

namespace Q

theorem mul_comm (a b : Q) : a*b = b*a := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  apply Quotient.sound
  change eqFrac (mulP x y) (mulP y x)
  simp only [eqFrac, mulP]; ac_rfl

theorem add_comm (a b : Q) : a+b = b+a := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  apply Quotient.sound
  change eqFrac (addP x y) (addP y x)
  simp only [eqFrac, addP]; ac_rfl

theorem mul_assoc (a b c : Q) : a*b*c = a*(b*c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro x y z
  apply Quotient.sound
  change eqFrac (mulP (mulP x y) z) (mulP x (mulP y z))
  simp only [eqFrac, mulP]; ac_rfl

theorem add_assoc (a b c : Q) : a+b+c = a+(b+c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro x y z
  apply Quotient.sound
  change eqFrac (addP (addP x y) z) (addP x (addP y z))
  simp only [eqFrac, addP, Nat.add_mul]; ac_rfl

theorem mul_add (a b c : Q) : a*(b+c) = a*b+a*c := by
  refine Quotient.inductionOn₃ a b c ?_
  intro x y z
  apply Quotient.sound
  change eqFrac (mulP x (addP y z)) (addP (mulP x y) (mulP x z))
  simp only [eqFrac, mulP, addP, Nat.mul_add, Nat.add_mul]; ac_rfl

theorem add_mul (a b c : Q) : (a+b)*c = a*c+b*c := by
  rw [mul_comm, mul_add, mul_comm c, mul_comm c]

theorem add_zero (a : Q) : a+0 = a := by
  refine Quotient.inductionOn a ?_
  intro x
  apply Quotient.sound
  change eqFrac (addP x ⟨0,1,by decide⟩) x
  simp [eqFrac, addP]

theorem mul_zero (a : Q) : a*0 = 0 := by
  refine Quotient.inductionOn a ?_
  intro x
  apply Quotient.sound
  change eqFrac (mulP x ⟨0,1,by decide⟩) ⟨0,1,by decide⟩
  simp [eqFrac, mulP]

theorem mul_one (a : Q) : a*1 = a := by
  refine Quotient.inductionOn a ?_
  intro x
  apply Quotient.sound
  change eqFrac (mulP x ⟨1,1,by decide⟩) x
  simp [eqFrac, mulP]

theorem zero_add (a : Q) : 0+a = a := by rw [add_comm, add_zero]
theorem zero_mul (a : Q) : 0*a = 0 := by rw [mul_comm, mul_zero]
theorem one_mul (a : Q) : 1*a = a := by rw [mul_comm, mul_one]

theorem zero_test (x : Pair) : mk x = 0 ↔ x.n = 0 := by
  constructor
  · intro h
    have e := Quotient.exact h
    change x.n*1 = 0*x.d at e
    simpa using e
  · intro h
    apply Quotient.sound
    change x.n*1 = 0*x.d
    simp [h]

theorem inv_cancel {a : Q} (h : a ≠ 0) : a * inverse a = 1 := by
  revert h
  refine Quotient.inductionOn a ?_
  intro x h
  have hp := Nat.pos_of_ne_zero (mt (zero_test x).mpr h)
  change mk x * mk (invP x) = 1
  simp only [invP, dite_eq_left hp]
  apply Quotient.sound
  change x.n*x.d*1 = 1*(x.d*x.n)
  simp [Nat.mul_comm]

theorem mul_div_cancel {a b : Q} (h : b ≠ 0) : a*b/b = a := by
  change a*b*inverse b = a
  rw [mul_assoc, inv_cancel h, mul_one]

theorem div_mul_cancel {a b : Q} (h : b ≠ 0) : a/b*b = a := by
  change a*inverse b*b = a
  rw [mul_assoc, mul_comm (inverse b), inv_cancel h, mul_one]

theorem le_refl {x : Q} : x ≤ x := ⟨0,(add_zero _).symm⟩
theorem nonneg (x : Q) : 0 ≤ x := ⟨x,(zero_add _).symm⟩
theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := h.1
theorem ne_of_lt {a b : Q} (h : a < b) : a ≠ b := h.2
theorem le_trans {a b c : Q} (h : a ≤ b) (k : b ≤ c) : a ≤ c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := k
  exact ⟨x+y, add_assoc _ _ _⟩

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (_ : 0 ≤ c) :
    c*a ≤ c*b := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨c*x, mul_add _ _ _⟩

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a*b := by
  refine ⟨nonneg _, ?_⟩
  intro h
  have e := mul_div_cancel (a := a) (ne_of_lt hb).symm
  rw [← h] at e
  change 0 * inverse b = a at e
  rw [zero_mul] at e
  exact ha.2 e

theorem first_le (a b : Q) : a ≤ a+b := ⟨b, rfl⟩
theorem second_le (a b : Q) : b ≤ a+b := ⟨a, add_comm _ _⟩

theorem add_pos (a b : Q) (h : 0 < a) : 0 < a+b := by
  refine ⟨nonneg _, ?_⟩
  revert h
  refine Quotient.inductionOn₂ a b ?_
  intro x y hx he
  have p := Nat.pos_of_ne_zero (mt (zero_test x).mpr hx.2.symm)
  have f := (zero_test (addP x y)).mp he.symm
  exact Nat.ne_of_gt (Nat.add_pos_left (Nat.mul_pos p y.pos) _) f

end Q

local instance : Std.Associative (α := Q) (· + ·) := ⟨Q.add_assoc⟩
local instance : Std.Commutative (α := Q) (· + ·) := ⟨Q.add_comm⟩


local instance : Std.Associative (α := Q) (· * ·) := ⟨Q.mul_assoc⟩
local instance : Std.Commutative (α := Q) (· * ·) := ⟨Q.mul_comm⟩

theorem pos_sum {a b : Q} (ha : 0 < a) (_ : 0 < b) : 0 < a+b := Q.add_pos a b ha

theorem nonzero {a : Q} (ha : 0 < a) : a ≠ 0 := (Q.ne_of_lt ha).symm

theorem path_step {g w a b t : Q} (ht : 0 < t) (h : g*w = a*b) (u : Q) :
    u*t*(g/t*w) = a*(u*b) := by
  calc
    _ = u*(g/t*t*w) := by ac_rfl
    _ = _ := by rw [Q.div_mul_cancel (nonzero ht), h]; ac_rfl

theorem combine {g h x y a b c : Q} (ht : 0 < g+h)
    (hx : g*x = a*b) (hy : h*y = a*c) (u : Q) :
    u*(g+h)*(g/(g+h)*x+h/(g+h)*y) = a*(u*(b+c)) := by
  rw [Q.mul_add, path_step ht hx, path_step ht hy, Q.mul_add u, Q.mul_add a]

structure Event (ι : Type) where
  l : ι
  r : ι
  ne : l ≠ r
  u : Q
  v : Q
  leftPos : 0 < u
  rightPos : 0 < v
  mass : u + v = 1

variable {ι : Type} [DecidableEq ι]

def hit (e : Event ι) (i : ι) : Prop := i = e.l ∨ i = e.r
instance (e : Event ι) (i : ι) : Decidable (hit e i) := by unfold hit; infer_instance

def frac (e : Event ι) (i : ι) : Q := if i = e.l then e.u else e.v
def total (e : Event ι) (x : ι → Q) : Q := x e.l + x e.r
def split (e : Event ι) (x : ι → Q) (i : ι) : Q :=
  if hit e i then frac e i * total e x else x i

theorem fraction_positive (e : Event ι) (i : ι) : 0 < frac e i := by
  unfold frac
  split
  · exact e.leftPos
  · exact e.rightPos

theorem pair_conserved (e : Event ι) (x : ι → Q) :
    total e (split e x) = total e x := by
  have hl : hit e e.l := Or.inl rfl
  have hr : hit e e.r := Or.inr rfl
  change split e x e.l + split e x e.r = _
  simp only [split, hl, hr, ite_true, frac, e.ne.symm, ite_false]
  rw [← Q.add_mul, e.mass, Q.one_mul]

theorem split_positive (e : Event ι) {x : ι → Q} (h : ∀ i, 0 < x i) (i : ι) :
    0 < split e x i := by
  unfold split
  split
  · exact Q.mul_pos (fraction_positive e i) (pos_sum (h _) (h _))
  · exact h i

def flow (g : ι → Q) : List (Event ι) → ι → Q
  | [] => g
  | e :: es => split e (flow g es)

theorem flow_positive {g : ι → Q} (hg : ∀ i, 0 < g i) (es : List (Event ι)) :
    ∀ i, 0 < flow g es i := by
  induction es with
  | nil => exact hg
  | cons e _ ih => exact split_positive e ih

def unitAt (j i : ι) : Q := if i = j then 1 else 0

def average (e : Event ι) (G x : ι → Q) (i : ι) : Q :=
  if hit e i then G e.l / total e G * x e.l + G e.r / total e G * x e.r else x i

def scale (g : ι → Q) (j : ι) : List (Event ι) → ι → Q
  | [] => unitAt j
  | e :: es => average e (flow g es) (scale g j es)

theorem diagonal {g : ι → Q} (hg : ∀ i, 0 < g i) (j : ι)
    (es : List (Event ι)) (i : ι) :
    flow g es i * scale g j es i = g j * flow (unitAt j) es i := by
  induction es generalizing i with
  | nil =>
    simp only [flow, scale, unitAt]
    split
    · subst i; rfl
    · rw [Q.mul_zero, Q.mul_zero]
  | cons e es ih =>
    simp only [flow, scale, split, average]
    by_cases h : hit e i
    · simp only [h, ite_true]
      have hp := flow_positive hg es
      exact combine (pos_sum (hp e.l) (hp e.r)) (ih e.l) (ih e.r) (frac e i)
    · simp only [h, ite_false]
      exact ih i

theorem column_ratio {g : ι → Q} (hg : ∀ i, 0 < g i) (j : ι)
    (es : List (Event ι)) (i : ι) :
    flow (unitAt j) es i = flow g es i * scale g j es i / g j := by
  rw [diagonal hg, Q.mul_comm, Q.mul_div_cancel (nonzero (hg j))]

/-- Path records the two products along one lineage, without summing at meetings. -/
inductive Path (g : ι → Q) (j : ι) : List (Event ι) → ι → Q → Q → Prop
  | start : Path g j [] j 1 1
  | stay {es i w v} (e : Event ι) (h : ¬hit e i) (p : Path g j es i w v) :
      Path g j (e :: es) i w v
  | branch {es k w v} (e : Event ι) (i : ι) (hk : hit e k) (hi : hit e i)
      (p : Path g j es k w v) :
      Path g j (e :: es) i (flow g es k / total e (flow g es) * w) (frac e i * v)

variable {g : ι → Q} {j i : ι} {es : List (Event ι)} {w v : Q}

theorem lineage (hg : ∀ k, 0 < g k) (p : Path g j es i w v) :
    flow g es i * w = g j * v := by
  induction p with
  | start => rfl
  | stay e h _ ih => simp only [flow, split, h, ite_false]; exact ih
  | @branch es k w v e i _ hi _ ih =>
    have hp := flow_positive hg es
    simp only [flow, split, hi, ite_true]
    exact path_step (pos_sum (hp e.l) (hp e.r)) ih (frac e i)

omit [DecidableEq ι] in
theorem input_le_pair (e : Event ι) (x : ι → Q) (_ : ∀ k, 0 ≤ x k)
    (h : hit e i) : x i ≤ total e x := by
  rcases h with rfl | rfl
  · exact Q.first_le _ _
  · exact Q.second_le _ _

theorem flow_nonneg {x : ι → Q} (_ : ∀ k, 0 ≤ x k) (events : List (Event ι)) :
    ∀ k, 0 ≤ flow x events k := by
  exact fun _ => Q.nonneg _

theorem path_lower (p : Path g j es i w v) {x : ι → Q} (hx : ∀ k, 0 ≤ x k) :
    x j * v ≤ flow x es i := by
  induction p with
  | start => rw [Q.mul_one]; exact Q.le_refl
  | stay e h _ ih => simp only [flow, split, h, ite_false]; exact ih
  | @branch es k w v e i hk hi _ ih =>
    simp only [flow, split, hi, ite_true]
    rw [← Q.mul_assoc, Q.mul_comm (x j), Q.mul_assoc]
    exact Q.mul_le_mul_of_nonneg_left
      (Q.le_trans ih (input_le_pair e _ (flow_nonneg hx es) hk))
      (Q.le_of_lt (fraction_positive e i))

theorem scale_to_energy (hg : ∀ k, 0 < g k) (p : Path g j es i w v)
    {x : ι → Q} (hx : ∀ k, 0 ≤ x k) :
    x j * (flow g es i * w) ≤ g j * flow x es i := by
  rw [lineage hg p, ← Q.mul_assoc, Q.mul_comm (x j), Q.mul_assoc]
  exact Q.mul_le_mul_of_nonneg_left (path_lower p hx) (Q.le_of_lt (hg j))

theorem split_add (e : Event ι) (x y : ι → Q) (k : ι) :
    split e (fun t => x t + y t) k = split e x k + split e y k := by
  simp only [split, total]
  split
  · rw [← Q.mul_add]; congr 1; ac_rfl
  · rfl

theorem flow_add (x y : ι → Q) (events : List (Event ι)) (k : ι) :
    flow (fun t => x t + y t) events k = flow x events k + flow y events k := by
  induction events generalizing k with
  | nil => rfl
  | cons e events ih =>
    simp only [flow]
    rw [show flow (fun t => x t + y t) events =
        (fun i => flow x events i + flow y events i) from funext ih]
    exact split_add _ _ _ _

theorem flow_scale (x : ι → Q) (c : Q) (events : List (Event ι)) (k : ι) :
    flow (fun t => c * x t) events k = c * flow x events k := by
  induction events generalizing k with
  | nil => rfl
  | cons e events ih =>
    simp only [flow, split, total, ih]
    split
    · rw [← Q.mul_add]; ac_rfl
    · rfl

theorem flow_zero (events : List (Event ι)) (k : ι) :
    flow (fun _ => 0) events k = 0 := by
  simpa only [Q.zero_mul] using flow_scale (fun _ : ι => 1) 0 events k

def ensemble (x : ι → Q) : List ι → ι → Q
  | [], _ => 0
  | j :: js, k => x j * unitAt j k + ensemble x js k

theorem point_decomposition (x : ι → Q) (sites : List ι) (k : ι) (nd : sites.Nodup) :
    ensemble x sites k = if k ∈ sites then x k else 0 := by
  induction sites with
  | nil => simp [ensemble]
  | cons j js ih =>
    obtain ⟨hn, hu⟩ := List.nodup_cons.mp nd
    rw [ensemble, ih hu]
    by_cases h : k = j
    · subst k
      simp only [unitAt, List.mem_cons, true_or, ite_true, hn, ite_false, Q.mul_one, Q.add_zero]
    · simp only [unitAt, List.mem_cons, h, false_or, ite_false, Q.mul_zero, Q.zero_add]

theorem multi_start (hg : ∀ k, 0 < g k) (x : ι → Q) (sites : List ι) :
    flow (ensemble x sites) es i =
    (sites.map fun k => x k * (flow g es i * scale g k es i / g k)).sum := by
  induction sites with
  | nil => exact flow_zero _ _
  | cons k ks ih =>
    rw [show ensemble x (k :: ks) =
      fun t => x k * unitAt k t + ensemble x ks t from rfl, flow_add, flow_scale,
      column_ratio hg k es i, ih, List.map_cons, List.sum_cons]

theorem all_starts (hg : ∀ k, 0 < g k) (x : ι → Q) (sites : List ι)
    (nd : sites.Nodup) (all : ∀ k, k ∈ sites) :
    flow x es i = (sites.map fun k => x k * (flow g es i * scale g k es i / g k)).sum := by
  have he : ensemble x sites = x := by
    funext k
    rw [point_decomposition x sites k nd, ite_eq_left (all k)]
  simpa only [he] using multi_start (es := es) (i := i) hg x sites

section Arithmetic

/- The conditional moment cancellation in the tilt identity, after inserting
   E[g_j T] and E[g_j Z_i] and clearing the common denominator. -/
theorem tilt_cancel (n h d : Nat) :
    h * (n + 2) + d = (d + 2*h) + n*h := by
  rw [Nat.mul_add, Nat.mul_comm h n, Nat.mul_comm h 2]
  ac_rfl

/- Summed predicted changes at a collision cannot make the upper
   comparison negative. Values u, v stand for squared live weights. -/
theorem killed_pair (s u v : Nat) (hs : u + v ≤ s) :
    16*s*u + 16*s*v ≤ 32*s*s + 19*(u*u+v*v) := by
  rw [← Nat.mul_add]
  have h := Nat.mul_le_mul_left (16*s) hs
  have h' : 16*s*s ≤ 32*s*s :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 16 ≤ 32))
  exact Nat.le_trans (Nat.le_trans h h') (Nat.le_add_right _ _)

/- Product likelihood and quotient determinant use complementary
   factors. The list statement is valid for rational eigenvalues. -/
theorem product_deficit (l : List (Q × Q)) (bounds : ∀ x ∈ l, x.1+x.2 = 1) :
    (l.map Prod.fst).prod ≤ 1 ∧ 1 ≤ (l.map Prod.fst).prod + (l.map Prod.snd).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, Q.add_zero]
    exact ⟨Q.le_refl, Q.le_refl⟩
  | cons x xs ih =>
    have hx := bounds x (by simp)
    obtain ⟨hp, hs⟩ := ih (fun z hz => bounds z (by simp [hz]))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    let t := (xs.map Prod.fst).prod
    have hx1 : x.1 ≤ 1 := ⟨x.2, hx.symm⟩
    constructor
    · have h := Q.mul_le_mul_of_nonneg_left hp (Q.nonneg x.1)
      rw [Q.mul_one] at h
      exact Q.le_trans h hx1
    · have h := Q.mul_le_mul_of_nonneg_left hp (Q.nonneg x.2)
      rw [Q.mul_one] at h
      obtain ⟨z, hz⟩ := h
      refine Q.le_trans hs ⟨z, ?_⟩
      change x.1*t + (x.2 + _) = t + _ + z
      calc
        _ = (x.1*t+x.2*t) + (xs.map Prod.snd).sum + z := by
          conv => lhs; rw [hz]
          unfold t
          ac_rfl
        _ = _ := by rw [← Q.add_mul, hx, Q.one_mul]

theorem signs_left : 6903380 * (100 * 10000000 + 241 * 1863761) >
    100 * 10000000 * 10000000 := by decide
theorem signs_right : 6890970 * (100 * 10000000 + 242 * 1856897) <
    100 * 10000000 * 10000000 := by decide
theorem trial_upper : 2*39*(10000000-6903802)*10 > 241*10000000 := by decide
theorem tangent_left : 2*389*(10000000-6903380) < 241*10000000 := by decide
theorem tangent_right :
    2*389*((10000000-6903380)*100*10000000+6903802*1863763)
    < 242*10000000*100*10000000 := by decide
theorem lambda_half : 2*(15*314159-32*100000)*10000 > 6418*15*314159 := by decide
theorem exponent_margins :
    389*58 = 22100 + 462 ∧ 389*59 = 22500 + 451 ∧
    389*6416 + 8000 = 2500000 + 16*239 ∧
    16*239 > 2000 ∧ 125 + 242 < 430 ∧ 2*430 < 1000 := by decide
theorem split_moments :
    2*3 + 2 = 8 ∧
    4*35+128 = 4*3*16 + 4*19 ∧
    2*(128-2*35) = 4*29 := by decide
end Arithmetic
end Kac
